-- Prove2me | solution 1 for AgnGaussTomo.adaptive_protocol_composition
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-09T01:29:57.179869+00:00
-- url     : https://prove2.me/submissions/bd470b22-0cd3-4dfe-9717-69634775a030

import Mathlib
import Definitions.hex_93.hex_6a.Def_AgnGaussTomo_Succeeds

open MeasureTheory ProbabilityTheory BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal

/-! A first adaptive experiment chooses one of countably many second experiments.
The chosen readout in the second experiment may depend on its entire previous history.
The transcript restrictions and the one-step integral are reused from the public
adaptive seed-calibration proof. -/
namespace AgnGaussTomo.ProtocolComposition
noncomputable section
abbrev Hist (O : Type) (N : ℕ) := Fin N → O

def takeHist {O : Type} {L t : ℕ} (h : L ≤ t) (x : Hist O t) : Hist O L :=
  fun i => x (Fin.castLE h i)

def lastHist {O : Type} (L M : ℕ) (x : Hist O (L+M)) : Hist O M :=
  fun i => x (Fin.natAdd L i)

lemma measurable_take {O : Type} [MeasurableSpace O] {L t : ℕ} (h : L ≤ t) :
    Measurable (takeHist (O := O) h) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma measurable_last {O : Type} [MeasurableSpace O] (L M : ℕ) :
    Measurable (lastHist (O := O) L M) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

def snocHist {O : Type} {t : ℕ} (p : Hist O t × O) : Hist O (t+1) :=
  Fin.snoc (α := fun _ => O) p.1 p.2

lemma measurable_snoc {O : Type} [MeasurableSpace O] (t : ℕ) : Measurable (snocHist (O := O) (t := t)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [snocHist] using (measurable_snd : Measurable (Prod.snd : Hist O t × O → O))
  · simp only [snocHist,Fin.snoc_castSucc]
    exact ((measurable_pi_apply (X := fun _ : Fin t => O) j).comp measurable_fst)

private lemma take_snoc {O : Type} (L k : ℕ) (b : Hist O (L+k)) (o : O) :
    takeHist (Nat.le_add_right L (k+1)) (snocHist (b,o)) = takeHist (Nat.le_add_right L k) b := by
  funext i
  change Fin.snoc (α := fun _ => O) b o (Fin.castSucc (Fin.castLE (Nat.le_add_right L k) i)) = _
  exact Fin.snoc_castSucc (α := fun _ => O) o _ _

private lemma last_snoc {O : Type} (L k : ℕ) (b : Hist O (L+k)) (o : O) :
    lastHist L (k+1) (snocHist (b,o)) = snocHist (lastHist L k b, o) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.snoc (α := fun _ => O) b o (Fin.last (L+k)) = Fin.snoc (α := fun _ => O) _ _ (Fin.last k)
    simp
  · change Fin.snoc (α := fun _ => O) b o (Fin.castSucc (Fin.natAdd L j)) = Fin.snoc (α := fun _ => O) _ _ (Fin.castSucc j)
    simp only [Fin.snoc_castSucc]
    rfl

lemma seq_probability {O : Type} [MeasurableSpace O] {N : ℕ}
    (κ : (t : Fin N) → Kernel (Hist O t) O) (hκ : ∀ t, IsMarkovKernel (κ t))
    (t : ℕ) (ht : t ≤ N) : IsProbabilityMeasure (sequentialLaw κ t ht) := by
  induction t with
  | zero => dsimp [sequentialLaw]; infer_instance
  | succ t ih =>
    have := ih (Nat.le_of_succ_le ht)
    have := hκ ⟨t,ht⟩
    exact Measure.isProbabilityMeasure_map (measurable_snoc t).aemeasurable


private def selectKernel {H O : Type} [MeasurableSpace H] [MeasurableSpace O]
    (K : ℕ → Kernel H O) : Kernel (ℕ × H) O where
  toFun p := K p.1 p.2
  measurable' := measurable_from_prod_countable_right fun k => (K k).measurable

private instance selectMarkov {H O : Type} [MeasurableSpace H] [MeasurableSpace O]
    (K : ℕ → Kernel H O) [∀ k, IsMarkovKernel (K k)] : IsMarkovKernel (selectKernel K) :=
  ⟨fun p => (inferInstance : IsMarkovKernel (K p.1)).isProbabilityMeasure p.2⟩

/-- Physical concatenation, allowing both experiments to be adaptive. -/
def splice {n L M : ℕ} {O : Type} [MeasurableSpace O] (S : AdaptiveScheme n L O)
    (T : ℕ → AdaptiveScheme n M O) (idx : Hist O L → ℕ) (hi : Measurable idx) :
    AdaptiveScheme n (L+M) O where
  povm := Fin.addCases (motive := fun t => Hist O t → FockPOVM (Occupation (Fin n)) O)
    S.povm (fun j x => (T (idx (takeHist (Nat.le_add_right L j.val) x))).povm j (lastHist L j.val x))
  round ρ := Fin.addCases (motive := fun t => Kernel (Hist O t) O) (S.round ρ)
    (fun j => (selectKernel (fun k => (T k).round ρ j)).comap
      (fun x => (idx (takeHist (Nat.le_add_right L j.val) x), lastHist L j.val x))
      ((hi.comp (measurable_take _)).prodMk (measurable_last L j.val)))
  round_markov ρ t := by
    induction t using Fin.addCases with
    | left i => simpa only [Fin.addCases_left] using S.round_markov ρ i
    | right j =>
      rw [Fin.addCases_right]
      let (k : ℕ) : IsMarkovKernel ((T k).round ρ j) := (T k).round_markov _ _
      infer_instance
  round_born ρ hd t := by
    induction t using Fin.addCases with
    | left i =>
      intro x
      simp only [Fin.addCases_left]
      exact S.round_born ρ hd i x
    | right j =>
      simp only [Fin.addCases_right,Kernel.comap_apply]
      intro x
      exact (T _).round_born _ hd _ _

private lemma prefix_law {n L M : ℕ} {O : Type} [MeasurableSpace O] (S : AdaptiveScheme n L O)
    (T : ℕ → AdaptiveScheme n M O) (idx : Hist O L → ℕ) (hi : Measurable idx)
    (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ) (t : ℕ) (ht : t≤L) :
    sequentialLaw ((splice S T idx hi).round ρ) t (by omega) = sequentialLaw (S.round ρ) t ht := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [sequentialLaw,ih (by omega)]
    congr 2
    have left_round (i : Fin L) : (splice S T idx hi).round ρ (Fin.castAdd M i) = S.round ρ i := by
      simp only [splice,Fin.addCases_left]
    exact left_round ⟨t,ht⟩

private lemma splice_round {n L M : ℕ} {O : Type} [MeasurableSpace O] (S : AdaptiveScheme n L O)
    (T : ℕ → AdaptiveScheme n M O) (idx : Hist O L → ℕ) (hi : Measurable idx)
    (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ) (k : ℕ) (hk : k<M) (x : Hist O (L+k)) :
    (splice S T idx hi).round ρ ⟨L+k,by omega⟩ x =
      (T (idx (takeHist (Nat.le_add_right L k) x))).round ρ ⟨k,hk⟩ (lastHist L k x) := by
  change Fin.addCases (motive := fun j => Kernel (Hist O j) O) (S.round ρ) _ (Fin.natAdd L ⟨k,hk⟩) x = _
  rw [Fin.addCases_right]
  rfl

private lemma stepIntegral {O : Type} [MeasurableSpace O] {M : ℕ}
    (κ : (t : Fin M) → Kernel (Hist O t) O) (hκ : ∀ t, IsMarkovKernel (κ t))
    (k : ℕ) (hk : k<M) (f : Hist O (k+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, ∫⁻ x, f (snocHist (p,x)) ∂κ ⟨k,hk⟩ p ∂sequentialLaw κ k hk.le) =
      ∫⁻ p, f p ∂sequentialLaw κ (k+1) hk := by
  let := seq_probability κ hκ k hk.le
  let := hκ ⟨k,hk⟩
  change _ = ∫⁻ p, f p ∂((sequentialLaw κ k _ ⊗ₘ κ ⟨k,hk⟩).map snocHist)
  exact ((lintegral_map hf (measurable_snoc k)).trans (Measure.lintegral_compProd (hf.comp (measurable_snoc k)))).symm

/-- The end-to-end transcript separates into the prefix law and the conditional law of
the selected, possibly history-dependent second experiment. -/
theorem integral_splice {n L M : ℕ} {O : Type} [MeasurableSpace O] (S : AdaptiveScheme n L O)
    (T : ℕ → AdaptiveScheme n M O) (idx : Hist O L → ℕ) (hi : Measurable idx)
    (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ) (k : ℕ) (hk : k ≤ M)
    (f : Hist O L × Hist O k → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (takeHist (Nat.le_add_right L k) x,lastHist L k x)
      ∂sequentialLaw ((splice S T idx hi).round ρ) (L+k) (by omega)) =
    ∫⁻ h, (∫⁻ y, f (h,y) ∂sequentialLaw ((T (idx h)).round ρ) k hk) ∂transcriptLaw S ρ := by
  induction k with
  | zero =>
    rw [prefix_law S T idx hi ρ (L+0) (by omega)]
    apply lintegral_congr
    intro h
    rw [sequentialLaw, lintegral_dirac']
    · exact congrArg (fun y => f (h,y)) (Subsingleton.elim _ _)
    · exact hf.comp measurable_prodMk_left
  | succ k ih =>
    let j : Fin M := ⟨k,hk⟩
    let K : Kernel (Hist O L × Hist O k) O :=
      (selectKernel (fun i => (T i).round ρ j)).comap
        (fun p => (idx p.1,p.2)) ((hi.comp measurable_fst).prodMk measurable_snd)
    let g (p : Hist O L × Hist O k) := ∫⁻ o, f (p.1,snocHist (p.2,o)) ∂K p
    have hinner : Measurable (fun p : (Hist O L × Hist O k) × O =>
        f (p.1.1, snocHist (p.1.2,p.2))) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snoc k).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    let (i : ℕ) : IsMarkovKernel ((T i).round ρ j) := (T i).round_markov _ _
    let : IsMarkovKernel K := by dsimp [K]; infer_instance
    have hg : Measurable g := hinner.lintegral_kernel_prod_right' (κ := K)
    let R := splice S T idx hi
    let := seq_probability (R.round ρ) (R.round_markov ρ) (L+k) (by omega)
    let := R.round_markov ρ ⟨L+k,by omega⟩
    have hb : Measurable (fun x : Hist O (L+(k+1)) =>
        f (takeHist (Nat.le_add_right L (k+1)) x,lastHist L (k+1) x)) :=
      hf.comp ((measurable_take _).prodMk (measurable_last _ _))
    change (∫⁻ x, f _ ∂((sequentialLaw (R.round ρ) (L+k) _ ⊗ₘ R.round ρ ⟨L+k,by omega⟩).map snocHist)) = _
    refine (lintegral_map hb (measurable_snoc (L+k))).trans ?_
    refine (Measure.lintegral_compProd (hb.comp (measurable_snoc (L+k)))).trans ?_
    simp only [Function.comp_apply]
    refine Eq.trans (b := ∫⁻ x, g (takeHist (Nat.le_add_right L k) x,lastHist L k x)
      ∂sequentialLaw (R.round ρ) (L+k) (by omega)) ?_ ?_
    · apply lintegral_congr
      intro x
      dsimp only [R]
      rw [splice_round S T idx hi ρ k hk x]
      apply lintegral_congr
      intro o
      rw [take_snoc L k x o, last_snoc L k x o]
    rw [ih (by omega) g hg]
    apply lintegral_congr
    intro h
    exact stepIntegral ((T (idx h)).round ρ) ((T (idx h)).round_markov ρ) k hk
      (fun y => f (h,y)) (hf.comp measurable_prodMk_left)

/-- Even when the success predicates are not measurable, countable selection permits
one measurable witness per continuation. Only indices reached on the good prefix
event require a conditional success guarantee. -/
theorem succeeds_splice {n L M : ℕ} {O : Type} [MeasurableSpace O] (S : AdaptiveScheme n L O)
    (T : ℕ → AdaptiveScheme n M O) (idx : Hist O L → ℕ) (hi : Measurable idx)
    (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (P : Hist O L → Prop) (Q : ℕ → Hist O M → Prop) (α β : ℝ)
    (hα : 0 ≤ α) (_hα' : α ≤ 1) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hp : Succeeds S ρ P α)
    (hq : ∀ x, P x → Succeeds (T (idx x)) ρ (Q (idx x)) β) :
    Succeeds (splice S T idx hi) ρ (fun x =>
      P (takeHist (Nat.le_add_right L M) x) ∧
      Q (idx (takeHist (Nat.le_add_right L M) x)) (lastHist L M x)) (α+β) := by
  classical
  obtain ⟨A,ma,pa,μa⟩ := hp
  let I (j : ℕ) := ∃ x ∈ A, idx x = j
  have witness (j : ℕ) : ∃ B : Set (Hist O M), MeasurableSet B ∧ (∀ y ∈ B, Q j y) ∧
      (I j → ENNReal.ofReal (1-β) ≤ transcriptLaw (T j) ρ B) := by
    by_cases h : I j
    · obtain ⟨x,hx,rfl⟩ := h
      obtain ⟨B,mb,qb,μb⟩ := hq x (pa x hx)
      exact ⟨B,mb,qb,fun _ => μb⟩
    · exact ⟨∅,MeasurableSet.empty,by simp,fun hi => (h hi).elim⟩
  choose B mb qb μb using witness
  let D : Set (Hist O L × Hist O M) := {p | p.1 ∈ A ∧ p.2 ∈ B (idx p.1)}
  have md : MeasurableSet D := by
    have he : D = ⋃ j : ℕ, (A ∩ idx ⁻¹' {j}) ×ˢ B j := by
      ext p
      simp [D, Set.mem_prod, and_assoc]
    rw [he]
    exact MeasurableSet.iUnion fun j => (ma.inter (hi (measurableSet_singleton j))).prod (mb j)
  let cut (x : Hist O (L+M)) := (takeHist (Nat.le_add_right L M) x, lastHist L M x)
  have mc : Measurable cut := (measurable_take _).prodMk (measurable_last _ _)
  refine ⟨cut ⁻¹' D,mc md,fun x hx => ⟨pa _ hx.1, qb _ _ hx.2⟩,?_⟩
  let f := D.indicator (fun _ => (1 : ℝ≥0∞))
  have mf : Measurable f := measurable_const.indicator md
  have indicator_eq : (cut ⁻¹' D).indicator (1 : Hist O (L+M) → ℝ≥0∞) = fun x => f (cut x) := by
    funext x
    by_cases hx : cut x ∈ D <;> simp [f,Set.indicator,hx]
  rw [← lintegral_indicator_one (mc md),indicator_eq]
  change _ ≤ ∫⁻ x, f (takeHist (Nat.le_add_right L M) x,lastHist L M x)
    ∂sequentialLaw ((splice S T idx hi).round ρ) (L+M) _
  rw [integral_splice S T idx hi ρ M le_rfl f mf]
  calc
    _ ≤ ENNReal.ofReal ((1-β)*(1-α)) := ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hα hβ])
    _ = ENNReal.ofReal (1-β) * ENNReal.ofReal (1-α) := ENNReal.ofReal_mul (by linarith)
    _ ≤ ENNReal.ofReal (1-β) * transcriptLaw S ρ A := by gcongr
    _ = ∫⁻ h, A.indicator (fun _ => ENNReal.ofReal (1-β)) h ∂transcriptLaw S ρ :=
      (lintegral_indicator_const ma _).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro h
      by_cases hh : h ∈ A
      · rw [Set.indicator_of_mem hh]
        have hei : (fun y => f (h,y)) = (B (idx h)).indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext y
          by_cases hy : y ∈ B (idx h) <;> simp [f,D,Set.indicator,hh,hy]
        change _ ≤ ∫⁻ y, f (h,y) ∂transcriptLaw (T (idx h)) ρ
        rw [hei,lintegral_indicator_const (mb _) _,one_mul]
        exact μb _ ⟨h,hh,rfl⟩
      · simp [Set.indicator_of_notMem hh]

end
end AgnGaussTomo.ProtocolComposition

theorem solution {n L M : ℕ} {O : Type} [MeasurableSpace O]
    (S : BosonicLearn.AdaptiveScheme n L O) (T : ℕ → BosonicLearn.AdaptiveScheme n M O)
    (idx : (Fin L → O) → ℕ) (hi : Measurable idx) :
    ∃ R : BosonicLearn.AdaptiveScheme n (L + M) O,
    ∀ (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
      (P : (Fin L → O) → Prop) (Q : ℕ → (Fin M → O) → Prop) (α β : ℝ),
      0 ≤ α → α ≤ 1 → 0 ≤ β → β ≤ 1 →
      AgnGaussTomo.Succeeds S ρ P α →
      (∀ x, P x → AgnGaussTomo.Succeeds (T (idx x)) ρ (Q (idx x)) β) →
      AgnGaussTomo.Succeeds R ρ
        (fun x => P (fun i => x (Fin.castAdd M i)) ∧
          Q (idx (fun i => x (Fin.castAdd M i))) (fun j => x (Fin.natAdd L j))) (α + β) := by
  refine ⟨AgnGaussTomo.ProtocolComposition.splice S T idx hi, ?_⟩
  intro ρ P Q α β hα hα' hβ hβ' hp hq
  exact AgnGaussTomo.ProtocolComposition.succeeds_splice S T idx hi ρ P Q α β hα hα' hβ hβ' hp hq
