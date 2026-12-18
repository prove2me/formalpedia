-- Prove2me | solution 1 for CalibMechDesign.deviationAfterPrefix
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:22:48.081505+00:00
-- url     : https://prove2.me/submissions/3cbd48fe-d6bd-4069-92e7-cf34324cd235

import Theorems.hex_6f.hex_7c.Thm_CalibMechDesign_truthfulPrefixMass
import Theorems.hex_1a.hex_b2.Thm_CalibMechDesign_prefixContinuationTest
import Definitions.hex_0e.hex_d0.Def_CalibMechDesign_PrefixOccupation
import Theorems.hex_39.hex_ac.Thm_CalibMechDesign_prefixStatisticExpectation
open CalibMechDesign.PrefixOccupation
open CalibMechDesign CalibMechDesign.PlayTable MeasureTheory ProbabilityTheory Finset Filter Topology Classical
open scoped ENNReal
private theorem playProb {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (T : ℕ) : IsProbabilityMeasure (playLaw ρ f a0 φ st T) := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  have step (t) (x : S × (Fin t → Rec Θ M A)) : IsProbabilityMeasure (stepLaw f a0 φ st t x) := by
    have : IsMarkovKernel (φ.κ t) := hφ t
    have : IsMarkovKernel (st.σ t) := (hs t).2.2
    constructor
    unfold stepLaw
    simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.add_apply,smul_eq_mul,
      Measure.bind_apply MeasurableSet.univ (Measurable.of_discrete.aemeasurable),
      Measure.map_apply Measurable.of_discrete MeasurableSet.univ,Set.preimage_univ,
      measure_univ,lintegral_one,mul_one]
    convert hf.2 ▸ (ENNReal.ofReal_sum_of_nonneg (s := univ) (fun i _ => hf.1 i)).symm using 1
    all_goals try simp
    apply sum_congr rfl; intro θ _
    rw [← ENNReal.ofReal_add ((hs t).2.1 _).1 (sub_nonneg.mpr ((hs t).2.1 _).2)]
    simp
  induction T with
  | zero => exact Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  | succ t ih =>
    constructor
    rw [playLaw,Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
    simp [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, measure_univ]


private theorem stepPoint {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A] [DecidableEq A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (a0 : A) (φ : DynMech S M A) (st : AgentStrategy Θ M A)
    (t : ℕ) (s : S) (h : Fin t → Rec Θ M A) (θ : Θ) (m : M ⊕ Unit) (a : A) :
    stepLaw f a0 φ st t (s,h) {(θ,m,a)} = ENNReal.ofReal (f θ) *
      m.elim (fun j => ENNReal.ofReal (st.p t (h,θ)) * ((st.σ t (h,θ)) {j} * φ.κ t (s,pubHist h,j) {a}))
        (fun _ => if a = a0 then ENNReal.ofReal (1-st.p t (h,θ)) else 0) := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  unfold stepLaw
  simp only [Measure.finsetSum_apply,Measure.smul_apply,Measure.add_apply,smul_eq_mul,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,lintegral_fintype,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply, Set.mem_singleton_iff,Prod.mk.injEq,Pi.one_apply]
  have he (j : Θ) (b : M) : (fun v : A => (j,Sum.inl b,v)) ⁻¹' {(θ,m,a)} =
      if j = θ ∧ Sum.inl b = m then {a} else ∅ := by
    by_cases h : j = θ ∧ Sum.inl b = m
    · rw [if_pos h]; ext v; simp [h.1,h.2]
    · rw [if_neg h]; apply Set.eq_empty_iff_forall_notMem.mpr; intro v hv
      change (j,Sum.inl b,v) = (θ,m,a) at hv
      exact h ⟨congrArg Prod.fst hv,congrArg (fun x : Rec Θ M A => x.2.1) hv⟩
  simp_rw [he]
  rw [sum_eq_single θ]
  · simp only [true_and,eq_self_iff_true]
    cases m with
    | inl m =>
      simp only [Sum.inl.injEq,Sum.inr_ne_inl,false_and,if_false,mul_zero,add_zero,Sum.elim_inl]
      rw [sum_eq_single m]
      · simp [mul_comm]
      · intro j _ hj; simp [hj]
      · simp
    | inr j =>
      cases j
      simp only [Sum.inl_ne_inr,if_false,measure_empty,zero_mul,sum_const_zero,mul_zero,zero_add,Sum.elim_inr]
      by_cases h : a = a0
      · simp [h]
      · simp [h,Ne.symm h]
  · intro j _ hj
    simp [hj]
  · simp
section
variable {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A] [DecidableEq A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]

private theorem chanceProb (φ : DynMech S M A) (hφ : φ.IsMarkov) (a0 : A) (n s m a j) :
    chance φ a0 n s m a j ∈ stdSimplex ℝ A := by
  classical
  cases j with
  | inl j =>
    have : IsMarkovKernel (φ.κ n) := hφ n
    exact ⟨fun _ => ENNReal.toReal_nonneg,by simp [chance,← ENNReal.toReal_sum (fun y _ => measure_ne_top _ _)]⟩
  | inr j => exact ⟨fun y => by dsimp [chance]; split_ifs <;> norm_num,by simp [chance]⟩

private theorem realizeDecision (m0 : M) (P : Policy Θ M A) (hP : ∀ n t m a θ, P n t m a θ ∈ stdSimplex ℝ (Act M)) :
    ∃ st : AgentStrategy Θ M A, st.IsValid ∧ decision st = P := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let q (n) (x : (Fin n → Rec Θ M A) × Θ) := P n (fun i => (x.1 i).1) (fun i => (x.1 i).2.1) (fun i => (x.1 i).2.2) x.2
  let mass (n) (x : (Fin n → Rec Θ M A) × Θ) := ∑ j : M, q n x (Sum.inl j)
  have hq n x : q n x ∈ stdSimplex ℝ _ := hP ..
  have ht n x : mass n x + q n x (Sum.inr ()) = 1 := by
    have h := (hq n x).2
    change ∑ i : M ⊕ Unit, q n x i = 1 at h; simpa only [Fintype.sum_sum_type,Fintype.sum_unique] using h
  have hpos n x : 0 ≤ mass n x := sum_nonneg fun j _ => (hq n x).1 _
  let s n x j := if mass n x = 0 then (if j = m0 then 1 else 0) else q n x (Sum.inl j) / mass n x
  have hdist n x : s n x ∈ stdSimplex ℝ M := by
    by_cases e : mass n x = 0
    · exact ⟨fun j => by simp [s,e]; split_ifs <;> norm_num,by simp [s,e]⟩
    · exact ⟨fun j => by simpa only [s,if_neg e] using div_nonneg ((hq n x).1 _) (hpos n x),
        by simp only [s,if_neg e,← sum_div]; exact div_self e⟩
  let st : AgentStrategy Θ M A := ⟨mass,fun n => Kernel.ofFunOfCountable (fun x => ∑ j, ENNReal.ofReal (s n x j) • Measure.dirac j)⟩
  refine ⟨st,?_,?_⟩
  · intro n
    refine ⟨Measurable.of_discrete,fun x => ⟨hpos n x,by change mass n x ≤ 1; linarith [ht n x,(hq n x).1 (Sum.inr ())]⟩,?_⟩
    constructor; intro x; constructor
    change (∑ j, ENNReal.ofReal (s n x j) • Measure.dirac j) Set.univ = 1
    simp [Measure.finsetSum_apply,← ENNReal.ofReal_sum_of_nonneg (fun j _ => (hdist n x).1 j),(hdist n x).2]
  · funext n t m a θ j
    let x := (hist t m a,θ)
    change decision st n t m a θ j = q n x j
    cases j with
    | inr j => change 1-mass n x = _; linarith [ht n x]
    | inl j =>
      change mass n x * ((∑ j, ENNReal.ofReal (s n x j) • Measure.dirac j) {j}).toReal = _
      simp only [Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,Set.mem_singleton_iff,Pi.one_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true,ENNReal.toReal_ofReal ((hdist n x).1 j)]
      by_cases e : mass n x = 0
      · rw [e,zero_mul]; exact le_antisymm ((hq n x).1 _) ((single_le_sum (s := univ) (f := fun j => q n x (Sum.inl j)) (fun j _ => (hq n x).1 _) (mem_univ j)).trans_eq e)
      · simp [s,e]; field_simp
end

section
variable {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A] [DecidableEq A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]

private theorem stepReal (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (a0 : A)
    (φ : DynMech S M A) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (n s t m a θ j y) :
    (stepLaw f a0 φ st n (s,hist t m a) {(θ,j,y)}).toReal =
      f θ * (decision st n t m a θ j * chance φ a0 n s m a j y) := by
  classical
  rw [stepPoint]; cases j with
  | inl j =>
    rw [show pubHist (hist t m a) = publicHist m a from rfl]
    simp [decision,chance,ENNReal.toReal_ofReal (hf.1 θ),ENNReal.toReal_ofReal ((hs n).2.1 (hist t m a,θ)).1,mul_assoc]
  | inr j =>
    by_cases e : y = a0 <;> simp [decision,chance,e,ENNReal.toReal_ofReal (hf.1 θ),ENNReal.toReal_ofReal (sub_nonneg.mpr ((hs n).2.1 (hist t m a,θ)).2)]

end

section
variable {S Θ A : Type*} [Fintype S] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]

private abbrev Pub (Θ A : Type*) (n : ℕ) := Fin n → Act Θ × A

private theorem shadowStage (p : Belief S) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (a0 : A)
    (φ : DynMech S Θ A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ Θ A) (hs : st.IsValid)
    (D : (n : ℕ) → Pub Θ A n → Θ → Act Θ → ℝ)
    (hD : ∀ n t m a θ j, decision st n t m a θ j = D n (publicHist m a) θ j)
    (H : (n : ℕ) → Word Θ A n → Pub Θ A n)
    (C : (n : ℕ) → S → Word Θ A n → Θ × A → ℝ)
    (P : (n : ℕ) → S → Word Θ A n → ℝ)
    (h0 : ∀ s x, P 0 s x = p.val s)
    (hrec : ∀ n s x y, P (n+1) s (Fin.snoc x y) = P n s x * C n s x y)
    (htrans : ∀ n s x (G : Pub Θ A (n+1) → ℝ),
      (∑ y : Rec Θ Θ A, f y.1 * (D n (H n x) y.1 y.2.1 *
        chance φ a0 n s (fun l => (H n x l).1) (fun l => (H n x l).2) y.2.1 y.2.2) *
        G (Fin.snoc (H n x) y.2)) = ∑ y, C n s x y * G (H (n+1) (Fin.snoc x y))) :
    ∀ n (g : S → Pub Θ A n → Rec Θ Θ A → ℝ),
      (∫ z, ∑ r, (stepLaw f a0 φ st n z {r}).toReal * g z.1 (pubHist z.2) r
        ∂playLaw (priorMeasure p.val) f a0 φ st n) =
      ∑ s, ∑ x, P n s x * ∑ y : Rec Θ Θ A, f y.1 * (D n (H n x) y.1 y.2.1 *
        chance φ a0 n s (fun l => (H n x l).1) (fun l => (H n x l).2) y.2.1 y.2.2) * g s (H n x) y := by
  classical
  let ρ := priorMeasure p.val
  have : IsProbabilityMeasure ρ := by constructor; simp [ρ,priorMeasure,Measure.finsetSum_apply,← ENNReal.ofReal_sum_of_nonneg (fun ω _ => p.property.1 ω),p.property.2]
  have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let law := playLaw ρ f a0 φ st
  let weight n (s : S) (b : Pub Θ A n) (y : Rec Θ Θ A) := f y.1 * (D n b y.1 y.2.1 *
    chance φ a0 n s (fun l => (b l).1) (fun l => (b l).2) y.2.1 y.2.2)
  have hw n (z : S × (Fin n → Rec Θ Θ A)) (y : Rec Θ Θ A) :
      (stepLaw f a0 φ st n z {y}).toReal = weight n z.1 (pubHist z.2) y := by
    rw [show z = (z.1,hist (fun i => (z.2 i).1) (fun i => (z.2 i).2.1) (fun i => (z.2 i).2.2)) from rfl]
    rw [show y = (y.1,y.2.1,y.2.2) from rfl,stepReal f hf a0 φ st hs,hD]; rfl
  have pub n (G : S → Pub Θ A n → ℝ) :
      (∫ z, G z.1 (pubHist z.2) ∂law n) = ∑ s, ∑ x, P n s x * G s (H n x) := by
    induction n with
    | zero =>
      rw [show law 0 = ρ.map (fun s => (s,fun i : Fin 0 => Fin.elim0 i)) from rfl,
        integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
        integral_fintype (Integrable.of_finite)]
      simp only [Fintype.sum_unique,h0,smul_eq_mul,measureReal_def]
      apply sum_congr rfl; intro s _
      have hp : ρ {s} = ENNReal.ofReal (p.val s) := by
        simp [ρ,priorMeasure,Measure.finsetSum_apply,Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,mul_ite]
      rw [hp,ENNReal.toReal_ofReal (p.property.1 s)]
      congr 2; apply Subsingleton.elim
    | succ n ih =>
      let g (s : S) (h : Fin n → Rec Θ Θ A) (r : Rec Θ Θ A) := G s (Fin.snoc (pubHist h) r.2)
      have e := prefixStatisticExpectation ρ f hf a0 φ hφ st hs (n+1) (Fin.last n) g
      have e1 (x : Fin (n+1) → Rec Θ Θ A) :
          Fin.snoc (α := fun _ : Fin (n+1) => Act Θ × A) (pubHist (Fin.init x)) (x (Fin.last n)).2 = pubHist x :=
        Fin.snoc_init_self (pubHist x)
      change (∫ z, G z.1 (Fin.snoc (pubHist (Fin.init z.2)) (z.2 (Fin.last n)).2) ∂law (n+1)) = _ at e
      simp only [e1] at e
      rw [e]; simp only [hw,g]
      change (∫ z, ∑ y, weight n z.1 (pubHist z.2) y * G z.1 (Fin.snoc (pubHist z.2) y.2) ∂law n) = _
      rw [ih (fun s b => ∑ y, weight n s b y * G s (Fin.snoc b y.2))]
      have split (F : Word Θ A (n+1) → ℝ) : ∑ y, F y = ∑ x : Word Θ A n, ∑ v, F (Fin.snoc x v) := by
        rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Θ × A)).sum_comp,Fintype.sum_prod_type,sum_comm]; rfl
      apply sum_congr rfl; intro s _
      conv_rhs => rw [split]
      apply sum_congr rfl; intro x _
      unfold weight
      rw [htrans n s x (G s)]
      simp only [mul_sum,hrec,mul_assoc]
  intro n g; simp only [hw]; exact pub n (fun s b => ∑ y, weight n s b y * g s b y)
end
private theorem massStep {Ω Θ A : Type*} (p : Ω → ℝ) (f : Θ → ℝ) (Q : Chance Ω Θ A)
    (n s) (x : Word Θ A n) (y : Θ × A) :
    mass p f Q (n+1) s (Fin.snoc (α := fun _ : Fin (n+1) => Θ × A) x y) =
      mass p f Q n s x * (f y.1 * Q n s (fun l => Sum.inl (x l).1) (fun l => (x l).2) (Sum.inl y.1) y.2) := by
  unfold mass; rw [Fin.prod_univ_castSucc,← mul_assoc]; congr 1
  · congr 1; apply prod_congr rfl; intro i _
    simp only [Fin.snoc_castSucc]
    have e (l : Fin i.val) :
        Fin.snoc (α := fun _ : Fin (n+1) => Θ × A) x y (l.castLE i.castSucc.isLt.le) = x (l.castLE i.isLt.le) :=
      Fin.snoc_castSucc (α := fun _ : Fin (n+1) => Θ × A) (p := x) (x := y) (i := l.castLE i.isLt.le)
    simp only [e]; rfl
  · simp [Fin.snoc_last,show ∀ l : Fin n, Fin.snoc (α := fun _ : Fin (n+1) => Θ × A) x y (l.castLE (Fin.last n).isLt.le) = x l from fun l => Fin.snoc_castSucc (α := fun _ : Fin (n+1) => Θ × A) (p := x) (x := y) (i := l)]

private def obs {Θ A : Type*} (y : Θ × A) : Act Θ × A := (Sum.inl y.1,y.2)

private noncomputable def mask {Θ A : Type*} {k n} (h : Word Θ A k) (a0 : A) (quit : Prop)
    (x : Word Θ A n) (i : Fin n) : Act Θ × A :=
  if quit ∧ Hit h (pre x i) then (Sum.inr (),a0) else obs (x i)

private theorem maskTag {Θ A : Type*} {k n} (h : Word Θ A k) (a0 : A) (quit : Prop) (x : Word Θ A n) :
    Hit (obs ∘ h) (mask h a0 quit x) ↔ Hit h x := by
  have get (e : k ≤ n) (i : Fin k) : mask h a0 quit x (i.castLE e) = obs (x (i.castLE e)) := by
    rw [mask,if_neg]; rintro ⟨_,h',_⟩; exact i.isLt.not_ge h'
  constructor
  · rintro ⟨e,hh⟩; refine ⟨e,funext fun i => ?_⟩
    have hh' := congrFun hh i
    change mask h a0 quit x (i.castLE e) = obs (h i) at hh'
    rw [get] at hh'; exact Prod.ext (Sum.inl.inj (congrArg Prod.fst hh')) (congrArg (fun z : Act Θ × A => z.2) hh')
  · rintro ⟨e,hh⟩; refine ⟨e,funext fun i => (get e i).trans (congrArg obs (congrFun hh i))⟩

private theorem maskFresh {Θ A : Type*} {k n} (h : Word Θ A k) (a0 : A) (quit : Prop) (x : Word Θ A n)
    (no : ¬ (quit ∧ Hit h x)) : mask h a0 quit x = obs ∘ x := by
  funext i; have hn : ¬ (quit ∧ Hit h (pre x i)) := by rintro ⟨b,e,eq⟩; exact no ⟨b,e.trans i.isLt.le,eq⟩
  simp [mask,hn]

private theorem maskStep {Θ A : Type*} {k n} (h : Word Θ A k) (a0 : A) (quit : Prop) (x : Word Θ A n) (y : Θ × A) :
    mask h a0 quit (Fin.snoc (α := fun _ : Fin (n+1) => Θ × A) x y) =
      Fin.snoc (mask h a0 quit x) (if quit ∧ Hit h x then (Sum.inr (),a0) else obs y) := by
  classical
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [mask,Fin.snoc_last]
    have e : pre (Fin.snoc (α := fun _ : Fin (n+1) => Θ × A) x y) (Fin.last n) = x :=
      funext fun l => Fin.snoc_castSucc (α := fun _ : Fin (n+1) => Θ × A) (p := x) (x := y) (i := l)
    simp only [e]
  · simp only [mask,Fin.snoc_castSucc]
    have e : pre (Fin.snoc (α := fun _ : Fin (n+1) => Θ × A) x y) j.castSucc = pre x j :=
      funext fun l => Fin.snoc_castSucc (α := fun _ : Fin (n+1) => Θ × A) (p := x) (x := y) (i := l.castLE j.isLt.le)
    simp only [e]

private noncomputable def actRow {Θ : Type*} (quit : Prop) (R : Θ → Θ → ℝ) (t : Θ) (j : Act Θ) : ℝ :=
  if quit then (if j = Sum.inr () then 1 else 0) else j.elim (R t) (fun _ => 0)

private theorem actRowProb {Θ : Type*} [Fintype Θ] (quit : Prop) (R : Θ → Θ → ℝ) (hr : ∀ t, R t ∈ stdSimplex ℝ Θ) (t : Θ) :
    actRow quit R t ∈ stdSimplex ℝ (Act Θ) := by
  classical
  by_cases e : quit
  · refine ⟨fun j => by dsimp [actRow]; split_ifs <;> norm_num,?_⟩
    simp [actRow,e]
  · refine ⟨fun j => ?_,?_⟩
    · cases j <;> simp only [actRow,if_neg e,Sum.elim_inl,Sum.elim_inr]; exacts [(hr t).1 _,le_rfl]
    · change ∑ j : Θ ⊕ Unit, _ = _
      simp [Fintype.sum_sum_type,actRow,e,(hr t).2]

private theorem reportFold {Θ A : Type*} [Fintype Θ] [Fintype A] (R : Θ → Θ → ℝ) (f : Θ → ℝ)
    (Q : Act Θ → A → ℝ) (G : Θ → Act Θ → A → ℝ) :
    (∑ y : Rec Θ Θ A, f y.1 * (actRow False R y.1 y.2.1 * Q y.2.1 y.2.2) * G y.1 y.2.1 y.2.2) =
    ∑ j, ∑ a, Q (Sum.inl j) a * ∑ t, f t * R t j * G t (Sum.inl j) a := by
  classical
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,actRow,if_false,Sum.elim_inl,Sum.elim_inr,zero_mul,mul_zero,sum_const_zero,add_zero,mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro j _
  rw [sum_comm]; apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro t _; ring

private theorem exitFold {Θ A : Type*} [Fintype Θ] [Fintype A] (R : Θ → Θ → ℝ) (f : Θ → ℝ) (a0 : A)
    (Q : Act Θ → A → ℝ) (hQ : ∀ a, Q (Sum.inr ()) a = if a = a0 then 1 else 0) (G : Θ → Act Θ → A → ℝ) :
    (∑ y : Rec Θ Θ A, f y.1 * (actRow True R y.1 y.2.1 * Q y.2.1 y.2.2) * G y.1 y.2.1 y.2.2) =
    ∑ t, f t * G t (Sum.inr ()) a0 := by
  classical
  simp [Fintype.sum_prod_type,Fintype.sum_sum_type,actRow,hQ,mul_ite,ite_mul]

private noncomputable def localRow {Θ : Type*} (tag quit : Prop) (σ : Θ → Θ → ℝ) (t : Θ) (j : Act Θ) : ℝ :=
  if tag then actRow quit σ t j else if j = Sum.inl t then 1 else 0

private theorem localProb {Θ : Type*} [Fintype Θ] (tag quit : Prop) (σ : Θ → Θ → ℝ)
    (hs : ∀ t, σ t ∈ stdSimplex ℝ Θ) t : localRow tag quit σ t ∈ stdSimplex ℝ _ := by
  classical
  change (fun j => localRow tag quit σ t j) ∈ _
  by_cases e : tag
  · simpa only [localRow,if_pos e] using actRowProb quit σ hs t
  · simp only [localRow,if_neg e]; exact ⟨fun j => by dsimp only; split_ifs <;> norm_num,by simp⟩

private theorem localStep {Θ A : Type*} [Fintype Θ] [Fintype A] (a0 : A)
    (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ) (σ : Θ → Θ → ℝ) (hs : IsUndetectable f σ)
    (tag quit : Prop) (Q : Act Θ → A → ℝ) (R : Θ → A → ℝ) (hr : ∀ j, R j ∈ stdSimplex ℝ A)
    (h0 : ∀ a, Q (Sum.inr ()) a = if a = a0 then 1 else 0)
    (he : ¬ (quit ∧ tag) → ∀ j a, Q (Sum.inl j) a = R j a)
    (u : A → Θ → ℝ) :
    let E (G : Θ → Act Θ → A → ℝ) := ∑ y : Rec Θ Θ A,
      f y.1 * (localRow tag quit σ y.1 y.2.1 * Q y.2.1 y.2.2) * G y.1 y.2.1 y.2.2
    let S (g : Θ × A → ℝ) := ∑ y, (f y.1 * R y.1 y.2) * g y
    (∀ G : Act Θ × A → ℝ, E (fun _ j a => G (j,a)) = S (fun y => G (if quit ∧ tag then (Sum.inr (),a0) else obs y))) ∧
    E (fun t _ a => u a t) = S (fun y => if tag then (if quit then u a0 y.1 else (∑ t, f t * σ t y.1 * u y.2 t) / f y.1) else u y.2 y.1) := by
  classical
  intro E S
  by_cases ht : tag
  · by_cases hq : quit
    · have fold (G : Θ → Act Θ → A → ℝ) : E G = ∑ t, f t * G t (Sum.inr ()) a0 := by
        simpa only [E,localRow,if_pos ht,show quit = True from propext ⟨fun _ => trivial,fun _ => hq⟩] using exitFold σ f a0 Q h0 G
      have collapse (g : Θ → ℝ) : S (fun y => g y.1) = ∑ t, f t * g t := by
        simp only [S,Fintype.sum_prod_type,← sum_mul,← mul_sum,fun j => (hr j).2,mul_one]
      constructor
      · intro G; rw [fold (fun _ j a => G (j,a))]; simp only [if_pos (And.intro hq ht)]; exact (collapse (fun _ => G (Sum.inr (),a0))).symm
      · rw [fold (fun t _ a => u a t)]; simp only [if_pos ht,if_pos hq]; exact (collapse _).symm
    · have hno : ¬(quit ∧ tag) := fun h => hq h.1
      have fold (G : Θ → Act Θ → A → ℝ) : E G = ∑ j, ∑ a, R j a * ∑ t, f t * σ t j * G t (Sum.inl j) a := by
        simpa only [E,localRow,if_pos ht,show quit = False from propext ⟨hq,False.elim⟩,he hno] using reportFold σ f Q G
      constructor
      · intro G; rw [fold (fun _ j a => G (j,a))]; simp only [if_neg hno,S,Fintype.sum_prod_type,obs,← sum_mul,hs.2]
        apply sum_congr rfl; intro j _; apply sum_congr rfl; intro a _; ring
      · rw [fold (fun t _ a => u a t)]; simp only [S,Fintype.sum_prod_type,if_pos ht,if_neg hq]
        apply sum_congr rfl; intro j _; apply sum_congr rfl; intro a _
        by_cases hz : f j = 0
        · have ez (t) : f t * σ t j = 0 := le_antisymm
            ((single_le_sum (s := univ) (f := fun t => f t*σ t j) (fun i _ => mul_nonneg (hf.1 _) ((hs.1 i).1 _)) (mem_univ t)).trans_eq ((hs.2 j).trans hz))
            (mul_nonneg (hf.1 _) ((hs.1 t).1 _))
          simp [hz,ez]
        · field_simp
  · have hno : ¬(quit ∧ tag) := fun h => ht h.2
    have fold (G : Θ → Act Θ → A → ℝ) : E G = S (fun y => G y.1 (Sum.inl y.1) y.2) := by
      simp [E,S,Fintype.sum_prod_type,localRow,ht,mul_ite,ite_mul,← sum_ite_irrel,he hno]
      apply sum_congr rfl; intro t _; rw [sum_comm]; simp
    exact ⟨fun G => by simpa only [if_neg hno,obs] using fold (fun _ j a => G (j,a)), by simpa only [if_neg ht] using fold (fun t _ a => u a t)⟩
section
variable {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]

private theorem maskedStage (p : Belief Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (u : A → Θ → Ω → ℝ) (φ : DynMech Ω Θ A) (hφ : φ.IsMarkov) (k) (h : Word Θ A k)
    (active quit : Prop) (σ : Θ → Θ → ℝ) (hσ : IsUndetectable f σ)
    (st : AgentStrategy Θ Θ A) (hs : st.IsValid)
    (hD : ∀ n t m a θ j, decision st n t m a θ j =
      localRow (active ∧ Hit (obs ∘ h) (publicHist m a)) quit σ θ j) :
    let P := mass p.val f (chance φ a0)
    ∀ T, avgPayoff (priorMeasure p.val) f a0 u φ st T = (1/(T:ℝ))*∑ i : Fin T,
      ∑ s, ∑ x : Word Θ A i.val, ∑ y : Θ × A, P (i.val+1) s (Fin.snoc x y) *
        (if active ∧ Hit h x then (if quit then u a0 y.1 s else reversePay f u σ y.2 y.1 s) else u y.2 y.1 s) := by
  classical
  intro P T
  let Q := chance φ a0
  let H (n) (x : Word Θ A n) := mask h a0 (active ∧ quit) x
  let D n (b : Pub Θ A n) := localRow (active ∧ Hit (obs ∘ h) b) quit σ
  let R n s (x : Word Θ A n) θ a := Q n s (fun i => Sum.inl (x i).1) (fun i => (x i).2) (Sum.inl θ) a
  let C n s (x : Word Θ A n) (y : Θ × A) := f y.1 * R n s x y.1 y.2
  have rec' n s (x : Word Θ A n) (y : Θ × A) : P (n+1) s (Fin.snoc x y) = P n s x * C n s x y := massStep p.val f Q n s x y
  have fresh n s (x : Word Θ A n) (hn : ¬(quit ∧ (active ∧ Hit h x))) (j a) :
      Q n s (fun l => (H n x l).1) (fun l => (H n x l).2) (Sum.inl j) a = R n s x j a := by
    have he : ¬((active ∧ quit) ∧ Hit h x) := fun hh => hn ⟨hh.1.2,hh.1.1,hh.2⟩
    simp only [H,maskFresh h a0 (active ∧ quit) x he]; rfl
  have branch n s (x : Word Θ A n) := localStep a0 f hf σ hσ (active ∧ Hit h x) quit
    (Q n s (fun l => (H n x l).1) (fun l => (H n x l).2)) (R n s x)
    (fun j => chanceProb φ hφ a0 ..) (fun a => by by_cases e : a = a0 <;> simp [Q,chance,e]) (fresh n s x) (fun a θ => u a θ s)
  have tagEq n (x : Word Θ A n) : D n (H n x) = localRow (active ∧ Hit h x) quit σ := by simp only [D,H,maskTag]
  have evo n s (x : Word Θ A n) (g : Pub Θ A (n+1) → ℝ) :
      (∑ y : Rec Θ Θ A, f y.1 * (D n (H n x) y.1 y.2.1 *
        chance φ a0 n s (fun l => (H n x l).1) (fun l => (H n x l).2) y.2.1 y.2.2) *
        g (Fin.snoc (H n x) y.2)) = ∑ y, C n s x y * g (H (n+1) (Fin.snoc x y)) := by
    rw [tagEq]
    have he : ((active ∧ quit) ∧ Hit h x) ↔ (quit ∧ (active ∧ Hit h x)) := by tauto
    by_cases b : quit ∧ (active ∧ Hit h x) <;> simpa only [H,maskStep,he,C,Q,b,true_and,if_true,if_false] using (branch n s x).1 (fun q => g (Fin.snoc (H n x) q))
  have hstage := shadowStage p f hf a0 φ hφ st hs D hD H C P (fun s x => by simp [P,mass]) rec' evo
  let ρ := priorMeasure p.val
  have : IsProbabilityMeasure ρ := by constructor; simp [ρ,priorMeasure,Measure.finsetSum_apply,← ENNReal.ofReal_sum_of_nonneg (fun ω _ => p.property.1 ω),p.property.2]
  have : DiscreteMeasurableSpace (Θ ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let law := playLaw ρ f a0 φ st
  have hprob : IsProbabilityMeasure (law T) := by
    exact playProb ρ f hf a0 φ hφ st hs T
  unfold avgPayoff
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => Integrable.of_finite (μ := law T))]
  congr 1; apply sum_congr rfl; intro i _
  have hi := prefixStatisticExpectation ρ f hf a0 φ hφ st hs T i (fun s _ r => u r.2.2 r.1 s)
  refine hi.trans ((hstage i.val (fun s _ r => u r.2.2 r.1 s)).trans ?_)
  apply sum_congr rfl; intro s _; apply sum_congr rfl; intro x _
  rw [tagEq]; have hb := (branch i.val s x).2
  change (P i.val s x * _) = _
  convert! congrArg (fun z => P i.val s x * z) hb using 1
  simp only [mul_sum,rec',mul_assoc,reversePay,C]
end
private theorem hitSnoc {X : Type*} {k n : ℕ} (e : k ≤ n) (h : Fin k → X) (x : Fin n → X) (y : X) :
    Hit h (Fin.snoc (α := fun _ : Fin (n+1) => X) x y) ↔ Hit h x := by
  have eq : take (e.trans (Nat.le_succ n)) (Fin.snoc (α := fun _ : Fin (n+1) => X) x y) = take e x :=
    funext fun l => Fin.snoc_castSucc (α := fun _ : Fin (n+1) => X) (p := x) (x := y) (i := l.castLE e)
  exact ⟨fun ⟨_,hh⟩ => ⟨e,eq.symm.trans hh⟩,fun ⟨_,hh⟩ => ⟨_,eq.trans hh⟩⟩

private theorem tailTest {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (P : (n : ℕ) → Ω → Word Θ A n → ℝ)
    (hP : ∀ n, (fun z : Ω × Word Θ A n => P n z.1 z.2) ∈ stdSimplex ℝ _)
    (hp : ∀ k n (e : k ≤ n) s (h : Word Θ A k), ∑ x, (if take e x = h then P n s x else 0) = P k s h)
    (k) (h : Word Θ A k) (g : A → Θ → Ω → ℝ) :
    Tendsto (fun T => test P h T g - (1/(T:ℝ))*∑ i : Fin T,
      ∑ s, ∑ x : Word Θ A i.val, ∑ y : Θ × A, P (i.val+1) s (Fin.snoc x y) *
        (if Hit h x then g y.2 y.1 s else 0)) atTop (𝓝 0) := by
  classical
  apply (prefixContinuationTest P hP hp k h g).congr
  intro T; congr 2; apply sum_congr rfl; intro i _
  by_cases e : k ≤ i.val
  · simp only [if_pos e]; apply sum_congr rfl; intro s _
    rw [← (Fin.snocEquiv (fun _ : Fin (i.val+1) => Θ × A)).sum_comp,Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
    change (if Hit h (Fin.snoc (α := fun _ : Fin (i.val+1) => Θ × A) x y) then _ else _) = _
    have ey : (Fin.snocEquiv (fun _ : Fin (i.val+1) => Θ × A)) (y,x) = Fin.snoc x y := rfl
    simp only [ey,hitSnoc e,Fin.snoc_last,mul_ite,mul_zero]
  · have hn (x : Word Θ A i.val) : ¬Hit h x := fun hh => e hh.choose
    simp only [if_neg e,hn,if_false,mul_zero,sum_const_zero]

theorem solution {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [DecidableEq A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (p : Belief Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (u : A → Θ → Ω → ℝ) (φ : DynMech Ω Θ A) (hφ : φ.IsMarkov) :
    let P := mass p.val f (chance φ a0)
    (∀ g : A → Θ → Ω → ℝ, Tendsto (fun T => test P (Fin.elim0 : Word Θ A 0) T g -
      avgPayoff (priorMeasure p.val) f a0 g φ truthful T) atTop (𝓝 0)) ∧
    ∀ k (h : Word Θ A k) (quit : Prop) (σ : Θ → Θ → ℝ), IsUndetectable f σ →
      ∃ st : AgentStrategy Θ Θ A, st.IsValid ∧ Tendsto (fun T =>
        test P h T (fun a t s => (if quit then u a0 t s else reversePay f u σ a t s) - u a t s) -
        (avgPayoff (priorMeasure p.val) f a0 u φ st T - avgPayoff (priorMeasure p.val) f a0 u φ truthful T))
        atTop (𝓝 0) := by
  classical
  intro P
  have ht : (truthful : AgentStrategy Θ Θ A).IsValid :=
    fun _ => ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩,by dsimp [truthful]; infer_instance⟩
  have tr n (t : Fin n → Θ) m a θ j : decision (truthful : AgentStrategy Θ Θ A) n t m a θ j = if j = Sum.inl θ then 1 else 0 := by
    cases j with
    | inl v => by_cases e : θ = v <;> simp [decision,truthful,Kernel.deterministic_apply,Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,e,eq_comm]
    | inr v => simp [decision,truthful]
  let idrow (t j : Θ) := if j = t then (1:ℝ) else 0
  have hid : IsUndetectable f idrow := ⟨fun t => ⟨fun j => by dsimp [idrow]; split_ifs <;> norm_num, by simp [idrow]⟩,fun j => by simp [idrow,mul_ite]⟩
  have truth (g : A → Θ → Ω → ℝ) (T : ℕ) :
      avgPayoff (priorMeasure p.val) f a0 g φ truthful T = (1/(T:ℝ))*∑ i : Fin T,
        ∑ s, ∑ x : Word Θ A i.val, ∑ y : Θ × A, P (i.val+1) s (Fin.snoc x y) * g y.2 y.1 s := by
    have hb := maskedStage p f hf a0 g φ hφ 0 Fin.elim0 False False idrow hid truthful ht
      (by intros; simp only [tr,localRow,false_and,if_false]) T
    simpa only [false_and,if_false] using hb
  have hp := truthfulPrefixMass p.val p.property f hf (chance φ a0) (chanceProb φ hφ a0)
  constructor
  · intro g
    apply (tailTest P hp.1 hp.2.1 0 Fin.elim0 g).congr
    intro T; rw [truth]
    have he {n} (x : Word Θ A n) : Hit (Fin.elim0 : Word Θ A 0) x := ⟨Nat.zero_le _,Subsingleton.elim ..⟩
    simp only [he,if_true]
  · intro k h quit σ hσ
    have ne : Nonempty Θ := by by_contra! hh; letI : IsEmpty Θ := hh; simpa using hf.2
    let pol : Policy Θ Θ A := fun _ _ m a => localRow (True ∧ Hit (obs ∘ h) (publicHist m a)) quit σ
    obtain ⟨st,hs,hD⟩ := realizeDecision (Classical.choice ne) pol (fun _ _ _ _ t => localProb _ _ σ hσ.1 t)
    refine ⟨st,hs,?_⟩
    let d (a : A) (t : Θ) (s : Ω) := (if quit then u a0 t s else reversePay f u σ a t s) - u a t s
    have ha := maskedStage p f hf a0 u φ hφ k h True quit σ hσ st hs (by rw [hD]; intros; rfl)
    apply (tailTest P hp.1 hp.2.1 k h d).congr
    intro T; rw [ha,truth,← mul_sub,← sum_sub_distrib]
    congr 2; apply sum_congr rfl; intro i _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro s _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro x _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro y _
    by_cases e : Hit h x <;> simp [d,e,P,mul_sub]
