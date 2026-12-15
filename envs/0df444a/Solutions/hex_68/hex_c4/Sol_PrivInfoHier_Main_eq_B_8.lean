-- Prove2me | solution 1 for PrivInfoHier.Main.eq_B_8
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:33:39.6044+00:00
-- url     : https://prove2.me/submissions/958ea84a-6e90-4868-a393-c20c341ca3eb

import Mathlib
import Definitions.hex_de.hex_04.Def_PrivInfoHier_Main_Model
import Definitions.hex_5a.hex_c6.Def_PrivInfoHier_Main_Filter
import Definitions.hex_0b.hex_b9.Def_PrivInfoHier_Main_B1

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open PrivInfoHier.Main

set_option linter.unusedSectionVars false

namespace P2MAux

variable {𝒳 ℛ 𝒴 : Type} [MeasurableSpace ℛ] [MeasurableSpace 𝒴]

def pref (n : ℕ) (p : Path ℛ 𝒴) : Hist ℛ 𝒴 n := fun j => p j

lemma measurable_pref (n : ℕ) : Measurable (pref (ℛ := ℛ) (𝒴 := 𝒴) n) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

instance (P : Process 𝒳 ℛ 𝒴) (A : RequestStrategy ℛ 𝒴) (x : 𝒳) :
    IsProbabilityMeasure (interLaw P A x) := by
  unfold interLaw; infer_instance

lemma marginal_zero (P : Process 𝒳 ℛ 𝒴) (A : RequestStrategy ℛ 𝒴) (x : 𝒳) :
    (interLaw P A x).map (fun ω => ω 0) = roundKernel P A x 0 isEmptyElim := by
  unfold interLaw Kernel.trajMeasure
  have h0 : (fun ω : Path ℛ 𝒴 => ω 0) =
      (fun y : (Π i : Finset.Iic 0, ℛ × 𝒴) => y ⟨0, by simp⟩) ∘ Preorder.frestrictLe 0 := rfl
  have hg : Measurable (fun y : (Π i : Finset.Iic 0, ℛ × 𝒴) => y ⟨0, by simp⟩) := by fun_prop
  rw [h0, ← Measure.map_map hg (Preorder.measurable_frestrictLe 0),
    Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0)]
  simp only [Kernel.traj_map_frestrictLe]
  rw [Kernel.partialTraj_self, Measure.id_comp, Measure.map_map hg (by fun_prop)]
  have : ((fun y : (Π i : Finset.Iic 0, ℛ × 𝒴) => y ⟨0, by simp⟩) ∘
      ⇑(MeasurableEquiv.piUnique fun i : Finset.Iic 0 => ℛ × 𝒴).symm) = id := by
    funext x; rfl
  rw [this, Measure.map_id]

lemma lintegral_pair_succ (P : Process 𝒳 ℛ 𝒴) (A : RequestStrategy ℛ 𝒴) (x : 𝒳) (m : ℕ)
    (f : Hist ℛ 𝒴 (m + 1) × (ℛ × 𝒴) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f (pref (m + 1) ω, ω (m + 1)) ∂(interLaw P A x) =
      ∫⁻ ω, ∫⁻ y, f (pref (m + 1) ω, y)
        ∂(roundKernel P A x (m + 1) (pref (m + 1) ω)) ∂(interLaw P A x) := by
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => ℛ × 𝒴) (μ₀ := roundKernel P A x 0 isEmptyElim) (κ := stepKernel P A x) (a := m)
  have h' : ((interLaw P A x).map (Preorder.frestrictLe m)) ⊗ₘ stepKernel P A x m =
      (interLaw P A x).map (fun x => (Preorder.frestrictLe m x, x (m + 1))) := h
  clear h
  set μ := interLaw P A x with hμ
  have hmt : Measurable (toHist (ℛ := ℛ) (𝒴 := 𝒴) m) := measurable_toHist m
  have h1 : ∫⁻ ω, f (pref (m + 1) ω, ω (m + 1)) ∂μ =
      ∫⁻ z, f (toHist m z.1, z.2) ∂(μ.map (fun x => (Preorder.frestrictLe m x, x (m + 1)))) := by
    rw [lintegral_map]
    · rfl
    · exact hf.comp (hmt.comp measurable_fst |>.prodMk measurable_snd)
    · exact (Preorder.measurable_frestrictLe m).prodMk (measurable_pi_apply _)
  rw [h1, ← h', Measure.lintegral_compProd]
  · rw [lintegral_map]
    · rfl
    · exact (hf.comp (hmt.comp measurable_fst |>.prodMk measurable_snd)).lintegral_kernel_prod_right'
    · exact Preorder.measurable_frestrictLe m
  · exact hf.comp (hmt.comp measurable_fst |>.prodMk measurable_snd)

lemma lintegral_pair (P : Process 𝒳 ℛ 𝒴) (A : RequestStrategy ℛ 𝒴) (x : 𝒳) (n : ℕ)
    (f : Hist ℛ 𝒴 n × (ℛ × 𝒴) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f (pref n ω, ω n) ∂(interLaw P A x) =
      ∫⁻ ω, ∫⁻ y, f (pref n ω, y)
        ∂(roundKernel P A x n (pref n ω)) ∂(interLaw P A x) := by
  cases n with
  | zero =>
    have hp : ∀ ω : Path ℛ 𝒴, pref 0 ω = isEmptyElim := fun ω => funext fun t => t.elim0
    simp only [hp]
    rw [lintegral_const, measure_univ, mul_one]
    have : ∫⁻ ω, f (isEmptyElim, ω 0) ∂(interLaw P A x) =
        ∫⁻ y, f (isEmptyElim, y) ∂((interLaw P A x).map (fun ω => ω 0)) := by
      rw [lintegral_map]
      · exact hf.comp (measurable_const.prodMk measurable_id)
      · exact measurable_pi_apply 0
    rw [this, marginal_zero]
  | succ m => exact lintegral_pair_succ P A x m f hf

/-- probability of a prefix event intersected with a next-round event -/
lemma measure_pref_inter (P : Process 𝒳 ℛ 𝒴) (A : RequestStrategy ℛ 𝒴) (x : 𝒳) (n : ℕ)
    (S : Set (Hist ℛ 𝒴 n)) (hS : MeasurableSet S) (B : Set (ℛ × 𝒴)) (hB : MeasurableSet B) :
    interLaw P A x (pref n ⁻¹' S ∩ {p | p n ∈ B}) =
      ∫⁻ ω in pref n ⁻¹' S, roundKernel P A x n (pref n ω) B ∂(interLaw P A x) := by
  have hf : Measurable (fun z : Hist ℛ 𝒴 n × (ℛ × 𝒴) =>
      S.indicator (fun _ => (1:ℝ≥0∞)) z.1 * B.indicator (fun _ => (1:ℝ≥0∞)) z.2) :=
    ((measurable_const.indicator hS).comp measurable_fst).mul
      ((measurable_const.indicator hB).comp measurable_snd)
  have hmS : MeasurableSet (pref (ℛ := ℛ) (𝒴 := 𝒴) n ⁻¹' S) := measurable_pref n hS
  have e1 : interLaw P A x (pref n ⁻¹' S ∩ {p | p n ∈ B}) =
      ∫⁻ ω, S.indicator (fun _ => (1:ℝ≥0∞)) (pref n ω) * B.indicator (fun _ => (1:ℝ≥0∞)) (ω n) ∂(interLaw P A x) := by
    have hset : MeasurableSet (pref n ⁻¹' S ∩ {p : Path ℛ 𝒴 | p n ∈ B}) :=
      hmS.inter (measurable_pi_apply n hB)
    rw [← lintegral_indicator_one hset]
    congr 1; funext ω
    by_cases h1 : pref n ω ∈ S <;> by_cases h2 : ω n ∈ B <;>
      simp [Set.indicator, h1, h2]
  rw [e1, lintegral_pair P A x n _ hf, ← lintegral_indicator hmS]
  congr 1; funext ω
  by_cases h1 : pref n ω ∈ S
  · simp only [h1, Set.indicator_of_mem, one_mul, Set.mem_preimage]
    rw [lintegral_indicator_const hB, one_mul]
  · simp [Set.indicator, h1]


section B1

variable {𝒳 ℛ : Type} [MeasurableSpace ℛ] (θ : Set.Ioo (0 : ℝ) 1)

lemma bernE_apply (b : Bool) :
    bernE θ {b} = if b then ENNReal.ofReal θ.1 else ENNReal.ofReal (1 - θ.1) := by
  cases b <;> simp [bernE, Measure.add_apply, Measure.smul_apply]

lemma b1Rule_law_e (n : ℕ) (hr : Hist ℛ (B1Out 𝒳) n × ℛ) (x : 𝒳) (b : Bool) :
    (b1Rule 𝒳 ℛ θ n hr).law x {c | c.e = b} = bernE θ {b} := by
  have h1 : ∀ x, (mSafe 𝒳 θ).law x {c | c.e = b} = bernE θ {b} := by
    intro x
    simp only [mSafe]
    rw [Measure.map_apply measurable_from_top (MeasurableSpace.measurableSet_top)]
    congr 1
  have h2 : ∀ x, (mUnsafe 𝒳 θ).law x {c | c.e = b} = bernE θ {b} := by
    intro x
    simp only [mUnsafe]
    rw [Measure.map_apply measurable_from_top (MeasurableSpace.measurableSet_top)]
    congr 1
  cases n with
  | zero => exact h1 x
  | succ k =>
    simp only [b1Rule]
    split_ifs
    · exact h2 x
    · exact h1 x

lemma round_e (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) (n : ℕ) (h : Hist ℛ (B1Out 𝒳) n)
    (b : Bool) :
    roundKernel (b1Process 𝒳 ℛ θ) A x n h {y | y.2.e = b} = bernE θ {b} := by
  have hA := A.isMarkov n
  unfold roundKernel
  have hB : MeasurableSet {y : ℛ × B1Out 𝒳 | y.2.e = b} :=
    measurable_snd (MeasurableSpace.measurableSet_top (s := {c : B1Out 𝒳 | c.e = b}))
  rw [Kernel.compProd_apply hB]
  have : ∀ r : ℛ, mechKernel (b1Process 𝒳 ℛ θ) x n (h, r) (Prod.mk r ⁻¹' {y | y.2.e = b})
      = bernE θ {b} := by
    intro r
    exact b1Rule_law_e θ n (h, r) x b
  simp only [this, lintegral_const, measure_univ, mul_one]

def G (n : ℕ) : Set (Path ℛ (B1Out 𝒳)) := {p | ∀ k < n, (p k).2.e = false}

def SG (n : ℕ) : Set (Hist ℛ (B1Out 𝒳) n) := {h | ∀ j, (h j).2.e = false}

lemma measurableSet_SG (n : ℕ) : MeasurableSet (SG (𝒳 := 𝒳) (ℛ := ℛ) n) := by
  have : SG (𝒳 := 𝒳) (ℛ := ℛ) n = ⋂ j, (fun h : Hist ℛ (B1Out 𝒳) n => (h j).2) ⁻¹' {c | c.e = false} := by
    ext h; simp [SG]
  rw [this]
  exact MeasurableSet.iInter fun j =>
    (measurable_snd.comp (measurable_pi_apply j)) (MeasurableSpace.measurableSet_top)

lemma G_eq_pref (n : ℕ) : G (𝒳 := 𝒳) (ℛ := ℛ) n = pref n ⁻¹' SG n := by
  ext p
  simp only [G, SG, pref, Set.mem_ofPred_eq, Set.mem_preimage]
  exact ⟨fun h j => h j j.2, fun h k hk => h ⟨k, hk⟩⟩

lemma measurableSet_G (n : ℕ) : MeasurableSet (G (𝒳 := 𝒳) (ℛ := ℛ) n) := by
  rw [G_eq_pref]; exact measurable_pref n (measurableSet_SG n)

lemma measure_G_inter (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) (n : ℕ) (b : Bool) :
    interLaw (b1Process 𝒳 ℛ θ) A x (G n ∩ {p | (p n).2.e = b}) =
      bernE θ {b} * interLaw (b1Process 𝒳 ℛ θ) A x (G n) := by
  have hB : MeasurableSet {y : ℛ × B1Out 𝒳 | y.2.e = b} :=
    measurable_snd (MeasurableSpace.measurableSet_top (s := {c : B1Out 𝒳 | c.e = b}))
  have := measure_pref_inter (b1Process 𝒳 ℛ θ) A x n (SG n) (measurableSet_SG n) _ hB
  rw [← G_eq_pref] at this
  simp only [Set.mem_ofPred_eq] at this
  rw [this]
  simp only [round_e]
  rw [setLIntegral_const]

lemma measure_G (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) (n : ℕ) :
    interLaw (b1Process 𝒳 ℛ θ) A x (G n) = ENNReal.ofReal ((1 - θ.1) ^ n) := by
  induction n with
  | zero =>
    have : G (𝒳 := 𝒳) (ℛ := ℛ) 0 = Set.univ := by ext p; simp [G]
    rw [this, measure_univ]; simp
  | succ n ih =>
    have : G (𝒳 := 𝒳) (ℛ := ℛ) (n + 1) = G n ∩ {p | (p n).2.e = false} := by
      ext p; simp only [G, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro h; exact ⟨fun k hk => h k (by omega), h n (by omega)⟩
      · rintro ⟨h1, h2⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact h1 k hk
        · exact h2
    rw [this, measure_G_inter, ih, bernE_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (by linarith [θ.2.2]), pow_succ, mul_comm]

end B1


section TMsec

variable {𝒳 ℛ : Type} [MeasurableSpace ℛ] (θ : Set.Ioo (0 : ℝ) 1)

lemma mSafe_ne_mUnsafe (x : 𝒳) : mSafe 𝒳 θ ≠ mUnsafe 𝒳 θ := by
  intro h
  have h1 := congrArg (fun m : Mechanism 𝒳 (B1Out 𝒳) => m.law x {c | c.db = none}) h
  simp only [mSafe, mUnsafe] at h1
  rw [Measure.map_apply measurable_from_top (MeasurableSpace.measurableSet_top),
    Measure.map_apply measurable_from_top (MeasurableSpace.measurableSet_top)] at h1
  have e1 : (fun e : Bool => (⟨none, e⟩ : B1Out 𝒳)) ⁻¹' {c | c.db = none} = Set.univ := by
    ext; simp
  have e2 : (fun e : Bool => (⟨some x, e⟩ : B1Out 𝒳)) ⁻¹' {c | c.db = none} = ∅ := by
    ext; simp
  rw [e1, e2, measure_univ, measure_empty] at h1
  exact one_ne_zero h1

lemma realisedMech_succ (k : ℕ) (p : Path ℛ (B1Out 𝒳)) :
    realisedMech (b1Process 𝒳 ℛ θ) (k + 1) p = if (p k).2.e then mUnsafe 𝒳 θ else mSafe 𝒳 θ := rfl

lemma mem_unsafe_iff (x : 𝒳) (p : Path ℛ (B1Out 𝒳)) (k : ℕ) :
    realisedMech (b1Process 𝒳 ℛ θ) k p = mUnsafe 𝒳 θ ↔ ∃ j, k = j + 1 ∧ (p j).2.e = true := by
  cases k with
  | zero =>
    have : ¬ ∃ j, (0:ℕ) = j + 1 ∧ (p j).2.e = true := by
      rintro ⟨j, hj, _⟩; omega
    simp only [this, iff_false]
    exact mSafe_ne_mUnsafe θ x
  | succ k =>
    rw [realisedMech_succ]
    constructor
    · intro h
      refine ⟨k, rfl, ?_⟩
      by_contra hc
      simp only [Bool.not_eq_true] at hc
      rw [hc] at h
      exact mSafe_ne_mUnsafe θ x h
    · rintro ⟨j, hj, he⟩
      cases hj
      simp [he]

lemma TM_eq_succ_iff (x : 𝒳) (p : Path ℛ (B1Out 𝒳)) (t : ℕ) :
    TM 𝒳 ℛ θ p = t + 1 ↔ p ∈ G t ∩ {p | (p t).2.e = true} := by
  unfold TM
  set s := {k : ℕ | realisedMech (b1Process 𝒳 ℛ θ) k p = mUnsafe 𝒳 θ} with hs
  have hmem : ∀ k, k ∈ s ↔ ∃ j, k = j + 1 ∧ (p j).2.e = true := fun k => mem_unsafe_iff θ x p k
  simp only [G, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    have hne : s.Nonempty := by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty] at hc
      rw [hc, Nat.sInf_empty] at h; omega
    have hin := Nat.sInf_mem hne
    rw [h, hmem] at hin
    obtain ⟨j, hj, he⟩ := hin
    have hjt : j = t := by omega
    subst hjt
    refine ⟨fun k hk => ?_, he⟩
    have hnot : k + 1 ∉ s := Nat.notMem_of_lt_sInf (by omega)
    rw [hmem] at hnot
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    exact hnot ⟨k, rfl, hc⟩
  · rintro ⟨h1, h2⟩
    have hin : t + 1 ∈ s := (hmem _).2 ⟨t, rfl, h2⟩
    apply le_antisymm (Nat.sInf_le hin)
    apply le_csInf ⟨_, hin⟩
    intro m hm
    rw [hmem] at hm
    obtain ⟨j, rfl, hj⟩ := hm
    by_contra hc
    have := h1 j (by omega)
    rw [this] at hj; exact Bool.false_ne_true hj

lemma TM_le_sub (x : 𝒳) (t : ℕ) :
    {p : Path ℛ (B1Out 𝒳) | TM 𝒳 ℛ θ p ≤ t} ⊆ (G t)ᶜ ∪ ⋂ n, G n := by
  intro p hp
  simp only [Set.mem_ofPred_eq] at hp
  by_cases hg : p ∈ G t
  · right
    simp only [Set.mem_iInter]
    intro n
    simp only [G, Set.mem_ofPred_eq]
    intro k hk
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    have hin : k + 1 ∈ {k : ℕ | realisedMech (b1Process 𝒳 ℛ θ) k p = mUnsafe 𝒳 θ} :=
      (mem_unsafe_iff θ x p _).2 ⟨k, rfl, hc⟩
    have hsm := Nat.sInf_mem ⟨_, hin⟩
    rw [Set.mem_ofPred_eq, mem_unsafe_iff θ x] at hsm
    obtain ⟨j, hj, hje⟩ := hsm
    unfold TM at hp
    rw [hj] at hp
    have := hg j (by omega)
    rw [this] at hje; exact Bool.false_ne_true hje
  · left; exact hg

lemma compl_G_sub (x : 𝒳) (t : ℕ) :
    (G t)ᶜ ⊆ {p : Path ℛ (B1Out 𝒳) | TM 𝒳 ℛ θ p ≤ t} := by
  intro p hp
  simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Bool.not_eq_false] at hp
  obtain ⟨k, hk, he⟩ := hp
  have hin : k + 1 ∈ {k : ℕ | realisedMech (b1Process 𝒳 ℛ θ) k p = mUnsafe 𝒳 θ} :=
    (mem_unsafe_iff θ x p _).2 ⟨k, rfl, he⟩
  simp only [Set.mem_ofPred_eq, TM]
  exact (Nat.sInf_le hin).trans (by omega)

lemma measure_iInter_G (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) :
    interLaw (b1Process 𝒳 ℛ θ) A x (⋂ n, G n) = 0 := by
  have ht : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((1 - θ.1) ^ n)) Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [θ.2.2]) (by linarith [θ.2.1]))
  apply le_antisymm _ (zero_le)
  apply ge_of_tendsto' ht
  intro n
  rw [← measure_G θ A x n]
  exact measure_mono (Set.iInter_subset _ n)

lemma measure_TM_le (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) (t : ℕ) :
    interLaw (b1Process 𝒳 ℛ θ) A x {p | TM 𝒳 ℛ θ p ≤ t} = ENNReal.ofReal (1 - (1 - θ.1) ^ t) := by
  have hc : interLaw (b1Process 𝒳 ℛ θ) A x (G t)ᶜ = ENNReal.ofReal (1 - (1 - θ.1) ^ t) := by
    rw [prob_compl_eq_one_sub (measurableSet_G t), measure_G,
      ENNReal.ofReal_sub _ (pow_nonneg (by linarith [θ.2.2]) _), ENNReal.ofReal_one]
  apply le_antisymm
  · calc _ ≤ interLaw (b1Process 𝒳 ℛ θ) A x ((G t)ᶜ ∪ ⋂ n, G n) := measure_mono (TM_le_sub θ x t)
      _ ≤ interLaw (b1Process 𝒳 ℛ θ) A x (G t)ᶜ + interLaw (b1Process 𝒳 ℛ θ) A x (⋂ n, G n) :=
          measure_union_le _ _
      _ = _ := by rw [measure_iInter_G, add_zero, hc]
  · rw [← hc]; exact measure_mono (compl_G_sub θ x t)

lemma measure_TM_eq (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) (t : ℕ) :
    interLaw (b1Process 𝒳 ℛ θ) A x {p | TM 𝒳 ℛ θ p = t + 1} = ENNReal.ofReal ((1 - θ.1) ^ t * θ.1) := by
  have : {p : Path ℛ (B1Out 𝒳) | TM 𝒳 ℛ θ p = t + 1} = G t ∩ {p | (p t).2.e = true} := by
    ext p; exact TM_eq_succ_iff θ x p t
  rw [this, measure_G_inter, measure_G, bernE_apply]
  simp only [↓reduceIte]
  rw [← ENNReal.ofReal_mul θ.2.1.le, mul_comm]

lemma quantile_TM (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    quantile (interLaw (b1Process 𝒳 ℛ θ) A x) (TM 𝒳 ℛ θ) u
      = ((⌈Real.log (1 - u) / Real.log (1 - θ.1)⌉₊ : ℕ) : ℝ≥0∞) := by
  unfold quantile
  simp only [measure_TM_le]
  set c := Real.log (1 - u) / Real.log (1 - θ.1) with hc
  have hθ1 : 0 < 1 - θ.1 := by linarith [θ.2.2]
  have hlθ : Real.log (1 - θ.1) < 0 := Real.log_neg hθ1 (by linarith [θ.2.1])
  have key : ∀ t : ℕ, ENNReal.ofReal u ≤ ENNReal.ofReal (1 - (1 - θ.1) ^ t) ↔ c ≤ t := by
    intro t
    rw [ENNReal.ofReal_le_ofReal_iff (by
      have : (1 - θ.1) ^ t ≤ 1 := pow_le_one₀ hθ1.le (by linarith [θ.2.1])
      linarith)]
    rw [hc, div_le_iff_of_neg hlθ]
    have hp : 0 < (1 - θ.1) ^ t := pow_pos hθ1 t
    rw [← Real.log_pow, Real.log_le_log_iff hp (by linarith)]
    constructor <;> intro h <;> linarith
  simp only [key]
  apply le_antisymm
  · exact iInf₂_le ⌈c⌉₊ (Nat.le_ceil c)
  · exact le_iInf₂ fun t ht => Nat.cast_le.2 (Nat.ceil_le.2 ht)

end TMsec


section DP

variable {𝒳 ℛ : Type} [MeasurableSpace ℛ] (θ : Set.Ioo (0 : ℝ) 1)

lemma measurable_snoc (n : ℕ) :
    Measurable (fun z : Hist ℛ (B1Out 𝒳) n × (ℛ × B1Out 𝒳) =>
      (Fin.snoc z.1 z.2 : Hist ℛ (B1Out 𝒳) (n + 1))) := by
  refine measurable_pi_lambda _ (fun j => ?_)
  cases j using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact measurable_snd
  | cast i => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp measurable_fst

lemma pref_succ (n : ℕ) (p : Path ℛ (B1Out 𝒳)) : pref (n + 1) p = Fin.snoc (pref n p) (p n) := by
  funext j
  cases j using Fin.lastCases with
  | last => simp [pref]
  | cast i => simp [pref]

/-- prefix sets where all indicators but the last are `s` -/
def W (n : ℕ) : Set (Hist ℛ (B1Out 𝒳) n) := {h | ∀ j : Fin n, j.val + 1 < n → (h j).2.e = false}

lemma measurableSet_W (n : ℕ) : MeasurableSet (W (𝒳 := 𝒳) (ℛ := ℛ) n) := by
  have : W (𝒳 := 𝒳) (ℛ := ℛ) n = ⋂ j : Fin n, {h | j.val + 1 < n → (h j).2.e = false} := by
    ext h; simp [W]
  rw [this]
  refine MeasurableSet.iInter fun j => ?_
  by_cases hj : j.val + 1 < n
  · simp only [hj, true_implies]
    exact (measurable_snd.comp (measurable_pi_apply j))
      (MeasurableSpace.measurableSet_top (s := {c : B1Out 𝒳 | c.e = false}))
  · simp [hj]

lemma G_eq_W (n : ℕ) : G (𝒳 := 𝒳) (ℛ := ℛ) n = pref (n + 1) ⁻¹' W (n + 1) := by
  ext p
  simp only [G, W, pref, Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · intro h j hj; exact h j (by omega)
  · intro h k hk; exact h ⟨k, by omega⟩ (by simp; omega)

lemma SG_sub_W (n : ℕ) : SG (𝒳 := 𝒳) (ℛ := ℛ) n ⊆ W n := fun h hh j _ => hh j

lemma snoc_mem_W (n : ℕ) (h : Hist ℛ (B1Out 𝒳) n) (y : ℛ × B1Out 𝒳) :
    (Fin.snoc h y : Hist ℛ (B1Out 𝒳) (n + 1)) ∈ W (n + 1) ↔ h ∈ SG n := by
  simp only [W, SG, Set.mem_ofPred_eq]
  constructor
  · intro H j
    have := H (Fin.castSucc j) (by simp)
    simpa using this
  · intro H j hj
    have hj' : j.val < n := by omega
    have : j = Fin.castSucc ⟨j.val, hj'⟩ := by ext; simp
    rw [this, Fin.snoc_castSucc]; exact H _

lemma b1Rule_safe (n : ℕ) (h : Hist ℛ (B1Out 𝒳) n) (hh : h ∈ SG n) (r : ℛ) :
    b1Rule 𝒳 ℛ θ n (h, r) = mSafe 𝒳 θ := by
  cases n with
  | zero => rfl
  | succ k =>
    simp only [b1Rule]
    have : (h (Fin.last k)).2.e = false := hh _
    simp [this]

lemma roundKernel_safe (A : RequestStrategy ℛ (B1Out 𝒳)) (x x' : 𝒳) (n : ℕ)
    (h : Hist ℛ (B1Out 𝒳) n) (hh : h ∈ SG n) :
    roundKernel (b1Process 𝒳 ℛ θ) A x n h = roundKernel (b1Process 𝒳 ℛ θ) A x' n h := by
  have := A.isMarkov n
  ext s hs
  unfold roundKernel
  rw [Kernel.compProd_apply hs, Kernel.compProd_apply hs]
  congr 1; funext r
  show (b1Rule 𝒳 ℛ θ n (h, r)).law x _ = (b1Rule 𝒳 ℛ θ n (h, r)).law x' _
  rw [b1Rule_safe θ n h hh r]
  rfl

lemma coupling (A : RequestStrategy ℛ (B1Out 𝒳)) (x x' : 𝒳) (n : ℕ) :
    ∀ S : Set (Hist ℛ (B1Out 𝒳) n), MeasurableSet S →
      interLaw (b1Process 𝒳 ℛ θ) A x (pref n ⁻¹' (S ∩ W n)) =
        interLaw (b1Process 𝒳 ℛ θ) A x' (pref n ⁻¹' (S ∩ W n)) := by
  classical
  induction n with
  | zero =>
    intro S _
    have hp : ∀ p : Path ℛ (B1Out 𝒳), pref 0 p = isEmptyElim := fun p => funext fun t => t.elim0
    by_cases hm : (isEmptyElim : Hist ℛ (B1Out 𝒳) 0) ∈ S ∩ W 0
    · have : pref 0 ⁻¹' (S ∩ W 0) = (Set.univ : Set (Path ℛ (B1Out 𝒳))) := by
        ext p; simp only [Set.mem_preimage, hp, Set.mem_univ, iff_true]; exact hm
      rw [this, measure_univ, measure_univ]
    · have : pref 0 ⁻¹' (S ∩ W 0) = (∅ : Set (Path ℛ (B1Out 𝒳))) := by
        ext p; simp only [Set.mem_preimage, hp, Set.mem_empty_iff_false, iff_false]; exact hm
      rw [this, measure_empty, measure_empty]
  | succ n ih =>
    intro S hS
    have hSW : MeasurableSet (S ∩ W (n + 1)) := hS.inter (measurableSet_W _)
    set f : Hist ℛ (B1Out 𝒳) n × (ℛ × B1Out 𝒳) → ℝ≥0∞ :=
      fun z => (S ∩ W (n + 1)).indicator (fun _ => (1 : ℝ≥0∞)) (Fin.snoc z.1 z.2) with hfdef
    have hf : Measurable f := (measurable_const.indicator hSW).comp (measurable_snoc n)
    have key : ∀ y : 𝒳, interLaw (b1Process 𝒳 ℛ θ) A y (pref (n + 1) ⁻¹' (S ∩ W (n + 1))) =
        ∫⁻ h, (∫⁻ v, f (h, v) ∂(roundKernel (b1Process 𝒳 ℛ θ) A y n h))
          ∂((interLaw (b1Process 𝒳 ℛ θ) A y).map (pref n)) := by
      intro y
      rw [← lintegral_indicator_one (measurable_pref (n + 1) hSW)]
      have e1 : ∀ p : Path ℛ (B1Out 𝒳),
          (pref (n + 1) ⁻¹' (S ∩ W (n + 1))).indicator 1 p = f (pref n p, p n) := by
        intro p
        simp only [hfdef]
        rw [← pref_succ]
        by_cases hp : pref (n + 1) p ∈ S ∩ W (n + 1)
        · rw [Set.indicator_of_mem (show p ∈ pref (n + 1) ⁻¹' (S ∩ W (n + 1)) from hp),
            Set.indicator_of_mem hp]; rfl
        · rw [Set.indicator_of_notMem (show p ∉ pref (n + 1) ⁻¹' (S ∩ W (n + 1)) from hp),
            Set.indicator_of_notMem hp]
      simp only [e1]
      rw [lintegral_pair _ A y n f hf, lintegral_map _ (measurable_pref n)]
      exact hf.lintegral_kernel_prod_right'
    rw [key x, key x']
    set g' := fun h => ∫⁻ v, f (h, v) ∂(roundKernel (b1Process 𝒳 ℛ θ) A x' n h) with hg'def
    have hz : ∀ h, h ∉ SG n → g' h = 0 := by
      intro h hh
      have h0 : ∀ v, f (h, v) = 0 := by
        intro v
        simp only [hfdef, Set.indicator, Set.mem_inter_iff, snoc_mem_W, hh, and_false,
          ↓reduceIte]
      simp only [hg'def, h0, lintegral_zero]
    have hg : ∀ h, (∫⁻ v, f (h, v) ∂(roundKernel (b1Process 𝒳 ℛ θ) A x n h)) =
        (W n).indicator g' h := by
      intro h
      by_cases hh : h ∈ SG n
      · rw [Set.indicator_of_mem (SG_sub_W n hh), roundKernel_safe θ A x x' n h hh]
      · have h0 : ∀ v, f (h, v) = 0 := by
          intro v
          simp only [hfdef, Set.indicator, Set.mem_inter_iff, snoc_mem_W, hh, and_false,
            ↓reduceIte]
        simp only [h0, lintegral_zero]
        rw [Set.indicator_apply]; split_ifs
        · exact (hz h hh).symm
        · rfl
    have hg' : ∀ h, g' h = (W n).indicator g' h := by
      intro h
      by_cases hh : h ∈ SG n
      · rw [Set.indicator_of_mem (SG_sub_W n hh)]
      · rw [Set.indicator_apply]; split_ifs
        · rfl
        · exact hz h hh
    have hres : ((interLaw (b1Process 𝒳 ℛ θ) A x).map (pref n)).restrict (W n) =
        ((interLaw (b1Process 𝒳 ℛ θ) A x').map (pref n)).restrict (W n) := by
      ext s hs
      rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
        Measure.map_apply (measurable_pref n) (hs.inter (measurableSet_W n)),
        Measure.map_apply (measurable_pref n) (hs.inter (measurableSet_W n))]
      exact ih s hs
    calc _ = ∫⁻ h, (W n).indicator g' h ∂((interLaw (b1Process 𝒳 ℛ θ) A x).map (pref n)) :=
          lintegral_congr hg
      _ = ∫⁻ h in W n, g' h ∂((interLaw (b1Process 𝒳 ℛ θ) A x).map (pref n)) :=
          lintegral_indicator (measurableSet_W n) _
      _ = ∫⁻ h in W n, g' h ∂((interLaw (b1Process 𝒳 ℛ θ) A x').map (pref n)) := by rw [hres]
      _ = ∫⁻ h, (W n).indicator g' h ∂((interLaw (b1Process 𝒳 ℛ θ) A x').map (pref n)) :=
          (lintegral_indicator (measurableSet_W n) _).symm
      _ = _ := lintegral_congr (fun h => (hg' h).symm)

end DP


section DPT

variable {𝒳 ℛ : Type} [MeasurableSpace ℛ] (θ : Set.Ioo (0 : ℝ) 1)

lemma rule_law_db (n : ℕ) (hr : Hist ℛ (B1Out 𝒳) n × ℛ) (x x' : 𝒳) (hx : x ≠ x') :
    (b1Rule 𝒳 ℛ θ n hr).law x' {c | c.db = some x} = 0 := by
  have h1 : (mSafe 𝒳 θ).law x' {c | c.db = some x} = 0 := by
    simp only [mSafe]
    rw [Measure.map_apply measurable_from_top (MeasurableSpace.measurableSet_top)]
    have : (fun e : Bool => (⟨none, e⟩ : B1Out 𝒳)) ⁻¹' {c | c.db = some x} = ∅ := by ext; simp
    rw [this, measure_empty]
  have h2 : (mUnsafe 𝒳 θ).law x' {c | c.db = some x} = 0 := by
    simp only [mUnsafe]
    rw [Measure.map_apply measurable_from_top (MeasurableSpace.measurableSet_top)]
    have : (fun e : Bool => (⟨some x', e⟩ : B1Out 𝒳)) ⁻¹' {c | c.db = some x} = ∅ := by
      ext; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Option.some.injEq, Set.mem_empty_iff_false,
        iff_false]; exact fun h => hx h.symm
    rw [this, measure_empty]
  cases n with
  | zero => exact h1
  | succ k =>
    simp only [b1Rule]
    split_ifs
    · exact h2
    · exact h1

lemma null_db (A : RequestStrategy ℛ (B1Out 𝒳)) (x x' : 𝒳) (hx : x ≠ x') (n : ℕ) :
    interLaw (b1Process 𝒳 ℛ θ) A x' {p | (p n).2.db = some x} = 0 := by
  have hB : MeasurableSet {y : ℛ × B1Out 𝒳 | y.2.db = some x} :=
    measurable_snd (MeasurableSpace.measurableSet_top (s := {c : B1Out 𝒳 | c.db = some x}))
  have := measure_pref_inter (b1Process 𝒳 ℛ θ) A x' n Set.univ MeasurableSet.univ _ hB
  have e : pref n ⁻¹' Set.univ ∩ {p : Path ℛ (B1Out 𝒳) | p n ∈ {y : ℛ × B1Out 𝒳 | y.2.db = some x}}
      = {p | (p n).2.db = some x} := by ext; simp
  rw [e] at this
  rw [this]
  have hk : ∀ h, roundKernel (b1Process 𝒳 ℛ θ) A x' n h {y | y.2.db = some x} = 0 := by
    intro h
    have := A.isMarkov n
    unfold roundKernel
    rw [Kernel.compProd_apply hB]
    have : ∀ r : ℛ, mechKernel (b1Process 𝒳 ℛ θ) x' n (h, r)
        (Prod.mk r ⁻¹' {y | y.2.db = some x}) = 0 := fun r => rule_law_db θ n (h, r) x x' hx
    simp only [this, lintegral_zero]
  simp only [hk, lintegral_zero]

lemma null_unsafe (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) (k : ℕ) :
    interLaw (b1Process 𝒳 ℛ θ) A x {p | (p k).2.e = true ∧ (p (k + 1)).2.db ≠ some x} = 0 := by
  have hB : MeasurableSet {y : ℛ × B1Out 𝒳 | y.2.db ≠ some x} :=
    measurable_snd (MeasurableSpace.measurableSet_top (s := {c : B1Out 𝒳 | c.db ≠ some x}))
  set S : Set (Hist ℛ (B1Out 𝒳) (k + 1)) := {h | (h (Fin.last k)).2.e = true} with hSdef
  have hS : MeasurableSet S :=
    (measurable_snd.comp (measurable_pi_apply (Fin.last k)))
      (MeasurableSpace.measurableSet_top (s := {c : B1Out 𝒳 | c.e = true}))
  have := measure_pref_inter (b1Process 𝒳 ℛ θ) A x (k + 1) S hS _ hB
  have e : pref (k + 1) ⁻¹' S ∩ {p : Path ℛ (B1Out 𝒳) | p (k + 1) ∈ {y : ℛ × B1Out 𝒳 | y.2.db ≠ some x}}
      = {p | (p k).2.e = true ∧ (p (k + 1)).2.db ≠ some x} := by
    ext p; simp [hSdef, pref]
  rw [e] at this
  rw [this]
  have hk : ∀ h ∈ S, roundKernel (b1Process 𝒳 ℛ θ) A x (k + 1) h {y | y.2.db ≠ some x} = 0 := by
    intro h hh
    have := A.isMarkov (k + 1)
    unfold roundKernel
    rw [Kernel.compProd_apply hB]
    have : ∀ r : ℛ, mechKernel (b1Process 𝒳 ℛ θ) x (k + 1) (h, r)
        (Prod.mk r ⁻¹' {y | y.2.db ≠ some x}) = 0 := by
      intro r
      show (b1Rule 𝒳 ℛ θ (k + 1) (h, r)).law x {c | c.db ≠ some x} = 0
      have hr : b1Rule 𝒳 ℛ θ (k + 1) (h, r) = mUnsafe 𝒳 θ := by
        simp only [b1Rule]; rw [if_pos (show (h (Fin.last k)).2.e = true from hh)]
      rw [hr]
      simp only [mUnsafe]
      rw [Measure.map_apply measurable_from_top (MeasurableSpace.measurableSet_top)]
      have : (fun e : Bool => (⟨some x, e⟩ : B1Out 𝒳)) ⁻¹' {c | c.db ≠ some x} = ∅ := by ext; simp
      rw [this, measure_empty]
    simp only [this, lintegral_zero]
  rw [setLIntegral_congr_fun (measurable_pref (k + 1) hS) (fun p hp => hk _ hp)]
  simp

lemma measure_compl_G (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) (t : ℕ) :
    interLaw (b1Process 𝒳 ℛ θ) A x (G t)ᶜ = ENNReal.ofReal (1 - (1 - θ.1) ^ t) := by
  rw [prob_compl_eq_one_sub (measurableSet_G t), measure_G,
    ENNReal.ofReal_sub _ (pow_nonneg (by linarith [θ.2.2]) _), ENNReal.ofReal_one]

lemma deltaPlus_eq (ε : ℝ) (hε : 0 < ε) (A : RequestStrategy ℛ (B1Out 𝒳)) (x x' : 𝒳)
    (hxx' : x ≠ x') (n : ℕ) :
    deltaPlus (b1Process 𝒳 ℛ θ) A x x' ε (n + 1) = ENNReal.ofReal (1 - (1 - θ.1) ^ n) := by
  have hc1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε.le)
  have hpref : (fun p : Path ℛ (B1Out 𝒳) => fun j : Fin (n + 1) => p j) = pref (n + 1) := rfl
  unfold deltaPlus
  rw [hpref]
  apply le_antisymm
  · refine iSup₂_le fun S hS => ?_
    rw [tsub_le_iff_right]
    set μ := interLaw (b1Process 𝒳 ℛ θ) A x
    set μ' := interLaw (b1Process 𝒳 ℛ θ) A x'
    have h1 : μ (pref (n + 1) ⁻¹' S) ≤ μ (pref (n + 1) ⁻¹' S ∩ G n) + μ (G n)ᶜ := by
      calc _ ≤ μ (pref (n + 1) ⁻¹' S ∩ G n) + μ (pref (n + 1) ⁻¹' S \ G n) :=
            measure_le_inter_add_sdiff _ _ _
        _ ≤ _ := by
            gcongr
            exact fun p hp => hp.2
    have h2 : μ (pref (n + 1) ⁻¹' S ∩ G n) ≤ ENNReal.ofReal (Real.exp ε) * μ' (pref (n + 1) ⁻¹' S) := by
      have e : pref (n + 1) ⁻¹' S ∩ G n = pref (n + 1) ⁻¹' (S ∩ W (n + 1)) := by
        rw [G_eq_W, Set.preimage_inter]
      rw [e, coupling θ A x x' (n + 1) S hS]
      calc _ ≤ μ' (pref (n + 1) ⁻¹' S) := measure_mono (Set.preimage_mono Set.inter_subset_left)
        _ ≤ _ := le_mul_of_one_le_left (zero_le) hc1
    rw [measure_compl_G] at h1
    calc _ ≤ _ := h1
      _ ≤ _ := by rw [add_comm]; gcongr
  · set S0 : Set (Hist ℛ (B1Out 𝒳) (n + 1)) := ⋃ j, {h | (h j).2.db = some x} with hS0
    have hmS0 : MeasurableSet S0 := MeasurableSet.iUnion fun j =>
      (measurable_snd.comp (measurable_pi_apply j))
        (MeasurableSpace.measurableSet_top (s := {c : B1Out 𝒳 | c.db = some x}))
    refine le_iSup₂_of_le S0 hmS0 ?_
    have h0 : interLaw (b1Process 𝒳 ℛ θ) A x' (pref (n + 1) ⁻¹' S0) = 0 := by
      apply measure_mono_null (t := ⋃ j : ℕ, {p | (p j).2.db = some x})
      · intro p hp
        simp only [hS0, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, pref] at hp ⊢
        obtain ⟨j, hj⟩ := hp
        exact ⟨j, hj⟩
      · exact measure_iUnion_null fun j => null_db θ A x x' hxx' j
    rw [h0, mul_zero, tsub_zero, ← measure_compl_G θ A x n]
    calc _ ≤ interLaw (b1Process 𝒳 ℛ θ) A x (pref (n + 1) ⁻¹' S0 ∪
          ⋃ k : ℕ, {p | (p k).2.e = true ∧ (p (k + 1)).2.db ≠ some x}) := by
          apply measure_mono
          intro p hp
          simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Bool.not_eq_false] at hp
          obtain ⟨k, hk, he⟩ := hp
          by_cases hdb : (p (k + 1)).2.db = some x
          · left
            simp only [hS0, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, pref]
            exact ⟨⟨k + 1, by omega⟩, hdb⟩
          · right
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
            exact ⟨k, he, hdb⟩
      _ ≤ _ + _ := measure_union_le _ _
      _ = _ := by rw [measure_iUnion_null fun k => null_unsafe θ A x k, add_zero]

end DPT


section B8

variable {𝒳 ℛ : Type} [MeasurableSpace ℛ] (θ : Set.Ioo (0 : ℝ) 1)
variable {𝒵 : Type} [MeasurableSpace 𝒵]

lemma spec_set {T : 𝒵 × Path ℛ (B1Out 𝒳) → ℕ} (hspec : IsSpecLevel T) (t : ℕ) :
    ∃ Z : Set 𝒵, MeasurableSet Z ∧ Prod.fst ⁻¹' Z = {ω | t ≤ T ω} := hspec t

lemma filterLaw_fst (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) (μZ : Measure 𝒵)
    [IsProbabilityMeasure μZ] (Z : Set 𝒵) :
    filterLaw (b1Process 𝒳 ℛ θ) A x μZ (Prod.fst ⁻¹' Z) = μZ Z := by
  unfold filterLaw
  rw [← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]

lemma measurableSet_S0 (x0 : 𝒳) (t : ℕ) :
    MeasurableSet {s : Σ n, Hist ℛ (B1Out 𝒳) n | t + 1 ≤ s.1 ∧ ∃ j : Fin s.1, (s.2 j).2.db = some x0} := by
  refine MeasurableSpace.measurableSet_iInf.2 fun n => ?_
  show MeasurableSet ((Sigma.mk (β := fun n => Hist ℛ (B1Out 𝒳) n) n) ⁻¹' _)
  by_cases hn : t + 1 ≤ n
  · have : Sigma.mk n ⁻¹' {s : Σ n, Hist ℛ (B1Out 𝒳) n | t + 1 ≤ s.1 ∧ ∃ j : Fin s.1, (s.2 j).2.db = some x0}
        = ⋃ j : Fin n, {h : Hist ℛ (B1Out 𝒳) n | (h j).2.db = some x0} := by
      ext h; simp; intro _ _; omega
    rw [this]
    exact MeasurableSet.iUnion fun j =>
      (measurable_snd.comp (measurable_pi_apply j))
        (MeasurableSpace.measurableSet_top (s := {c : B1Out 𝒳 | c.db = some x0}))
  · have : Sigma.mk n ⁻¹' {s : Σ n, Hist ℛ (B1Out 𝒳) n | t + 1 ≤ s.1 ∧ ∃ j : Fin s.1, (s.2 j).2.db = some x0}
        = ∅ := by
      ext h; simp; intro h1; omega
    rw [this]; exact MeasurableSet.empty

/-- the key consequence of validity for spec-level filters -/
lemma valid_tail_bound (nb : 𝒳 → 𝒳 → Prop) (ε δ : ℝ) (μZ : Measure 𝒵) [IsProbabilityMeasure μZ]
    (T : 𝒵 × Path ℛ (B1Out 𝒳) → ℕ)
    (hvalid : IsValid (b1Process 𝒳 ℛ θ) nb ε δ μZ T)
    (A : RequestStrategy ℛ (B1Out 𝒳)) (x0 x0' : 𝒳) (hnb : nb x0 x0') (hne : x0 ≠ x0')
    (t : ℕ) (Z : Set 𝒵) (hZ : Prod.fst ⁻¹' Z = {ω | t + 1 ≤ T ω}) :
    μZ Z * ENNReal.ofReal (1 - (1 - θ.1) ^ t) ≤ ENNReal.ofReal δ := by
  set S := {s : Σ n, Hist ℛ (B1Out 𝒳) n | t + 1 ≤ s.1 ∧ ∃ j : Fin s.1, (s.2 j).2.db = some x0}
    with hSdef
  have hv := hvalid A x0 x0' hnb S (measurableSet_S0 x0 t)
  set N := ⋃ k : ℕ, {p : Path ℛ (B1Out 𝒳) | (p k).2.e = true ∧ (p (k + 1)).2.db ≠ some x0}
  have hN : interLaw (b1Process 𝒳 ℛ θ) A x0 N = 0 :=
    measure_iUnion_null fun k => null_unsafe θ A x0 k
  have h0 : filterLaw (b1Process 𝒳 ℛ θ) A x0' μZ (stoppedTranscript T ⁻¹' S) = 0 := by
    apply measure_mono_null (t := Set.univ ×ˢ ⋃ j : ℕ, {p : Path ℛ (B1Out 𝒳) | (p j).2.db = some x0})
    · rintro ⟨z, p⟩ hω
      simp only [Set.mem_preimage, stoppedTranscript, hSdef, Set.mem_ofPred_eq] at hω
      obtain ⟨_, j, hj⟩ := hω
      simp only [Set.mem_prod, Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_and]
      exact ⟨j, hj⟩
    · unfold filterLaw
      rw [Measure.prod_prod, measure_iUnion_null fun j => null_db θ A x0 x0' hne j, mul_zero]
  rw [h0, mul_zero, zero_add] at hv
  refine le_trans ?_ hv
  have hsub : Z ×ˢ ((G t)ᶜ \ N) ⊆ stoppedTranscript T ⁻¹' S := by
    rintro ⟨z, p⟩ ⟨hz, hp⟩
    have hT : t + 1 ≤ T (z, p) := by
      have : (z, p) ∈ Prod.fst ⁻¹' Z := hz
      rw [hZ] at this; exact this
    obtain ⟨hG, hNp⟩ := hp
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Bool.not_eq_false] at hG
    obtain ⟨k, hk, he⟩ := hG
    have hdb : (p (k + 1)).2.db = some x0 := by
      by_contra hc
      exact hNp (Set.mem_iUnion.2 ⟨k, he, hc⟩)
    simp only [Set.mem_preimage, stoppedTranscript, hSdef, Set.mem_ofPred_eq]
    exact ⟨hT, ⟨k + 1, by omega⟩, hdb⟩
  calc μZ Z * ENNReal.ofReal (1 - (1 - θ.1) ^ t)
      = filterLaw (b1Process 𝒳 ℛ θ) A x0 μZ (Z ×ˢ ((G t)ᶜ \ N)) := by
        unfold filterLaw
        rw [Measure.prod_prod, measure_sdiff_null hN, measure_compl_G]
    _ ≤ _ := measure_mono hsub

end B8

end P2MAux

open P2MAux in
theorem solution (𝒳 ℛ : Type) [MeasurableSpace ℛ] (nb : 𝒳 → 𝒳 → Prop)
    (hnd : ∃ x₀ x₀' : 𝒳, nb x₀ x₀' ∧ x₀ ≠ x₀')
    (θ : Set.Ioo (0 : ℝ) 1) (ε δ : ℝ) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (𝒵 : Type) [MeasurableSpace 𝒵] (μZ : Measure 𝒵) [IsProbabilityMeasure μZ]
    (T : 𝒵 × Path ℛ (B1Out 𝒳) → ℕ) (hspec : IsSpecLevel T)
    (hvalid : IsValid (b1Process 𝒳 ℛ θ) nb ε δ μZ T)
    (A : RequestStrategy ℛ (B1Out 𝒳)) (x : 𝒳) (u : ℝ) (hu0 : 0 ≤ u) (hu : u < 1 - δ) :
    quantile (filterLaw (b1Process 𝒳 ℛ θ) A x μZ) T u
      ≤ ENNReal.ofReal (1 + Real.log (1 - δ / (1 - u)) / Real.log (1 - θ.1)) := by
  obtain ⟨x0, x0', hnb, hne⟩ := hnd
  have hu1 : 0 < 1 - u := by linarith
  have hd : 0 < δ / (1 - u) := div_pos hδ0 hu1
  have hd1 : δ / (1 - u) < 1 := by rw [div_lt_one hu1]; linarith
  have hθ1 : 0 < 1 - θ.1 := by linarith [θ.2.2]
  have hlθ : Real.log (1 - θ.1) < 0 := Real.log_neg hθ1 (by linarith [θ.2.1])
  set a := Real.log (1 - δ / (1 - u)) / Real.log (1 - θ.1) with ha
  have ha0 : 0 ≤ a := div_nonneg_of_nonpos (Real.log_nonpos (by linarith) (by linarith)) hlθ.le
  set t := ⌈a⌉₊ with ht
  have hpow : (1 - θ.1) ^ t ≤ 1 - δ / (1 - u) := by
    have hat : a ≤ t := Nat.le_ceil a
    rw [ha, div_le_iff_of_neg hlθ] at hat
    have hp : 0 < (1 - θ.1) ^ t := pow_pos hθ1 t
    rw [← Real.log_le_log_iff hp (by linarith), Real.log_pow]
    linarith
  obtain ⟨Z, hZm, hZ⟩ := spec_set hspec (t + 1)
  have hb := valid_tail_bound θ nb ε δ μZ T hvalid A x0 x0' hnb hne t Z hZ
  -- P(T ≤ t) = 1 - μZ Z
  have hle : {ω : 𝒵 × Path ℛ (B1Out 𝒳) | T ω ≤ t} = Prod.fst ⁻¹' Zᶜ := by
    rw [Set.preimage_compl, hZ]; ext ω; simp
  have hPt : filterLaw (b1Process 𝒳 ℛ θ) A x μZ {ω | T ω ≤ t} = 1 - μZ Z := by
    rw [hle, filterLaw_fst, prob_compl_eq_one_sub hZm]
  have hq : 0 < 1 - (1 - θ.1) ^ t := by linarith
  have hcond : ENNReal.ofReal u ≤ filterLaw (b1Process 𝒳 ℛ θ) A x μZ {ω | T ω ≤ t} := by
    rw [hPt]
    have hm1 : μZ Z ≤ 1 := prob_le_one
    have hmfin : μZ Z ≠ ⊤ := measure_ne_top _ _
    set r := (μZ Z).toReal with hr
    have hmr : μZ Z = ENNReal.ofReal r := (ENNReal.ofReal_toReal hmfin).symm
    rw [hmr, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff hδ0.le] at hb
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    have hrq : r ≤ 1 - u := by
      have h1 : δ ≤ (1 - (1 - θ.1) ^ t) * (1 - u) := by
        have : δ / (1 - u) ≤ 1 - (1 - θ.1) ^ t := by linarith
        rwa [div_le_iff₀ hu1] at this
      by_contra hc
      push_neg at hc
      have : (1 - u) * (1 - (1 - θ.1) ^ t) < r * (1 - (1 - θ.1) ^ t) :=
        mul_lt_mul_of_pos_right hc hq
      nlinarith
    rw [hmr, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc quantile (filterLaw (b1Process 𝒳 ℛ θ) A x μZ) T u ≤ (t : ℝ≥0∞) := iInf₂_le t hcond
    _ = ENNReal.ofReal (t : ℝ) := (ENNReal.ofReal_natCast t).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have := Nat.ceil_lt_add_one ha0
        rw [← ht] at this; linarith)
