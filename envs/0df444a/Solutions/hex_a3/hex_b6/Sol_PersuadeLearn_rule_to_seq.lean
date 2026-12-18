-- Prove2me | solution 1 for PersuadeLearn.rule_to_seq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:28:05.403358+00:00
-- url     : https://prove2.me/submissions/95e3151d-93b1-4d3d-8c26-8e43bb93fc29

import Mathlib
import Definitions.hex_f5.hex_c2.Def_PersuadeLearn_Stopping

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

instance pathLaw.isProbabilityMeasure (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] :
    IsProbabilityMeasure (pathLaw μ₁ σ) := by
  unfold pathLaw; infer_instance

/-- The path law starts at `μ₁`: the first coordinate of a path is distributed as `μ₁`. -/
lemma pathLaw_map_zero (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] :
    (pathLaw μ₁ σ).map (fun ω => ω 0) = μ₁ := by
  have h1 : (fun ω : ℕ → Belief => ω 0) =
      (fun h : (i : Finset.Iic 0) → Belief => h ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
        Preorder.frestrictLe 0 := rfl
  unfold pathLaw Kernel.trajMeasure
  rw [Measure.map_comp _ _ (by fun_prop), h1, Kernel.map_comp_right _ (by fun_prop)
    (by fun_prop), Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
    Kernel.id_map (by fun_prop),
    Measure.deterministic_comp_eq_map, Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id
  ext x
  rfl


lemma inHorizon_of_le {T : ℕ∞} {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (ht : (t : ℕ∞) ≤ T) :
    InHorizon T s := ⟨hs, le_trans (by exact_mod_cast hst) ht⟩

/-- Survival factors lie in `[0, 1]`. -/
lemma survival_mem {T : ℕ∞} {τ : ℕ → (ℕ → Belief) → ℝ} (hτ : IsStoppingRule T τ) {t : ℕ}
    (ht : ((t - 1 : ℕ) : ℕ∞) ≤ T) (ω : ℕ → Belief) :
    0 ≤ survival τ t ω ∧ survival τ t ω ≤ 1 := by
  unfold survival
  constructor
  · apply Finset.prod_nonneg
    intro s hs
    rw [Finset.mem_Ico] at hs
    have := ((hτ s (inHorizon_of_le hs.1 (by omega) ht)).2.1 ω).2
    linarith
  · apply Finset.prod_le_one
    · intro s hs
      rw [Finset.mem_Ico] at hs
      have := ((hτ s (inHorizon_of_le hs.1 (by omega) ht)).2.1 ω).2
      linarith
    · intro s hs
      rw [Finset.mem_Ico] at hs
      have := ((hτ s (inHorizon_of_le hs.1 (by omega) ht)).2.1 ω).1
      linarith

lemma measurable_survival {T : ℕ∞} {τ : ℕ → (ℕ → Belief) → ℝ} (hτ : IsStoppingRule T τ) {t : ℕ}
    (ht : ((t - 1 : ℕ) : ℕ∞) ≤ T) : Measurable (survival τ t) := by
  unfold survival
  apply Finset.measurable_prod
  intro s hs
  rw [Finset.mem_Ico] at hs
  exact measurable_const.sub (hτ s (inHorizon_of_le hs.1 (by omega) ht)).1

/-- The extension of a finite history `(x_0, …, x_a)` to a path (padded with `0`). -/
def extendHist (a : ℕ) (h : (i : Finset.Iic a) → Belief) : ℕ → Belief :=
  fun i => if hi : i ≤ a then h ⟨i, Finset.mem_Iic.2 hi⟩ else 0

lemma measurable_extendHist (a : ℕ) : Measurable (extendHist a) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i ≤ a
  · simp only [extendHist, hi, dite_true]
    exact measurable_pi_apply _
  · simp only [extendHist, hi, dite_false]
    exact measurable_const

lemma survival_extendHist {T : ℕ∞} {τ : ℕ → (ℕ → Belief) → ℝ} (hτ : IsStoppingRule T τ) (a : ℕ)
    (ht : ((a + 1 : ℕ) : ℕ∞) ≤ T) (ω : ℕ → Belief) :
    survival τ (a + 2) (extendHist a (Preorder.frestrictLe a ω)) = survival τ (a + 2) ω := by
  unfold survival
  apply Finset.prod_congr rfl
  intro s hs
  rw [Finset.mem_Ico] at hs
  congr 1
  apply (hτ s (inHorizon_of_le hs.1 (by omega) ht)).2.2
  intro i hi
  have : i ≤ a := by omega
  simp [extendHist, this, Preorder.frestrictLe]


lemma isFiniteMeasure_withDensity_le_one
    (P : Measure (ℕ → Belief)) [IsFiniteMeasure P] (f : (ℕ → Belief) → ℝ)
    (hf : ∀ ω, f ω ≤ 1) : IsFiniteMeasure (P.withDensity (fun ω => ENNReal.ofReal (f ω))) := by
  refine isFiniteMeasure_withDensity ?_
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => 1) ?_) ?_)
  · intro ω; simpa using hf ω
  · simp [measure_lt_top]

lemma pathLaw_lintegral_step (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] (a : ℕ)
    (F : ((i : Finset.Iic a) → Belief) × Belief → ENNReal) (hF : Measurable F) :
    ∫⁻ ω, F (Preorder.frestrictLe a ω, ω (a + 1)) ∂(pathLaw μ₁ σ) =
      ∫⁻ ω, ∫⁻ y, F (Preorder.frestrictLe a ω, y) ∂(σ (a + 1) (ω a)) ∂(pathLaw μ₁ σ) := by
  have hφ : Measurable (fun ω : ℕ → Belief => (Preorder.frestrictLe a ω, ω (a + 1))) := by
    fun_prop
  rw [← lintegral_map hF hφ]
  unfold pathLaw
  rw [← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.lintegral_compProd hF]
  rw [lintegral_map (f := fun h => ∫⁻ y, F (h, y) ∂(pathKernel σ a h)) _ (by fun_prop)]
  · rfl
  · exact hF.lintegral_kernel_prod_right' (κ := pathKernel σ a)


lemma X_succ (a : ℕ) : X (a + 1) = fun ω : ℕ → Belief => ω a := by
  funext ω; simp [X]

lemma survival_succ (τ : ℕ → (ℕ → Belief) → ℝ) (a : ℕ) (ω : ℕ → Belief) :
    survival τ (a + 2) ω = survival τ (a + 1) ω * (1 - τ (a + 1) ω) := by
  unfold survival
  rw [Finset.prod_Ico_succ_top (by omega)]

/-- The remaining mass after period `a + 1`: the law of `X_{a+1}` on `{τ > a + 1}`. -/
lemma contLaw_sub_stopLaw (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] {T : ℕ∞}
    {τ : ℕ → (ℕ → Belief) → ℝ} (hτ : IsStoppingRule T τ) (a : ℕ)
    (ht : ((a + 1 : ℕ) : ℕ∞) ≤ T) :
    contLaw μ₁ σ τ (a + 1) - stopLaw μ₁ σ τ (a + 1) =
      ((pathLaw μ₁ σ).withDensity
        (fun ω => ENNReal.ofReal (survival τ (a + 2) ω))).map (fun ω => ω a) := by
  have ha : (((a + 1) - 1 : ℕ) : ℕ∞) ≤ T :=
    le_trans (by exact_mod_cast (by omega : (a + 1) - 1 ≤ a + 1)) ht
  have hS := survival_mem hτ ha
  have hτ1 := hτ (a + 1) ⟨by omega, ht⟩
  have hSm := measurable_survival hτ ha
  have hsplit : (fun ω => ENNReal.ofReal (survival τ (a + 1) ω)) =
      (fun ω => ENNReal.ofReal (survival τ (a + 2) ω)) +
        (fun ω => ENNReal.ofReal (survival τ (a + 1) ω * τ (a + 1) ω)) := by
    funext ω
    simp only [Pi.add_apply]
    rw [survival_succ, ← ENNReal.ofReal_add]
    · ring_nf
    · exact mul_nonneg (hS ω).1 (by linarith [(hτ1.2.1 ω).2])
    · exact mul_nonneg (hS ω).1 (hτ1.2.1 ω).1
  have hm1 : Measurable (fun ω => ENNReal.ofReal (survival τ (a + 2) ω)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    rw [show survival τ (a + 2) = fun ω => survival τ (a + 1) ω * (1 - τ (a + 1) ω) from
      funext (survival_succ τ a)]
    exact hSm.mul (measurable_const.sub hτ1.1)
  have hfin : IsFiniteMeasure ((pathLaw μ₁ σ).withDensity
      (fun ω => ENNReal.ofReal (survival τ (a + 1) ω * τ (a + 1) ω))) :=
    isFiniteMeasure_withDensity_le_one _ _ (fun ω => by
      have := (hS ω).2; have := (hS ω).1; have := (hτ1.2.1 ω).2; have := (hτ1.2.1 ω).1
      nlinarith)
  unfold contLaw stopLaw
  rw [X_succ, hsplit, withDensity_add_left hm1, Measure.map_add _ _ (by fun_prop)]
  exact Measure.add_sub_cancel

/-- The mass-elimination recursion along a stopping rule (proof of Lemma 1, p. 31). -/
lemma contLaw_succ_eq (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] {T : ℕ∞}
    {τ : ℕ → (ℕ → Belief) → ℝ} (hτ : IsStoppingRule T τ) (a : ℕ)
    (ht : ((a + 2 : ℕ) : ℕ∞) ≤ T) :
    contLaw μ₁ σ τ (a + 2) =
      (contLaw μ₁ σ τ (a + 1) - stopLaw μ₁ σ τ (a + 1)).bind (σ (a + 1)) := by
  have ht1 : ((a + 1 : ℕ) : ℕ∞) ≤ T := le_trans (by exact_mod_cast Nat.le_succ _) ht
  rw [contLaw_sub_stopLaw μ₁ σ hτ a ht1]
  have hS2m : Measurable (fun ω => ENNReal.ofReal (survival τ (a + 2) ω)) :=
    ENNReal.measurable_ofReal.comp (measurable_survival hτ (by simpa using ht1))
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hB) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ hS2m (by
      exact (Kernel.measurable_coe _ hB).comp (measurable_pi_apply a))]
  unfold contLaw
  have hX : X (a + 2) = fun ω : ℕ → Belief => ω (a + 1) := by funext ω; simp [X]
  rw [hX, Measure.map_apply (measurable_pi_apply (a + 1)) hB, withDensity_apply _
    (measurable_pi_apply (a + 1) hB), ← lintegral_indicator (measurable_pi_apply (a + 1) hB)]
  set F : ((i : Finset.Iic a) → Belief) × Belief → ENNReal := fun p =>
    ENNReal.ofReal (survival τ (a + 2) (extendHist a p.1)) * B.indicator 1 p.2 with hFdef
  have hFm : Measurable F := by
    refine Measurable.mul ?_ ?_
    · exact hS2m.comp ((measurable_extendHist a).comp measurable_fst)
    · exact (measurable_one.indicator hB).comp measurable_snd
  have h1 : ∀ ω : ℕ → Belief, ((fun ω : ℕ → Belief => ω (a + 1)) ⁻¹' B).indicator
      (fun ω => ENNReal.ofReal (survival τ (a + 2) ω)) ω =
        F (Preorder.frestrictLe a ω, ω (a + 1)) := by
    intro ω
    simp only [hFdef, survival_extendHist hτ a ht1]
    by_cases hω : ω (a + 1) ∈ B <;> simp [hω, Set.indicator]
  simp_rw [h1]
  rw [pathLaw_lintegral_step μ₁ σ a F hFm]
  congr 1
  funext ω
  simp only [hFdef]
  rw [lintegral_const_mul _ ((measurable_one.indicator hB)), lintegral_indicator hB]
  simp [survival_extendHist hτ a ht1, Pi.mul_apply]


theorem rule_to_seq_aux (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞)
    (τ : ℕ → (ℕ → Belief) → ℝ) (hτ : IsStoppingRule T τ) :
    contLaw μ₁ σ τ 1 = μ₁ ∧
      (∀ t, InHorizon T t → stopLaw μ₁ σ τ t ≤ contLaw μ₁ σ τ t) ∧
      ∀ t, 1 ≤ t → ((t + 1 : ℕ) : ℕ∞) ≤ T →
        contLaw μ₁ σ τ (t + 1) = (contLaw μ₁ σ τ t - stopLaw μ₁ σ τ t).bind (σ t) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold contLaw
    have h1 : (fun ω => ENNReal.ofReal (survival τ 1 ω)) = fun _ => 1 := by
      funext ω; simp [survival]
    have hX : X 1 = fun ω : ℕ → Belief => ω 0 := by funext ω; simp [X]
    rw [h1, show (fun _ : ℕ → Belief => (1 : ENNReal)) = 1 from rfl, withDensity_one, hX,
      pathLaw_map_zero]
  · intro t ht
    unfold stopLaw contLaw
    refine Measure.map_mono (withDensity_mono (Filter.Eventually.of_forall fun ω => ?_))
      (measurable_pi_apply _)
    have hS := survival_mem hτ (t := t) (le_trans (by exact_mod_cast Nat.sub_le t 1) ht.2) ω
    have h1 := (hτ t ht).2.1 ω
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · intro t ht1 ht
    obtain ⟨a, rfl⟩ : ∃ a, t = a + 1 := ⟨t - 1, by omega⟩
    exact contLaw_succ_eq μ₁ σ hτ a ht

end PersuadeLearn

open PersuadeLearn in
theorem solution (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞)
    (τ : ℕ → (ℕ → Belief) → ℝ) (hτ : IsStoppingRule T τ) :
    contLaw μ₁ σ τ 1 = μ₁ ∧
      (∀ t, InHorizon T t → stopLaw μ₁ σ τ t ≤ contLaw μ₁ σ τ t) ∧
      ∀ t, 1 ≤ t → ((t + 1 : ℕ) : ℕ∞) ≤ T →
        contLaw μ₁ σ τ (t + 1) = (contLaw μ₁ σ τ t - stopLaw μ₁ σ τ t).bind (σ t) :=
  rule_to_seq_aux μ₁ σ T τ hτ
