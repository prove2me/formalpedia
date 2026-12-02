-- Prove2me | solution 1 for NodeStableProj.Main.app_C_adaptive_composition
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:19:37.877165+00:00
-- url     : https://prove2.me/submissions/3bf0ca92-5026-4cc7-8e57-8c16217c1e2a

import Mathlib
import Definitions.hex_7e.hex_ee.Def_PFRelease_Indist

open MeasureTheory ProbabilityTheory Set

namespace NodeStableProj.Dev.Compose

def Half {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) (ε δ : ℝ) : Prop :=
  ∀ O : Set Ω, MeasurableSet O → P O ≤ ENNReal.ofReal (Real.exp ε) * Q O + ENNReal.ofReal δ

lemma half_lintegral {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure P]
    (ε δ : ℝ) (hδ : 0 ≤ δ) (hH : Half P Q ε δ) (h : Ω → ENNReal) (hm : Measurable h)
    (h1 : ∀ x, h x ≤ 1) :
    ∫⁻ x, h x ∂P ≤ ENNReal.ofReal (Real.exp ε) * ∫⁻ x, h x ∂Q + ENNReal.ofReal δ := by
  set hr : Ω → ℝ := fun x => (h x).toReal with hhr
  have hne : ∀ x, h x ≠ ⊤ := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (h1 x)
  have hrh : ∀ x, ENNReal.ofReal (hr x) = h x := fun x => ENNReal.ofReal_toReal (hne x)
  have hrm : Measurable hr := hm.ennreal_toReal
  have hnn : ∀ x, 0 ≤ hr x := fun x => ENNReal.toReal_nonneg
  have hle : ∀ x, hr x ≤ 1 := fun x => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (h1 x); simpa [hhr] using this
  have e1 : ∀ μ : Measure Ω, ∫⁻ x, h x ∂μ = ∫⁻ t in Ioi (0:ℝ), μ {a | t < hr a} := by
    intro μ
    rw [← lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall hnn) hrm.aemeasurable]
    exact lintegral_congr fun x => (hrh x).symm
  rw [e1 P, e1 Q, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmeasS : ∀ t : ℝ, MeasurableSet {a | t < hr a} := fun t => measurableSet_lt measurable_const hrm
  calc ∫⁻ t in Ioi (0:ℝ), P {a | t < hr a}
      ≤ ∫⁻ t in Ioi (0:ℝ), (ENNReal.ofReal (Real.exp ε) * Q {a | t < hr a} +
          (Iio (1:ℝ)).indicator (fun _ => ENNReal.ofReal δ) t) := by
        apply lintegral_mono
        intro t
        by_cases ht : t < 1
        · simp only [indicator_of_mem (show t ∈ Iio (1:ℝ) from ht)]
          exact hH _ (hmeasS t)
        · have : {a | t < hr a} = ∅ := by
            ext a; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
            exact (hle a).trans (not_lt.mp ht)
          simp [this]
    _ = _ := by
        rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Iio)]
        congr 1
        rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
        simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
        have : Iio (1:ℝ) ∩ Ioi 0 = Ioo 0 1 := by ext; simp [and_comm]
        rw [this, Real.volume_Ioo]; simp

lemma min_add_le (x d : ENNReal) : min 1 (x + d) ≤ min 1 x + d := by
  by_cases hx : 1 ≤ x
  · rw [min_eq_left hx]; exact (min_le_left _ _).trans le_self_add
  · push_neg at hx
    rw [min_eq_right hx.le]; exact min_le_right _ _

lemma half_comp {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ μ' : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (κ κ' : Kernel A B) [IsMarkovKernel κ] [IsMarkovKernel κ']
    (ε₁ δ₁ ε₂ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h₁ : Half μ μ' ε₁ δ₁) (h₂ : ∀ a, Half (κ a) (κ' a) ε₂ δ₂) :
    Half (μ ⊗ₘ κ) (μ' ⊗ₘ κ') (ε₁ + ε₂) (δ₁ + δ₂) := by
  intro O hO
  rw [Measure.compProd_apply hO, Measure.compProd_apply hO]
  set f : A → ENNReal := fun a => κ' a (Prod.mk a ⁻¹' O) with hfdef
  have hf : Measurable f := Kernel.measurable_kernel_prodMk_left hO
  set h : A → ENNReal := fun a => min 1 (ENNReal.ofReal (Real.exp ε₂) * f a) with hhdef
  have hm : Measurable h := measurable_const.min (hf.const_mul _)
  have h1 : ∀ a, h a ≤ 1 := fun a => min_le_left _ _
  have hA : ∀ a, κ a (Prod.mk a ⁻¹' O) ≤ h a + ENNReal.ofReal δ₂ := by
    intro a
    have e1 := h₂ a (Prod.mk a ⁻¹' O) (measurable_prodMk_left hO)
    have e2 : κ a (Prod.mk a ⁻¹' O) ≤ 1 := prob_le_one
    exact (le_min e2 e1).trans (min_add_le _ _)
  calc ∫⁻ a, κ a (Prod.mk a ⁻¹' O) ∂μ ≤ ∫⁻ a, (h a + ENNReal.ofReal δ₂) ∂μ := lintegral_mono hA
    _ = ∫⁻ a, h a ∂μ + ENNReal.ofReal δ₂ := by
        rw [lintegral_add_right _ measurable_const]; simp
    _ ≤ (ENNReal.ofReal (Real.exp ε₁) * ∫⁻ a, h a ∂μ' + ENNReal.ofReal δ₁) + ENNReal.ofReal δ₂ := by
        gcongr; exact half_lintegral μ μ' ε₁ δ₁ hδ₁ h₁ h hm h1
    _ ≤ (ENNReal.ofReal (Real.exp ε₁) * (ENNReal.ofReal (Real.exp ε₂) * ∫⁻ a, f a ∂μ') +
          ENNReal.ofReal δ₁) + ENNReal.ofReal δ₂ := by
        gcongr
        calc ∫⁻ a, h a ∂μ' ≤ ∫⁻ a, ENNReal.ofReal (Real.exp ε₂) * f a ∂μ' :=
              lintegral_mono fun a => min_le_right _ _
          _ = _ := lintegral_const_mul _ hf
    _ = ENNReal.ofReal (Real.exp (ε₁ + ε₂)) * ∫⁻ a, f a ∂μ' + ENNReal.ofReal (δ₁ + δ₂) := by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_add hδ₁ hδ₂, mul_assoc,
          add_assoc]

theorem chk_app_C_adaptive_composition {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ μ' : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (κ κ' : Kernel A B) [IsMarkovKernel κ] [IsMarkovKernel κ']
    (ε₁ δ₁ ε₂ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h₁ : PFRelease.Indist μ μ' ε₁ δ₁) (h₂ : ∀ a, PFRelease.Indist (κ a) (κ' a) ε₂ δ₂) :
    PFRelease.Indist (μ ⊗ₘ κ) (μ' ⊗ₘ κ') (ε₁ + ε₂) (δ₁ + δ₂) := by
  intro O hO
  constructor
  · exact half_comp μ μ' κ κ' ε₁ δ₁ ε₂ δ₂ hδ₁ hδ₂ (fun O hO => (h₁ O hO).1) (fun a O hO => (h₂ a O hO).1) O hO
  · exact half_comp μ' μ κ' κ ε₁ δ₁ ε₂ δ₂ hδ₁ hδ₂ (fun O hO => (h₁ O hO).2) (fun a O hO => (h₂ a O hO).2) O hO

end NodeStableProj.Dev.Compose

theorem solution : type_of% @NodeStableProj.Dev.Compose.chk_app_C_adaptive_composition := @NodeStableProj.Dev.Compose.chk_app_C_adaptive_composition
