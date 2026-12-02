-- Prove2me | solution 1 for UnitaryProducts.PaperProof.crossing_comparison_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:33:18.036159+00:00
-- url     : https://prove2.me/submissions/c02c97b5-a708-4727-93bf-f4052035d434

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_b2.hex_62.Def_UnitaryProducts_PaperProof_Crossings
public import Theorems.hex_71.hex_e5.Thm_UnitaryProducts_PaperProof_commuting_endpoint_transfer
public import Theorems.hex_d9.hex_5f.Thm_UnitaryProducts_PaperProof_exists_rounded_evolution
public import Theorems.hex_55.hex_e8.Thm_UnitaryProducts_PaperProof_hamiltonianEnergy_eq_of_hasDerivWithinAt
public import Theorems.hex_74.hex_c2.Thm_UnitaryProducts_PaperProof_thm_jumps
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_a5.hex_80.Thm_UnitaryProducts_Paper_evolution_eqOn
public import Theorems.hex_47.hex_25.Thm_UnitaryProducts_Paper_hasSampleWidth_iff
public import Theorems.hex_c0.hex_31.Thm_UnitaryProducts_Paper_roundedEvolution_eqOn
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology
open Set Real Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {T : ℕ} (hT : 0 < T)
    (H Hd U P : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    {L w : ℝ} (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ L * |t - s|) (hw : w < 2 * π)
    (hwidth : ∀ j : ℕ, ∀ hj : j ≤ T, ∀ p q,
      |(hH _ (walkCubic_sample hj)).eigenvalues p -
        (hH _ (walkCubic_sample hj)).eigenvalues q| ≤ w)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (hP : ∀ s ∈ Icc (0 : ℝ) 1, IsStarProjection (P s))
    (hPc : ∀ s ∈ Icc (0 : ℝ) 1, Commute (P s) (H s)) :
    let V := evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2))
    let c₀ := cellConstant w
    let c₁ := c₀ / 4 + 1 / 64
    ‖(1 - P 1) * (unitProduct H T).1 * P 0‖ ≤
      ‖(1 - P 1) * U T * P 0‖ + ‖V - U T‖ ∧
    ‖V - U T‖ ≤ (1 / T : ℝ) * (c₀ * (‖Hd 0‖ + ‖Hd 1‖) +
      (1 / 24 + frameMult w) * L + (c₁ + 2 * deriv frameMult w) * unitSupNorm Hd ^ 2) := by
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have htransfer := commuting_endpoint_transfer H T (U T) (P 0) (P 1)
    (hH 0 hzero) (hH 1 hone) (hP 0 hzero) (hP 1 hone) (hPc 0 hzero) (hPc 1 hone)
  have hdifference := (le_abs_self _).trans htransfer
  have hleak : ‖(1 - P 1) * (unitProduct H T).1 * P 0‖ ≤
      ‖(1 - P 1) * U T * P 0‖ +
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - U T‖ := by
    linarith only [hdifference]
  refine ⟨hleak, ?_⟩
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  obtain ⟨V, hV, heV⟩ := exists_rounded_evolution ht hT H hH
  have hbound := thm_jumps hT H Hd hH ⟨hd, hlip⟩ hw ((hasSampleWidth_iff hH).2 hwidth)
  have hreg := UnitaryProducts.Prose.regulated_of_continuousOn
    (HasLipschitzDerivative.continuousOn (show HasLipschitzDerivative H Hd L from ⟨hd, hlip⟩))
  rw [← roundedEvolution_eqOn hT hH hV (show (T : ℝ) ∈ Icc (0 : ℝ) T from ⟨by positivity, le_rfl⟩),
    ← evolution_eqOn ht hH hreg hU
      (show (T : ℝ) ∈ Icc (0 : ℝ) T from ⟨by positivity, le_rfl⟩)] at hbound
  rw [hamiltonianEnergy_eq_of_hasDerivWithinAt w L H Hd hd,
    div_eq_mul_one_div, mul_comm _ (1 / (T : ℝ))] at hbound
  have hhalf : (T : ℝ) / (2 * T) = 1 / 2 := by field_simp
  simpa only [heV, div_self ht.ne', one_smul, hhalf] using hbound
end UnitaryProducts.PaperProof
