-- Prove2me | solution 1 for GlobalTheory.SW.eis_automorphy_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:34:49.051461+00:00
-- url     : https://prove2.me/submissions/84625afe-9241-47ec-90b1-7dcd61794754

import Mathlib
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_4d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitaryActHalfSpace
import Definitions.hex_3e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_QuadCocycle
import Definitions.hex_6c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatInnerProductSelfNonnegBoundsStatement
import Definitions.hex_f5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianWeilActionUnitaryGroupTestFunctionsStatement
import Definitions.hex_b4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianWeilActionSiegelParabolicExplicitStatement
import Definitions.hex_53.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaEisensteinConvergeBoundedStatement
import Definitions.hex_a2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PosSemidefSubSmulOne
import Definitions.hex_2d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EisAutomorphyLinear
import Theorems.hex_d8.hex_2c.Thm_GlobalTheory_SW_EisTrans_exists_mem_HnGe
import Theorems.hex_f2.hex_e4.Thm_GlobalTheory_SW_EisTrans_hFac_zero
import Theorems.hex_35.hex_3e.Thm_GlobalTheory_SW_EisTrans_hFac_inv_bound
import Theorems.hex_03.hex_de.Thm_GlobalTheory_SW_EisBdd_botSpan_mul
import Theorems.hex_86.hex_d3.Thm_GlobalTheory_SW_HAct_mul_mem
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_SW_rowEmb_apply
import Theorems.hex_b2.hex_2a.Thm_GlobalTheory_SW_unitary_act_halfSpace
import Theorems.hex_c2.hex_07.Thm_GlobalTheory_T_hermitianTheta_eisenstein_converge_bounded
import Theorems.hex_0a.hex_90.Thm_GlobalTheory_T_hermitianWeilAction_siegelParabolic_explicit
import Theorems.hex_40.hex_a5.Thm_GlobalTheory_T_hermitianWeilAction_unitaryGroup_testFunctions
import Theorems.hex_97.hex_21.Thm_GlobalTheory_T_schwartzBruhatInnerProduct_self_nonneg_bounds
import Theorems.hex_d9.hex_0d.Thm_GlobalTheory_spanCovol_bot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SW.rowEmb_apply
attribute [local simp] GlobalTheory.spanCovol_bot



set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory.SW Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open scoped ComplexConjugate ComplexOrder Real
open GlobalTheory.SW.EisTrans
namespace GlobalTheory.SW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Finset (E →+* ℂ)), IsType Ψ → ∀ (n N : ℕ), Even n → 4 * N < n → ∀ φ : Matrix (Fin n) (Fin N) E → ℂ, IsSB φ → ∀ Z ∈ Hn Ψ N, (∀ z z', Summable fun U : Lag E N => ‖eisTerm Ψ U.2.choose φ Z z z'‖) ∧ (∀ γ ∈ UU E N, eis Ψ (weil Ψ γ φ) (hAct Ψ γ Z) 0 0 = hFac Ψ γ Z (0 : CM Ψ n N) 0 * eis Ψ φ Z 0 0) ∧ (∀ ψ, IsSB ψ → ∀ z z', eis Ψ (φ + ψ) Z z z' = eis Ψ φ Z z z' + eis Ψ ψ Z z z') ∧ ∀ (c : ℂ) z z', eis Ψ (c • φ) Z z z' = c * eis Ψ φ Z z z' := by
  intro E _ _ _ Ψ hΨ n N hn hN
  have hs : ∀ φ : Matrix (Fin n) (Fin N) E → ℂ, IsSB φ → ∀ Z ∈ Hn Ψ N, ∀ z z',
      Summable fun U : Lag E N => ‖eisTerm Ψ U.2.choose φ Z z z'‖ := by
    rintro φ ⟨R, hR, hφ⟩ Z hZ z z'
    obtain ⟨δ, hδ, hZ'⟩ := exists_mem_HnGe Ψ hZ
    obtain ⟨B, hB⟩ := (GlobalTheory.T.schwartzBruhatInnerProduct_self_nonneg_bounds E _ _ R φ hR hφ).2.2.2.2.1
    obtain ⟨C, hC⟩ := GlobalTheory.T.hermitianTheta_eisenstein_converge_bounded E Ψ hΨ n N hn hN R δ hR hδ
    obtain ⟨K, hK⟩ := hFac_inv_bound Ψ hZ z z'
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun U => ?_)
      ((hC φ hφ B hB Z hZ').1.mul_left K)
    rw [eisTerm, eisTerm, norm_mul, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hK _ U.2.choose_spec.1) (norm_nonneg _)
  intro φ hφ Z hZ
  refine ⟨hs φ hφ Z hZ, fun γ hγ => ?_, fun ψ hψ z z' => ?_, fun c z z' => ?_⟩
  · unfold eis
    rw [← (lagEquiv hγ).tsum_eq (fun U => eisTerm Ψ U.2.choose φ Z 0 0), ← tsum_mul_left]
    refine tsum_congr fun U => ?_
    have hg := U.2.choose_spec.1
    rw [(GlobalTheory.T.hermitianWeilAction_siegelParabolic_explicit E Ψ hΨ n N hn φ hφ).2 _ (lagEquiv hγ U).2.choose_spec.1 _
      (HAct.mul_mem hγ hg) (by
        rw [(lagEquiv hγ U).2.choose_spec.2, botSpan_mul, U.2.choose_spec.2]; rfl) Z hZ]
    have ha := (unitary_act_halfSpace E Ψ N γ hγ).2 Z hZ
    have h0 : hFac Ψ γ Z (0 : CM Ψ n N) 0 ≠ 0 := by
      rw [hFac_zero]
      exact Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ (ha.1 τ).1
    have h1 : hFac Ψ (U.2.choose * γ) Z (0 : CM Ψ n N) 0 =
        hFac Ψ U.2.choose (hAct Ψ γ Z) (0 : CM Ψ n N) 0 * hFac Ψ γ Z (0 : CM Ψ n N) 0 := by
      simp only [hFac_zero, (ha.2.2.2 _ hg).2.1, det_mul, mul_pow, Finset.prod_mul_distrib]
    rw [eisTerm, eisTerm, h1, (GlobalTheory.T.hermitianWeilAction_unitaryGroup_testFunctions E Ψ hΨ n N hn γ hγ φ hφ).2.2.2.2.2.1 _ hg, mul_inv]
    field_simp
  · unfold eis
    rw [← (hs φ hφ Z hZ z z').of_norm.tsum_add (hs ψ hψ Z hZ z z').of_norm]
    refine tsum_congr fun U => ?_
    rw [eisTerm, eisTerm, eisTerm,
      ((GlobalTheory.T.hermitianWeilAction_unitaryGroup_testFunctions E Ψ hΨ n N hn _ U.2.choose_spec.1 φ hφ).2.2.2.1 ψ hψ).2, Pi.add_apply, add_mul]
  · unfold eis
    rw [← tsum_mul_left]
    refine tsum_congr fun U => ?_
    rw [eisTerm, eisTerm, (GlobalTheory.T.hermitianWeilAction_unitaryGroup_testFunctions E Ψ hΨ n N hn _ U.2.choose_spec.1 φ hφ).2.2.2.2.1 c,
      Pi.smul_apply, smul_eq_mul, mul_assoc]
end GlobalTheory.SW
