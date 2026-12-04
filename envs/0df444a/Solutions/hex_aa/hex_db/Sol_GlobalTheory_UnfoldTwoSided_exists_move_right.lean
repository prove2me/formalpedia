-- Prove2me | solution 1 for GlobalTheory.UnfoldTwoSided.exists_move_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:21:12.630662+00:00
-- url     : https://prove2.me/submissions/37c656c8-486d-44c8-bb8f-6471b0d36e37

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_c6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterArgumentFirstParabolicShift
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Theorems.hex_22.hex_db.Thm_GlobalTheory_Proof_exists_xx1_eq_iff_inX_eN_Ufl_conditions_unfoldingAffineSpace_mem_iff_intrinsic
import Theorems.hex_65.hex_51.Thm_GlobalTheory_Proof_unipotentRadicals_act_affine_unfoldingSpaces_affine_action
import Theorems.hex_33.hex_08.Thm_GlobalTheory_QNormal_inX_injective
import Theorems.hex_f2.hex_2c.Thm_GlobalTheory_QNormal_unfoldingAffinePointMap_apply_inclusion
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU Classical GlobalTheory.QNormal GlobalTheory.UnfoldLaw
noncomputable section
open GlobalTheory GlobalTheory.UnfoldTwoSided
variable {F : Type} [Field F] {n' c' n c : ℕ} {r : (Fin (n' + c') → F) ≃ₗ[F] (Fin (n' + c') → F)} {g : (Fin n' → F) ≃ₗ[F] (Fin n' → F)}
namespace GlobalTheory.UnfoldTwoSided
theorem _root_.solution (hc : 1 ≤ c) (hc' : c' = c + 1) (hr : r ∈ Loc.R1 F n' c')
    (hg : ∀ x, r (Loc.inX F n' c' x) = Loc.inX F n' c' (g x)) (xj : (Fin n' → F) →ₗ[F] (Fin n → F)) :
    ∃ T : (Loc.FC n' c' n c → F) ≃ (Loc.FC n' c' n c → F),
      ∀ t, Loc.xx1 xj t ∘ₗ r.toLinearMap = Loc.xx1 (xj ∘ₗ g.toLinearMap) (T t) := by
  obtain ⟨y, T, b, h⟩ := Proof.unipotentRadicals_act_affine_unfoldingSpaces.affine_action Proof.exists_xx1_eq_iff_inX_eN_Ufl_conditions.unfoldingAffineSpace_mem_iff_intrinsic F n' c' n c hc hc' 1 (one_mem _) r hr
    (xj ∘ₗ g.toLinearMap)
  obtain rfl : y = xj := LinearMap.ext fun v => by
    obtain ⟨v, rfl⟩ := g.surjective v
    have := LinearMap.congr_fun (h 0) (Loc.inX F n' c' v)
    change Loc.xx1 y 0 (r (Loc.inX F n' c' v)) = _ at this
    rw [hg, unfoldingAffinePointMap_apply_inclusion, unfoldingAffinePointMap_apply_inclusion] at this
    exact inX_injective this
  exact ⟨T.toEquiv.trans (Equiv.addRight b), h⟩
end GlobalTheory.UnfoldTwoSided
