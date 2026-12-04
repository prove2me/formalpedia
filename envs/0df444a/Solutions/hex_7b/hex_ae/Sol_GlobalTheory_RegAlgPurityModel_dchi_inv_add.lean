-- Prove2me | solution 1 for GlobalTheory.RegAlgPurityModel.dchi_inv_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:29:59.154381+00:00
-- url     : https://prove2.me/submissions/d2fefab8-2ca5-4ce5-b47e-037fc5831eb3

import Mathlib
import Definitions.hex_af.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__RegularAlgebraicPurity_b7c1bd28837ca047
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_93.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsCohomologicalRankOne_85e334ea0c655683
import Theorems.hex_e0.hex_9c.Thm_GlobalTheory_CuspRep_lie_mulChi
import Theorems.hex_3e.hex_22.Thm_GlobalTheory_CuspRep_mulChi_mul
import Theorems.hex_84.hex_f1.Thm_GlobalTheory_CuspRep_mulChi_one
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegAlgPurityModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.RegAlgPurityModel
theorem _root_.solution (χ : HChar E) (X : Lie E 1) :
    dchi χ⁻¹ (Matrix.of X).trace + dchi χ (Matrix.of X).trace = 0 := by
  have h := lie_mulChi χ X (mulChi 1 χ⁻¹ (oneFn E 1))
  rw [← mulChi_mul, inv_mul_cancel, mulChi_one, lie_oneFn, lie_mulChi, lie_oneFn, zero_add, map_smul, ← add_smul, map_smul,
    ← mulChi_mul, inv_mul_cancel, mulChi_one] at h
  exact (smul_eq_zero.1 h.symm).resolve_right oneFn_ne_zero
end GlobalTheory.RegAlgPurityModel
