-- Prove2me | solution 1 for GlobalTheory.T.pow_smul_heckeVOperatorExplicit_eq_slash_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:24:04.476129+00:00
-- url     : https://prove2.me/submissions/515bf5e3-88a3-48eb-8fa7-f289f64892a4

import Mathlib
import Definitions.hex_48.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowSmulHeckeVOperatorExplicitEqSlashDiag
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_aa.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowSmulHeckeVOperatorExplicitEqSlashDiagStatement
import Theorems.hex_58.hex_cf.Thm_GlobalTheory_Hk_smul_vOp_eq_slash


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) (k : ℤ) (f : ℍ → ℂ) (hq : 0 < q), (q : ℂ) ^ (k - 1) • GlobalTheory.Hk.vOp q f = f ∣[k] (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(q : ℚ), 0; 0, 1] (by simp [Matrix.det_fin_two_of]; exact_mod_cast hq.ne'))) := by
  first | exact @GlobalTheory.Hk.smul_vOp_eq_slash | exact GlobalTheory.Hk.smul_vOp_eq_slash | (intros; apply GlobalTheory.Hk.smul_vOp_eq_slash <;> assumption)
end _root_.GlobalTheory.T
