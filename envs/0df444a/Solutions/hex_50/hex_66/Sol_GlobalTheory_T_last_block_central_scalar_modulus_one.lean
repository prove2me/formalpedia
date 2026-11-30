-- Prove2me | solution 1 for GlobalTheory.T.last_block_central_scalar_modulus_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:18:26.302533+00:00
-- url     : https://prove2.me/submissions/2db33e7a-9ace-486f-bd36-470f2e0d739e

import Mathlib
import Definitions.hex_97.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastBlockCentralScalarModulusOne
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_dc.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastBlockCentralScalarModulusOneStatement
import Theorems.hex_6e.hex_14.Thm_GlobalTheory_CompanionTheory_ZjScalar_zj_last_scalar_modulus
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∀ (h N : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) (t : kˣ) (j : Fin h), j.val + 1 = h → leviEmb k (stdBlocks d hd) (Zl.JC.zj d t j) = Matrix.GeneralLinearGroup.scalar (Fin N) t ∧ modulus k (fun a => Fin (d a)) (Zl.JC.zj d t j) = 1 := by
  first | exact @GlobalTheory.CompanionTheory.ZjScalar.zj_last_scalar_modulus | exact GlobalTheory.CompanionTheory.ZjScalar.zj_last_scalar_modulus | (intros; apply GlobalTheory.CompanionTheory.ZjScalar.zj_last_scalar_modulus <;> assumption)
end _root_.GlobalTheory.T
