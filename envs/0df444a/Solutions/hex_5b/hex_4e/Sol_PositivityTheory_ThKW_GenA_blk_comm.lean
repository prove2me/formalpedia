-- Prove2me | solution 1 for PositivityTheory.ThKW.GenA.blk_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:16:20.680703+00:00
-- url     : https://prove2.me/submissions/ef37f9b1-ba56-4f22-8afb-8184fd3ffa76

import Definitions.hex_bc.hex_88.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutDef
import Definitions.hex_b2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryMatrixEqProdQuasiReflections
import Definitions.hex_a4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryQuasiReflectionLaws
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_aa.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionCommQuasiReflectionStatement
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefinite
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Definitions.hex_6a.hex_04.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutGenA
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct Matrix Kronecker Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix Formalism.IndefR.DatumF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.GenA
namespace PositivityTheory.ThKW.GenA
theorem _root_.solution {O : Type} [Fintype O] [DecidableEq O] {m n : ℕ} {sT b : O → Matrix (Fin m) (Fin m) ℂ}
    {sS a : O → Matrix (Fin n) (Fin n) ℂ} (h1 : ∀ w, sT w * b w = b w * sT w) (h2 : ∀ w, a w * sS w = sS w * a w) :
    GlobalTheory.RealWeil.blk sT sS * GlobalTheory.RealWeil.blk b a = GlobalTheory.RealWeil.blk b a * GlobalTheory.RealWeil.blk sT sS := by
  rw [GlobalTheory.RealWeil.blk_mul, GlobalTheory.RealWeil.blk_mul]
  congr 1 <;> funext w
  exacts [h1 w, h2 w]
end PositivityTheory.ThKW.GenA
