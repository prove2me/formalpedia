-- Prove2me | solution 1 for PositivityTheory.ThKW.LagrangianIntegralFactorisation.mtF_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:06:12.341669+00:00
-- url     : https://prove2.me/submissions/bbf93a04-7c74-4b78-a202-4d3d01dfa988

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_73.hex_ff.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Periodic
import Definitions.hex_b8.hex_d4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_InvHerm
import Definitions.hex_94.hex_52.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LeviGLInvVal
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_OneAddPow
import Definitions.hex_24.hex_ee.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_MfacInvMul
import Definitions.hex_c5.hex_74.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_DiagonalLagrangianIntegralSiegelParabolicTransfo
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.LagrangianIntegralFactorisation
open PositivityTheory.ThKW.ModulusFactorDefinition
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.ThKW.LagrangianIntegralFactorisation
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (a b : GAF σ J) :
    mtF σ J (a * b) = mtF σ J a * mtF σ J b := by
  unfold mtF
  rw [map_mul, Units.val_mul]
end PositivityTheory.ThKW.LagrangianIntegralFactorisation
