-- Prove2me | solution 1 for GlobalTheory.Core.Rk.SW.Model.lowC_mul_nC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:34:40.805045+00:00
-- url     : https://prove2.me/submissions/01bb2153-0e54-4087-807e-f417c484bd89

import Mathlib
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
import Definitions.hex_c1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingVectorFockPairIsCompactFinite
import Definitions.hex_96.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledThetaVectorFixedUnramifiedStabilizer
import Definitions.hex_99.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingSphericalVacuaToDoubledLatticeVacuum
import Definitions.hex_a0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunctionDoublingSeesawOfStandardChar
import Definitions.hex_46.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHaarCovolumeOneSkewHermitianAdelic
import Definitions.hex_de.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsParamVecOne
import Definitions.hex_cc.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumOfSplittingCharacters
import Definitions.hex_17.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisPoleLEZeroOfLt_84748e682f59ac30
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_ea.hex_11.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DblVacAtInhabited
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_cc.hex_26.Thm_GlobalTheory_Ker_Grp_mt_mul
import Theorems.hex_ec.hex_d7.Thm_GlobalTheory_Mem_AnisoQuotient_mt_mul
import Theorems.hex_b8.hex_f1.Thm_GlobalTheory_MixModel_HypDec_nC_jX
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_d7.hex_68.Thm_GlobalTheory_RatSubst_mt_mul
import Theorems.hex_0b.hex_0d.Thm_GlobalTheory_SplitCharTrivial_mt_mul
import Theorems.hex_b9.hex_00.Thm_GlobalTheory_SplitPlace_mt_mul
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_WeilVacMove_mt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.SW GlobalTheory.Core.Rk.SW.Model
open scoped ComplexConjugate Matrix NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.SWLaw
variable {D : D7}
namespace GlobalTheory.Core.Rk.SW.Model
theorem _root_.solution (A : HSp D) (g : GA D (dblSp A)) (c : skewA D A.rank) : lowC A (g * (dblDec A).nC c) = lowC A g := by
  rw [lowC, lowC, GlobalTheory.MixModel.mt_mul, Matrix.mul_assoc, (dblDec A).nC_jX]
end GlobalTheory.Core.Rk.SW.Model
