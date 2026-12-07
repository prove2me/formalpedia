-- Prove2me | solution 1 for GlobalTheory.Core.Rk.SW.Model.lowC_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:33:45.892846+00:00
-- url     : https://prove2.me/submissions/d25f0ee6-6103-4b44-8440-720ab7cf587e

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
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_98.hex_5f.Thm_GlobalTheory_RatSubst_mt_one
import Theorems.hex_d5.hex_7e.Thm_GlobalTheory_SplitPlace_mt_one
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.mt_one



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
theorem _root_.solution (A : HSp D) : lowC A 1 = 0 := by rw [lowC, mt_one, Matrix.one_mul, HypDec.pY_jX]
end GlobalTheory.Core.Rk.SW.Model
