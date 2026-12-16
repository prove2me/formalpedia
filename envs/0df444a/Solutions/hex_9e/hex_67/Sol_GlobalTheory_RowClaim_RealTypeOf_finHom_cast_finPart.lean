-- Prove2me | solution 1 for GlobalTheory.RowClaim.RealTypeOf.finHom_cast_finPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:49:03.868601+00:00
-- url     : https://prove2.me/submissions/599ba4ce-c332-4171-8666-99975e525f50

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_f4.hex_db.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealDataStabilizer
import Definitions.hex_85.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemLevelOfThetaDatumNeZero
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialModelCoefficientSpaceRealPoints
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_e9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealModelSq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_ee.hex_45.Thm_GlobalTheory_LevelNbhd_finHom_finPartG
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus posDef_dual)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowClaim GlobalTheory.RowClaim.RealTypeOf
open GlobalTheory.CoefModel
variable {D : D7}
namespace GlobalTheory.RowClaim.RealTypeOf
theorem _root_.solution {Λ : Submodule (𝓞 D.host.E) (Fin D.sp.X'.rank → D.host.E)} (Y : LSp D) (hY : Y = ⟨D.sp.X', Λ⟩)
    (k : GA D Y.sp) :
    (finHom D.sp.X').rangeRestrict (cast (congrArg (fun X : LSp D => GA D X.sp) hY) (GlobalTheory.LevelNbhd.finPartG Y.sp k)) =
      (finHom D.sp.X').rangeRestrict (cast (congrArg (fun X : LSp D => GA D X.sp) hY) k) := by
  subst hY
  exact Subtype.ext (GlobalTheory.LevelNbhd.finHom_finPartG _ k)
end GlobalTheory.RowClaim.RealTypeOf
