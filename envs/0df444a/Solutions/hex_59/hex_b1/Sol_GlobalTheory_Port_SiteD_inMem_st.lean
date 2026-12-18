-- Prove2me | solution 1 for GlobalTheory.Port.SiteD.inMem_st
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T22:37:54.70147+00:00
-- url     : https://prove2.me/submissions/ebea506b-6b0b-4554-b564-7329f4e02cdd

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_BaseLevels_LevelsGEmpty
import Definitions.hex_25.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_MemAll
import Definitions.hex_75.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsChartedLabAt
import Definitions.hex_60.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_CompInjLocJ
import Definitions.hex_e0.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_TwistedLevelAgreement_StepInTwK
import Definitions.hex_56.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_TiedCls
import Definitions.hex_e8.hex_4e.Def_Formalism_LocalToGlobal_HermitianForms_BothLemmas
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_a8.hex_44.Def_Formalism_LocalToGlobal_HermitianForms_ExtraSym
import Definitions.hex_e7.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocTiesOf
import Definitions.hex_e0.hex_40.Def_Formalism_LocalToGlobal_InertKernelTheory_ProjRSurj
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_c3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MemberChainFormsLevelPrimeEqMember
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.AgreeLv Formalism.MainNotions.G.KAat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X0 : Formalism.L2.Herm.Herm0 D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
variable {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P}
variable {X0 u w hg}
variable (X0 u w hg) (M)
variable {X0 u w hg M}
variable {Tw : TwForms D} {μ : D.what₂.Tup}
namespace GlobalTheory.Port
namespace SiteD
theorem _root_.solution (Z : SiteD X0 u w hg (D.fm u)) (Tw : TwForms D) (Fl : Fills (D.gat u w hg)) (ht : Fl.t = D.R.t) (Gt : GatTies D)
    (j : ℕ) (hj : j + 1 ≤ D.R.m) : ((Z.inMem Tw Fl ht Gt).at' j hj).st = Z.st Fl ht Gt j hj := rfl
end SiteD
end GlobalTheory.Port
