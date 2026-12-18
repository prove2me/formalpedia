-- Prove2me | solution 1 for Formalism.MainNotions.G.ChF.HypTies.atHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T00:57:42.964957+00:00
-- url     : https://prove2.me/submissions/adef66ee-03ab-475d-b62d-2323b5ecdfae

import Definitions.hex_ff.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypVinRec
import Definitions.hex_4e.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypInvLe
import Definitions.hex_38.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypForms
import Definitions.hex_ad.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypEvChain
import Definitions.hex_49.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLat
import Definitions.hex_c0.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypChi
import Definitions.hex_df.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_IntWOfPow
import Definitions.hex_74.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypFin
import Definitions.hex_73.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ValIntN
import Definitions.hex_56.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_TiedCls
import Definitions.hex_e7.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocTiesOf
import Definitions.hex_3c.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan
import Definitions.hex_6a.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_SiteGoodPrimeTorsion
import Theorems.hex_af.hex_fb.Thm_Formalism_MainNotions_G_ChF_StepTies_ties
import Theorems.hex_01.hex_c2.Thm_Formalism_MainNotions_G_ChF_StepTies_valIntN
import Theorems.hex_7a.hex_16.Thm_Formalism_MainNotions_G_ChF_StepTies_twUnit
import Theorems.hex_54.hex_6b.Thm_Formalism_MainNotions_G_ChF_HypTiesI_fin
import Theorems.hex_c3.hex_b0.Thm_Formalism_MainNotions_G_ChF_HypTiesI_hyp
import Theorems.hex_06.hex_e5.Thm_Formalism_MainNotions_G_ChF_HypTies_toI
import Theorems.hex_ca.hex_88.Thm_Formalism_MainNotions_G_ChF_HypTies_hyp
import Theorems.hex_3f.hex_f2.Thm_Formalism_L2_G_Cmp_CmpHypR_hyp
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c9.hex_f6.Thm_Formalism_MainNotions_OrbitPlaces_KG_step
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_93.hex_6e.Thm_PI_OddDualWeyl_Low_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChF
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PStabEq Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ.PValIntN Formalism.MainNotions.G.CmpJ.PInvLe
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X0 : Formalism.L2.Herm.Herm0 D} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
variable {Gt : GatTies D} {c : LatCmp D} {T : ∀ u : D.what₂.Word, Forms0 D u}
namespace Formalism.MainNotions.G.ChF
namespace HypTies
theorem _root_.solution {Z : AtIn X0 Tw u μ w h Lv} (A : HypTies Z Gt c) (K : CmpTied D X0 T Gt c) : AtHyp Z Gt c where
  fl_t := A.fl_t
  fill := A.fill
  ties := fun j hj => (A.step j hj).ties
  hypC := fun j hj => (A.step j hj).hypC
  ok := fun j hj => (A.step j hj).ok
  twUnit := fun j hj => (A.step j hj).twUnit K A.fl_t A.fill
  valIntN := fun j hj => (A.step j hj).valIntN K A.fl_t A.fill
  fin := A.toI.fin K
  card := (A.hyp K).card
end HypTies
end Formalism.MainNotions.G.ChF
