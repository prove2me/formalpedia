-- Prove2me | solution 1 for GlobalTheory.Mem.R3.ResTest.restrictNonzero_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T07:26:14.325673+00:00
-- url     : https://prove2.me/submissions/7ee74a3c-92c1-4666-ad26-b9b4803b32d7

import Mathlib
import Definitions.hex_f6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ComplexSidePlacesIffMemNonzeroIndexPlaces
import Definitions.hex_f6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeoHalfUpd
import Definitions.hex_ab.hex_5f.Def_P2M_NonzeroPlacesLifts_435d0cd3ea15
import Definitions.hex_e2.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IntertwinersExistScalarUpdateInvariant
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_b2.hex_e8.Thm_GlobalTheory_Mem_R3_Dat_restrictNonzeroOfExists_exists_lifts
import Theorems.hex_6a.hex_1a.Thm_GlobalTheory_Mem_R3_Dat_restrictNonzeroOfExists_nonzero_places
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Cx GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.ResTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Stages} {px : PreX X.B.toPre} {I : ColIn X.B px} {hX : X.B.fields.Ok} {T : Top.TwDat X.B}
  {Wt Wt' Wt'' : Set X.B.places.Pl} (z : Dat X I hX T Wt)
namespace GlobalTheory.Mem.R3.ResTest
theorem _root_.solution (F0) (e : z.R.toRealDat.ExAt) (h : z.W1 F0 ⊆ Wt) :
    ((z.restrictNonzeroOfExists F0 e h).restrictNonzeroOfExists F0 (z.restrictNonzeroOfExists_exists_lifts F0 e h) (z.restrictNonzeroOfExists_nonzero_places F0 e h).le).W1 F0 = z.W1 F0 :=
  (Dat.restrictNonzeroOfExists_nonzero_places _ F0 _ _).trans (z.restrictNonzeroOfExists_nonzero_places F0 e h)
end GlobalTheory.Mem.R3.ResTest
