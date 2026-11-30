-- Prove2me | solution 1 for GlobalTheory.EtaVal.FibEx.val_of_pmaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:15:47.747143+00:00
-- url     : https://prove2.me/submissions/4ff4d370-9f6e-42a5-86a0-8bfdf60bfb09

import Mathlib
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_8a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsFibIntTh
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaVal
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.EtaVal.FibEx
namespace GlobalTheory.EtaVal.FibEx
theorem _root_.solution {X X' S S' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {w : LB.Iso L' (L.pull F)}
    {e : S ⟶ X} {e' : S' ⟶ X'} {h : S' ⟶ S} (he : e' ≫ F = h ≫ e) {a : LB.Gen (L'.pull e')} {t : LB.Gen (L.pull e)}
    (H : PMaps w (K := PUnit) (fun _ => e') (fun _ => e) (fun _ => 1) a t h) (z : S') {J' J}
    (hJ' : Good L' z J') (hJ : Good L z J) :
    Geo.Tor.gw w e' z (J (h ≫ e)) (J' e') * val (L := L') (φ := fun _ : PUnit => e') (ε := fun _ => 1) a (𝟙 _) z J' =
      val (L := L) (φ := fun _ : PUnit => e) (ε := fun _ => 1) t h z J := by
  have k := H _ (𝟙 _) z (fun _ => J (h ≫ e)) (fun _ => J' e')
    (fun _ => (congrArg (fun q => q z ∈ L.U (J (h ≫ e))) he).mpr (hJ (h ≫ e))) (fun _ => hJ' e')
  rw [Fintype.prod_unique, zpow_one, Category.id_comp, Category.id_comp] at k
  rw [val_of a (𝟙 _) z J' (fun _ => J' e') (fun _ => by rw [Category.id_comp])]
  exact k.symm
end GlobalTheory.EtaVal.FibEx
