-- Prove2me | solution 1 for GlobalTheory.SecTower.exists_veryAmpleBy_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:32:57.223719+00:00
-- url     : https://prove2.me/submissions/378b2a20-deb1-4747-af30-7b4a4a61cfc1

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionPull
import Definitions.hex_7e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPull
import Definitions.hex_59.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGradedRingKernelLift
import Definitions.hex_db.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSectionLiftBaseChangeH1VanishingTestRingStatement
import Definitions.hex_fd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsH1VanishesGeneratedPullbackPowTensorDualStatement
import Definitions.hex_7a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompatibleGeneratingSectionsAllThickenings
import Theorems.hex_23.hex_c2.Thm_GlobalTheory_AbLaw_VeryAmplePull_veryAmpleBy_pull
import Theorems.hex_25.hex_44.Thm_GlobalTheory_BaseExpansionExists_exists_pull
import Theorems.hex_33.hex_ae.Thm_GlobalTheory_GenericFibreSections_exists_pull
import Theorems.hex_a6.hex_ac.Thm_GlobalTheory_SecPullIso_exists_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0d.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_idIsoL_isGen
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SecTower
namespace GlobalTheory.SecTower
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of R)) {H : LB X} {n : ℕ} {s : Fin (n + 1) → LB.Sec H} (hH : H.IsLB)
    (hs : VeryAmpleBy f H s) :
    ∃ s' : Fin (n + 1) → LB.Sec (H.pull (pullback.fst f (Spec.map (CommRingCat.ofHom g)))),
      VeryAmpleBy (pullback.snd f (Spec.map (CommRingCat.ofHom g)))
        (H.pull (pullback.fst f (Spec.map (CommRingCat.ofHom g)))) s' := by
  have hL := LB.isLB_pull hH (pullback.fst f (Spec.map (CommRingCat.ofHom g)))
  have hw := CubePf.idIsoL_isGen hL
  choose s' hs' using fun j => GlobalTheory.SecPullIso.exists_pull _ H (H.pull _) _ hH hL hw (s j)
  refine ⟨s', GlobalTheory.AbLaw.VeryAmplePull.veryAmpleBy_pull R X f H n s hH hs R' g _ _ _ pullback.condition ?_ _ _ s' hL hw
    hs'⟩
  rw [pullback.lift_fst_snd]
  infer_instance
end GlobalTheory.SecTower
