-- Prove2me | solution 1 for RootFieldNumerics.RF.Fib.val_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:13:22.897686+00:00
-- url     : https://prove2.me/submissions/dfb4a2e6-3de1-4085-b429-b17fdedd4a0c

import Definitions.hex_02.hex_79.Def_Development_WeilBound_CoreStatements_FlagImmersions_FibSandwich
import Definitions.hex_da.hex_c1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GhModel
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_fb.hex_53.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsIntProj
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_valAt_restrict
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar.LieTangent
open RootFieldNumerics RootFieldNumerics.RF RootFieldNumerics.RF.Fib
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E] {M : LieModel G ξ E} {V L : Type} [CommRing V] [IsLocalRing V] [Field L]
  [Algebra V L] {z : Spec (CommRingCat.of V) ⟶ X} {EC : Type} [AddCommGroup EC] [Module L EC] [Module V EC]
  [IsScalarTower V L EC] {MC : LieModel G (Spec.map (CommRingCat.ofHom (algebraMap V L)) ≫ z) EC}
namespace RootFieldNumerics.RF.Fib
theorem _root_.solution (hξ : IsCptGen ξ) {e : E} {w : EC} {a : Ω} {r : V} (ha : ValAt ξ z a r)
    (h : M.ValAt (Spec.map (CommRingCat.ofHom (algebraMap V L)) ≫ z) e (MC.pt w)) :
    M.ValAt (Spec.map (CommRingCat.ofHom (algebraMap V L)) ≫ z) (a • e) (MC.pt (r • w)) := by
  obtain ⟨hc, -⟩ := id h
  obtain ⟨h1, s, hs1, hs2⟩ := ProjectiveLinePlaces.valAt_restrict (algebraMap V L) rfl hc ha
  have key := LieModel.ValAt.smul h h1 s
  rw [hs1, hs2] at key
  convert key using 1
  apply Over.OverMorphism.ext
  rw [← algebraMap_smul L r w, MC.smul, Over.comp_left]
  rfl
end RootFieldNumerics.RF.Fib
