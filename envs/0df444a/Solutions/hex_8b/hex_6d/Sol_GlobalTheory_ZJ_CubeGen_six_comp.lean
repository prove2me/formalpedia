-- Prove2me | solution 1 for GlobalTheory.ZJ.CubeGen.six_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:18:22.404398+00:00
-- url     : https://prove2.me/submissions/2347c38f-1f3a-4a40-9935-86f2940b7e2d

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFacOfClosedPoint
import Theorems.hex_30.hex_22.Thm_GlobalTheory_ZJ_CubeGen_six_map
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.CubeGen
variable {S S' : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {G' : Over S'} [GrpObj G']
namespace GlobalTheory.ZJ.CubeGen
theorem _root_.solution {T T' : Over S} (r : T'.left ⟶ T.left) (x b c : T ⟶ G) (x' b' c' : T' ⟶ G)
    (hx : x'.left = r ≫ x.left) (hb : b'.left = r ≫ b.left) (hc : c'.left = r ≫ c.left) (i : Fin 6) :
    (six x' b' c' i).left = r ≫ (six x b c i).left := by
  let ρ : T' ⟶ T := Over.homMk r (by rw [← Over.w x, ← Category.assoc, ← hx, Over.w])
  have e := six_map (preHom (G := G) ρ) x b c i
  rw [show preHom ρ x = x' from Over.OverMorphism.ext hx.symm, show preHom ρ b = b' from Over.OverMorphism.ext hb.symm,
    show preHom ρ c = c' from Over.OverMorphism.ext hc.symm] at e
  rw [← e]
  rfl
end GlobalTheory.ZJ.CubeGen
