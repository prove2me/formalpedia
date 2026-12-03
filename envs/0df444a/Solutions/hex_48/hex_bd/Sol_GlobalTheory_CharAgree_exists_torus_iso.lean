-- Prove2me | solution 1 for GlobalTheory.CharAgree.exists_torus_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:10:35.78155+00:00
-- url     : https://prove2.me/submissions/0ac9e630-8264-4464-bad1-9c48bb610c3e

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_a5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreAbelianPartIso
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_27.hex_be.Thm_GlobalTheory_gtCoord_i_comp_q


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.CharAgree
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
variable [IsLocalRing R] [IsNoetherianRing R] (hI : I ≠ ⊤)
include hI
namespace GlobalTheory.CharAgree
theorem _root_.solution (g : GtCoord I D e G) (g' : GtCoord I D' e G) :
    ∃ θ : splitTorus _ D'.X ≅ splitTorus _ D.X, IsMonHom θ.hom ∧ θ.hom ≫ g.i = g'.i := by
  have m : Mono g.i := ⟨fun a b h => g.isKernel.hom_ext h (toUnit_unique _ _)⟩
  have m' : Mono g'.i := ⟨fun a b h => g'.isKernel.hom_ext h (toUnit_unique _ _)⟩
  have := g.i_hom
  have := g'.i_hom
  let u := g.isKernel.lift g'.i (toUnit _) (gtCoord_i_comp_q hI g g')
  let v := g'.isKernel.lift g.i (toUnit _) (gtCoord_i_comp_q hI g' g)
  have hu : u ≫ g.i = g'.i := g.isKernel.lift_fst _ _ _
  have hv : v ≫ g'.i = g.i := g'.isKernel.lift_fst _ _ _
  refine ⟨⟨u, v, ?_, ?_⟩, ⟨?_, ?_⟩, hu⟩
  · rw [← cancel_mono g'.i, Category.assoc, hv, hu, Category.id_comp]
  · rw [← cancel_mono g.i, Category.assoc, hu, hv, Category.id_comp]
  · change η ≫ u = η
    rw [← cancel_mono g.i, Category.assoc, hu, IsMonHom.one_hom, IsMonHom.one_hom]
  · change μ ≫ u = (u ⊗ₘ u) ≫ μ
    rw [← cancel_mono g.i, Category.assoc, hu, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
      tensorHom_comp_tensorHom_assoc, hu]
end GlobalTheory.CharAgree
