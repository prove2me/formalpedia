-- Prove2me | solution 1 for GlobalTheory.ZJ.exists_stalk_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:48:42.864006+00:00
-- url     : https://prove2.me/submissions/287335bf-37f3-47e1-842a-fbee2c1d2bb2

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_85.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AlgHomEqOfReductionEqOfCoordsEq
import Definitions.hex_e2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointEqOfReductionCoords
import Theorems.hex_df.hex_23.Thm_P2M_GlobalTheory_ZJ_comp_toSpec__eq_11e8071af3dc
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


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
open GlobalTheory GlobalTheory.ZJ
namespace GlobalTheory.ZJ
theorem _root_.solution {X : Scheme.{0}} (W : X.Opens) (w : X) (hw : w ∈ W) {L : CommRingCat.{0}}
    [IsLocalRing L] (m : Spec L ⟶ W.toScheme) (hm : (m ≫ W.ι) (IsLocalRing.closedPoint L) = w) :
    ∃ ψ : X.presheaf.stalk w ⟶ L, IsLocalHom ψ.hom ∧ Spec.map ψ ≫ X.fromSpecStalk w = m ≫ W.ι ∧
      X.presheaf.germ W w hw ≫ ψ = ptVal W m := by
  subst hm
  have h := Scheme.Spec_stalkClosedPointTo_fromSpecStalk (m ≫ W.ι)
  refine ⟨Scheme.stalkClosedPointTo (m ≫ W.ι), inferInstance, h, ?_⟩
  apply Spec.map_injective
  rw [← comp_toSpecΓ_eq, Spec.map_comp, ← Scheme.Opens.fromSpecStalkOfMem_toSpecΓ, ← Category.assoc]
  congr 1
  rw [← cancel_mono W.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, h]
end GlobalTheory.ZJ
