-- Prove2me | solution 1 for GlobalTheory.T.splitTorus_hom_eq_of_bcMap_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:58:22.1825+00:00
-- url     : https://prove2.me/submissions/1325aae0-9c7e-46cd-88f7-603f905d1868

import Mathlib
import Definitions.hex_42.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusHomEqOfNilpotent
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_c1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusHomEqOfNilpotentStatement
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_78.hex_be.Thm_GlobalTheory_splitTorus_hom_eq_of_nilpotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A κ : Type) [CommRing A] [IsLocalRing A] [CommRing κ] (π : A →+* κ), Function.Surjective π → IsNilpotent (RingHom.ker π) → ∀ (X : Type) [AddCommGroup X] (H : Over (Sp A)) [GrpObj H] [IsCommMonObj H] (i₁ i₂ : splitTorus (Sp A) X ⟶ H), IsMonHom i₁ → IsMonHom i₂ → GlobalTheory.SplitTorus.bcMap (spMap π) X ≫ i₁.left = GlobalTheory.SplitTorus.bcMap (spMap π) X ≫ i₂.left → i₁ = i₂ := by
  first | exact @GlobalTheory.splitTorus_hom_eq_of_nilpotent | exact GlobalTheory.splitTorus_hom_eq_of_nilpotent | (intros; apply GlobalTheory.splitTorus_hom_eq_of_nilpotent <;> assumption)
end _root_.GlobalTheory.T
