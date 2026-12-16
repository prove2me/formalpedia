-- Prove2me | solution 1 for GlobalTheory.T.thetaGroup_symmetricLift_action_fieldExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:00:04.893071+00:00
-- url     : https://prove2.me/submissions/cab1cc5d-ff07-4c98-a8dd-7b2f7bd06a7a

import Mathlib
import Definitions.hex_7e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGroupSymmetricLiftActionFieldExtension
import Definitions.hex_67.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamExt
import Definitions.hex_35.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGroupSymmetricLiftActionFieldExtensionStatement
import Theorems.hex_bb.hex_bd.Thm_GlobalTheory_Mum_Desc_isActOf_secExt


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
open GlobalTheory.Mum GlobalTheory.Mum.Desc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (A : PolAV (Sp (FractionRing R))) (F : Type) [Field F] [Algebra (FractionRing R) F] (em : Kb R →ₐ[FractionRing R] F) (N : ℕ), Odd N → ∀ (x : TFK (R := R) (Kb R) ⟶ A.A) (θ : ThetaGrp A.A A.L (N : ℤ) (TFK (R := R) (Kb R))) (θ' : ThetaGrp A.A A.L (N : ℤ) (TFK (R := R) F)), SymLift A.A A.L N N x θ → SymLift A.A A.L N N (baseEm em ≫ x) θ' → ∀ t t' : SecF A (Kb R) N, IsActOf A.A A.L N θ t t' → IsActOf A.A A.L N θ' (secExt A em N t) (secExt A em N t') := by
  first | exact @GlobalTheory.Mum.Desc.isActOf_secExt | exact GlobalTheory.Mum.Desc.isActOf_secExt | (intros; apply GlobalTheory.Mum.Desc.isActOf_secExt <;> assumption)
end _root_.GlobalTheory.T
