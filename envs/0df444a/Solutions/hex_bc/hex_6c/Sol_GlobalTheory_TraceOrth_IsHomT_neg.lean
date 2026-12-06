-- Prove2me | solution 1 for GlobalTheory.TraceOrth.IsHomT.neg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:34:17.835082+00:00
-- url     : https://prove2.me/submissions/48e31abf-c893-4c71-9215-54fe2a633ab2

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceOrthogonality
import Theorems.hex_cd.hex_73.Thm_GlobalTheory_TraceOrth_hom_ext_pt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
namespace GlobalTheory.TraceOrth
section Points
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {Y : Scheme.{0}} {x x' : Y ⟶ S}
section
variable {Z : Scheme.{0}} {y : Z ⟶ S} (t : Z ⟶ Y) (h : t ≫ x = y)
theorem pt_negT (a : Over.mk y ⟶ A) : pt t h a ≫ (negT A (Over.mk x)).left = pt t h a⁻¹ := by
  rw [pt, ← Over.comp_left, negT, comp_lift, lift_fst, lift_snd_assoc]; rfl
end
end Points
end GlobalTheory.TraceOrth
end
end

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.TraceOrth
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {Y : Scheme.{0}} {x x' : Y ⟶ S}
variable {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left}
theorem solution (H : IsHomT Ψ) : (negT A (Over.mk x)).left ≫ Ψ = Ψ ≫ (negT A (Over.mk x')).left := by
  refine hom_ext_pt fun Z t a => ?_
  obtain ⟨φ, hφ⟩ := H Z _ _ t rfl rfl
  rw [← Category.assoc, ← Category.assoc, pt_negT, hφ, hφ, pt_negT, map_inv]
