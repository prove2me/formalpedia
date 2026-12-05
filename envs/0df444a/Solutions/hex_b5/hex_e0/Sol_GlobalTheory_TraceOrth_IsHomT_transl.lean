-- Prove2me | solution 1 for GlobalTheory.TraceOrth.IsHomT.transl
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:22:52.337733+00:00
-- url     : https://prove2.me/submissions/ba2bc3f6-bbec-4fec-9ff2-02fdf0874614

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceOrthogonality
import Theorems.hex_cd.hex_73.Thm_GlobalTheory_TraceOrth_hom_ext_pt
import Theorems.hex_76.hex_3f.Thm_GlobalTheory_TraceOrth_pt_inj
import Theorems.hex_8f.hex_ed.Thm_GlobalTheory_TraceOrth_pt_nat
import Theorems.hex_49.hex_a9.Thm_GlobalTheory_TraceOrth_pt_transl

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
theorem solution (H : IsHomT Ψ) {d : Over.mk x ⟶ A} {e : Over.mk x' ⟶ A}
    (hd : pt (𝟙 Y) (Category.id_comp x) d ≫ Ψ = pt (𝟙 Y) (Category.id_comp x') e) :
    (translT A d).left ≫ Ψ = Ψ ≫ (translT A e).left := by
  refine hom_ext_pt fun Z t a => ?_
  obtain ⟨φ, hφ⟩ := H Z _ _ t rfl rfl
  have := pt_inj _ _ ((hφ _).symm.trans (pt_nat hd t rfl rfl))
  rw [← Category.assoc, ← Category.assoc, pt_transl, hφ, hφ, pt_transl, map_mul, this]
