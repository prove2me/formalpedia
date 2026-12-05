-- Prove2me | solution 1 for GlobalTheory.TraceOrth.isHomT_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:40:37.593798+00:00
-- url     : https://prove2.me/submissions/4c53108e-d22b-4e6f-b5db-a60ead2b9384

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceOrthogonality
import Theorems.hex_db.hex_1a.Thm_GlobalTheory_HeckeFrCompare_conj_apply
import Theorems.hex_26.hex_30.Thm_GlobalTheory_TraceOrth_IsHomT_comp
import Theorems.hex_fd.hex_dd.Thm_GlobalTheory_TraceOrth_exists_tr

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {K : Type} [CommRing K]
variable {x x' x'' : Sp K ⟶ Xo.X}
theorem solution (f : Fib Xo x ⟶ Fib Xo x') [IsMonHom f] : IsHomT (conj x x' f.left) := by
  rintro Z _ _ t rfl rfl
  obtain ⟨tr, h⟩ := exists_tr x t
  obtain ⟨tr', h'⟩ := exists_tr x' t
  refine ⟨tr'.symm.toMonoidHom.comp ((MonoidHom.mk' (· ≫ f) fun a b => MonObj.mul_comp a b f).comp tr.toMonoidHom),
    fun a => ?_⟩
  rw [conj_apply, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, h, h']
  exact (congrArg CommaMorphism.left (tr'.apply_symm_apply (tr a ≫ f))).symm
