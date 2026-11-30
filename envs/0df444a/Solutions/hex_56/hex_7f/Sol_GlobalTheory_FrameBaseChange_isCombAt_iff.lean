-- Prove2me | solution 1 for GlobalTheory.FrameBaseChange.isCombAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:51:51.22057+00:00
-- url     : https://prove2.me/submissions/a5a5567f-1596-4c90-b9f4-7f85c30c526a

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_1c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBaseChangeEigenBasis
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrameBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable {T : Type} [CommRing T] {x : Sp T ⟶ Xo.X}
namespace GlobalTheory.FrameBaseChange
theorem _root_.solution {m : ℕ} (v : Fin m → (tEps x ⟶ Xo.univ.t.G)) (cf : Fin m → T)
    (W : tEps x ⟶ Xo.univ.t.G) :
    IsCombAt x (fun j => (v j).left) cf W.left ↔ ∏ j, epsEnd x (cf j) ≫ v j = W := by
  constructor
  · rintro ⟨u, hu, hprod⟩
    have e : u = fun j => epsEnd x (cf j) ≫ v j := funext fun j => Over.OverMorphism.ext (hu j)
    subst e
    apply Over.OverMorphism.ext
    rw [← hprod, Fin.prod_ofFn]
  · intro h
    refine ⟨fun j => epsEnd x (cf j) ≫ v j, fun j => rfl, ?_⟩
    rw [Fin.prod_ofFn, h]
end GlobalTheory.FrameBaseChange
