-- Prove2me | solution 1 for GlobalTheory.RepUniq.noZero_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:50:59.066931+00:00
-- url     : https://prove2.me/submissions/b849104d-e646-4acb-95e2-bdd75fe5a79b

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_54.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsoOfProjectiveCoordinateRepresentation
import Theorems.hex_51.hex_05.Thm_GlobalTheory_RepUniq_noZero_of_span
import Theorems.hex_e8.hex_d3.Thm_GlobalTheory_RepUniq_exists_affine_secCoord
import Theorems.hex_1f.hex_e4.Thm_GlobalTheory_RepUniq_span_eq_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.RepUniq
open TopologicalSpace GlobalTheory.Cartier GlobalTheory.ProjSpace
variable {σ : Type} {T T' X X' X'' : Scheme.{0}}
variable {M : LB X} {th : σ → M.Sec} {M' : LB X'} {th' : σ → M'.Sec} {M'' : LB X''} {th'' : σ → M''.Sec}
  {x : T ⟶ X} {x' : T ⟶ X'} {x'' : T ⟶ X''}
variable {R : Type} [CommRing R] {I I' : Ideal (MvPolynomial σ R)} {s : X ⟶ Sp R} {s' : X' ⟶ Sp R}
namespace GlobalTheory.RepUniq
theorem _root_.solution (h : ProjRep I s M th) (k : M.ι) : NoZero fun i => (th i).f k := fun t ht => by
  obtain ⟨W, hW, j, hj, htW, hc⟩ := exists_affine_secCoord h.1 th (𝟙 X) t
  obtain ⟨i, hi⟩ := noZero_of_span (span_eq_top h hc) t htW
  refine ⟨i, ?_⟩
  have hm : t ∈ W ⊓ M.U k := ⟨htW, ht⟩
  have e := congrArg (X.presheaf.germ _ t hm).hom (sec_compat (th i) j k (inf_le_left.trans hj) inf_le_right)
  rw [map_mul, germ_resG, germ_resG, germ_resG] at e
  have hi' : IsUnit ((X.presheaf.germ _ t (hj htW)).hom ((th i).f j)) :=
    (congrArg IsUnit (germ_resG hj t htW ((th i).f j))).mp hi
  exact isUnit_of_mul_isUnit_right ((congrArg IsUnit e).mp hi')
end GlobalTheory.RepUniq
