-- Prove2me | solution 1 for GlobalTheory.Adelic.IndepBaseChange.comb_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:15:27.69343+00:00
-- url     : https://prove2.me/submissions/1d2aed5c-541e-4c97-9920-15e32e77a349

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_a6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndepBaseChange
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.Adelic GlobalTheory.Adelic.IndepBaseChange
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.Adelic.IndepBaseChange
theorem _root_.solution {k : Type} [Field k] (S : LinSys k) (u : Fin S.N → k) (i : S.L.ι) {W : S.Y.Opens}
    (h : W ≤ S.L.U i) : resG S.Y h ((S.comb u).f i) =
      ∑ j, ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ S.str.appLE ⊤ W le_top).hom (u j) *
        resG S.Y h ((S.b j).f i) := by
  let e : S.L.Sec →+ Γ(S.Y, W) :=
    { toFun := fun s => resG S.Y h (s.f i), map_zero' := map_zero _, map_add' := fun _ _ => map_add _ _ _ }
  refine (map_sum e _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  refine (map_mul (resG S.Y h) _ _).trans (congrArg (· * _) ?_)
  refine (LB.resG_resG _ _ _).trans ?_
  rfl
end GlobalTheory.Adelic.IndepBaseChange
