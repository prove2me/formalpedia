-- Prove2me | solution 1 for GlobalTheory.SiegMin.finite_of_finite_closedPoints
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T12:28:41.32704+00:00
-- url     : https://prove2.me/submissions/9e259a6e-1415-4189-afb9-b467d963c857

import Mathlib
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_10.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteOpenImmersionPSpace
import Definitions.hex_02.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteNormalisationProjectiveQuasiFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SiegMin
theorem _root_.solution {T : Type*} [TopologicalSpace T] [JacobsonSpace T]
    (h : (closedPoints T).Finite) : Finite T := by
  have hall : ∀ x : T, x ∈ closedPoints T := by
    intro x
    have e := closure_inter_closedPoints (isClosed_closure (s := ({x} : Set T)))
    have hfin : (closure {x} ∩ closedPoints T).Finite := h.subset Set.inter_subset_right
    have hc : IsClosed (closure {x} ∩ closedPoints T) := by
      rw [← Set.biUnion_of_singleton (closure {x} ∩ closedPoints T)]
      exact hfin.isClosed_biUnion (fun y hy => hy.2)
    have hx : x ∈ closure {x} := subset_closure rfl
    rw [← e, hc.closure_eq] at hx
    exact hx.2
  have : (Set.univ : Set T).Finite := h.subset (fun x _ => hall x)
  exact Set.finite_univ_iff.mp this
