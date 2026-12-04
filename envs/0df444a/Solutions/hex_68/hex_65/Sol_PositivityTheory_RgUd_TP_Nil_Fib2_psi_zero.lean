-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Fib2.psi_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:21:29.610408+00:00
-- url     : https://prove2.me/submissions/f7f67d89-6fbb-401a-be13-e2de0a0f08f3

import Definitions.hex_28.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_ContinuousOnZpart
import Definitions.hex_5f.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_ContinuousLinearMat
import Definitions.hex_2d.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_PsiBiUnion
import Theorems.hex_dd.hex_19.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_psi_of_mem
import Theorems.hex_b3.hex_4e.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_psi_of_not
import Theorems.hex_aa.hex_d7.Thm_PositivityTheory_RgUd_TP_Nil_Fib1_sub_mem_NB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib1
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
variable {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
namespace PositivityTheory.RgUd.TP.Nil.Fib2
theorem _root_.solution (hZ : CR Z) (A : Set (Matrix (Fin n) (Fin n) k)) {h : Sp k n → ℂ}
    (h0 : ∀ p ∈ NB Z ×ˢ (Set.univ : Set (Fin n → k)), h p = 0) : psi Z A h = 0 := by
  funext p
  by_cases hp : p.1 ∈ CC Z
  · rw [psi_of_mem hp, h0 _ ⟨sub_mem_NB hZ hp, Set.mem_univ _⟩, mul_zero, Pi.zero_apply]
  · rw [psi_of_not hp, Pi.zero_apply]
end PositivityTheory.RgUd.TP.Nil.Fib2
