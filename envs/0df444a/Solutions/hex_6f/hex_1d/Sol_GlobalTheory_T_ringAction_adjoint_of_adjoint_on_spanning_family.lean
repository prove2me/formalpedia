-- Prove2me | solution 1 for GlobalTheory.T.ringAction_adjoint_of_adjoint_on_spanning_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:29:12.917142+00:00
-- url     : https://prove2.me/submissions/2ffdf97a-793d-4818-9ff1-e3ab16af34cd

import Mathlib
import Definitions.hex_1f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingActionAdjointOfAdjointOnSpanningFamily
import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
import Definitions.hex_2b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingActionAdjointOfAdjointOnSpanningFamilyStatement
import Theorems.hex_c2.hex_a8.Thm_GlobalTheory_AdjSpan_adj_of_span
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc GlobalTheory.ActFin
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A] (Q : LB (A ⊗ A).left), QHyp A Q → ∀ (O : Type) [Ring O] (bar : O → O) (r : ℕ) (e : Fin r → O), (∀ a b, bar (a + b) = bar a + bar b) → Submodule.span ℤ (Set.range e) = ⊤ → ∀ (act : O → (A ⟶ A)), IsRAct A act → (∀ i, LBIso (Q.pull (lift (fst A A ≫ act (e i)) (snd A A)).left) (Q.pull (lift (fst A A) (snd A A ≫ act (bar (e i)))).left)) → Adj A Q bar act := by
  first | exact @GlobalTheory.AdjSpan.adj_of_span | exact GlobalTheory.AdjSpan.adj_of_span | (intros; apply GlobalTheory.AdjSpan.adj_of_span <;> assumption)
end _root_.GlobalTheory.T
