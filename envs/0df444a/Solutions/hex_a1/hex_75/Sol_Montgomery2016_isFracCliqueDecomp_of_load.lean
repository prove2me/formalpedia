-- Prove2me | solution 1 for Montgomery2016.isFracCliqueDecomp_of_load
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:08:24.806262+00:00
-- url     : https://prove2.me/submissions/fcac6d56-8b38-4433-b2ac-723a4f1b55b3

module
public import Mathlib
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
public import Definitions.hex_4a.hex_d2.Def_MontgomerySolution

set_option autoImplicit true
@[expose] public section
public section
open Montgomery2016
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace Montgomery2016
theorem _root_.solution {r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : Finset V → ℝ} (h0 : ∀ t, 0 ≤ w t)
    (h1 : ∀ p q, G.Adj p q → Montgomery.load r G w p q = 1) :
    IsFracCliqueDecomp G r w := by
  refine ⟨h0, fun e he => ?_⟩
  induction e using Sym2.ind with
  | h p q =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    rw [← h1 p q he]
    unfold Montgomery.load
    refine sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [mem_filter, edgesIn, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    tauto
end Montgomery2016
