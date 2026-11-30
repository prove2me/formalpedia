-- Prove2me | solution 1 for GlobalTheory.iteratedDeriv_comp_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:25:20.006205+00:00
-- url     : https://prove2.me/submissions/8eb5b2ff-aa13-4ad2-b535-f0cf26a788ba

import Mathlib
import Definitions.hex_3d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTaylorSeriesConverges
import Theorems.hex_74.hex_4c.Thm_GlobalTheory_hasDerivAt_iteratedFDeriv_line

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap Filter Topology
open scoped Nat
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℂ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (x : V) :
    ∀ j : ℕ, iteratedDeriv j (fun s : ℝ => f (s • x)) =
      fun s => iteratedFDeriv ℝ j f (s • x) (fun _ => x)
  | 0 => by ext s; simp
  | j + 1 => by
    rw [iteratedDeriv_succ, solution f hf x j]
    ext s
    exact (hasDerivAt_iteratedFDeriv_line f hf x j s).deriv
end GlobalTheory
