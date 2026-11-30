-- Prove2me | solution 1 for GlobalTheory.hasDerivAt_iteratedFDeriv_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:14:15.860281+00:00
-- url     : https://prove2.me/submissions/966796eb-2a1f-4a53-90c6-4247a6687586

import Mathlib
import Definitions.hex_3d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTaylorSeriesConverges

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
    (f : V → ℂ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (x : V) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ j f (s • x) (fun _ => x))
      (iteratedFDeriv ℝ (j + 1) f (t • x) (fun _ => x)) t := by
  have h1 : HasFDerivAt (iteratedFDeriv ℝ j f) (fderiv ℝ (iteratedFDeriv ℝ j f) (t • x)) (t • x) :=
    ((hf.differentiable_iteratedFDeriv (by exact_mod_cast ENat.coe_lt_top j)) (t • x)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa using (hasDerivAt_id t).smul_const x
  have h3 := h1.comp_hasDerivAt t h2
  have h4 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => V) ℂ
    (fun _ => x)).hasFDerivAt.comp_hasDerivAt t h3
  rw [iteratedFDeriv_succ_apply_left]
  exact h4
end GlobalTheory
