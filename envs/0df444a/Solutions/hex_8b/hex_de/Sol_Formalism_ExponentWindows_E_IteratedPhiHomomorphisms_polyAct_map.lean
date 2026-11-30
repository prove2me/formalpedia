-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.polyAct_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:41:23.428448+00:00
-- url     : https://prove2.me/submissions/8163d6f8-71da-433a-8cbb-23638bc32497

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
open PowerSeries
variable {O : Type} [CommRing O]
variable {V V' : Type} [AddCommGroup V] [Module (PowerSeries O) V] [AddCommGroup V']
  [Module (PowerSeries O) V']
namespace Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
theorem _root_.solution (f : V →ₗ[PowerSeries O] V') (γ : V →+ V) (γ' : V' →+ V')
    (hf : ∀ v, f (γ v) = γ' (f v)) (P : Polynomial O) (v : V) :
    f (polyAct P γ v) = polyAct P γ' (f v) := by
  have hit : ∀ (k : ℕ) (v : V), f ((⇑γ)^[k] v) = (⇑γ')^[k] (f v) := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih => intro v; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hf]
  unfold polyAct
  rw [Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, hit]
end Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
