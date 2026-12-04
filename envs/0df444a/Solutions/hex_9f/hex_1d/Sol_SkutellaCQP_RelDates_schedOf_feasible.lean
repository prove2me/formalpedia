-- Prove2me | solution 1 for SkutellaCQP.RelDates.schedOf_feasible
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T11:02:32.713203+00:00
-- url     : https://prove2.me/submissions/c523fd72-6fe4-4607-b6b6-787a28cddbdf

import Mathlib
import Definitions.hex_5f.hex_b8.Def_SkutellaCQP_RelDates_Setting
import Theorems.hex_dd.hex_60.Thm_SkutellaCQP_RelDates_two_approximation_core
namespace SkutellaCQP.RelDates

open Finset

/-- p. 16: the schedule built from a feasible slot assignment is a feasible schedule, and its
completion times are given by (17). -/
theorem _root_.solution {m n : ℕ} (p : Fin m → Fin n → ℝ) (w : Fin n → ℝ) (r : Fin m → Fin n → ℝ)
    (hp : ∀ i j, 0 < p i j) (hw : ∀ j, 0 ≤ w j) (hr : ∀ i j, 0 ≤ r i j)
    (τ : Fin n → Fin m × Fin n) (hτ : SlotFeasible r τ) :
    SFeasible p r (schedOf p w r τ) ∧ ∀ j, compl p (schedOf p w r τ) j = Cslot p w r τ j := by
  first
  | exact ⟨(((((SkutellaCQP.RelDates.two_approximation_core p w r (fun i j => (hp i j)) (fun j => (hw j)) (fun i j => (hr i j)))).1 τ) hτ)).1, (fun j => ((((((SkutellaCQP.RelDates.two_approximation_core p w r (fun i j => (hp i j)) (fun j => (hw j)) (fun i j => (hr i j)))).1 τ) hτ)).2 j))⟩
  | (intros; exact ⟨(((((SkutellaCQP.RelDates.two_approximation_core p w r (fun i j => (hp i j)) (fun j => (hw j)) (fun i j => (hr i j)))).1 τ) hτ)).1, (fun j => ((((((SkutellaCQP.RelDates.two_approximation_core p w r (fun i j => (hp i j)) (fun j => (hw j)) (fun i j => (hr i j)))).1 τ) hτ)).2 j))⟩)
  | (apply SkutellaCQP.RelDates.two_approximation_core <;> first | assumption | infer_instance)

end SkutellaCQP.RelDates
