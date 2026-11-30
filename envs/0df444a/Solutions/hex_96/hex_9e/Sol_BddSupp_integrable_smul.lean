-- Prove2me | solution 1 for BddSupp.integrable_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:56:35.596574+00:00
-- url     : https://prove2.me/submissions/a755956e-389c-4735-8b31-d19dc4d8f6ff

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}
namespace BddSupp
theorem _root_.solution (hf : BddSupp f M ρ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℂ → E} {s : Set ℂ} (hsm : MeasurableSet s) (hgi : IntegrableOn g s)
    (hs : closedBall 0 ρ ⊆ s) : Integrable (fun η => f η • g η) := by
  have heq : (fun η => f η • g η) = fun η => f η • s.indicator g η := by
    funext η
    by_cases h : η ∈ s
    · simp [indicator_of_mem h]
    · have : ρ < ‖η‖ := by
        by_contra hc; exact h (hs (mem_closedBall_zero_iff.2 (not_lt.1 hc)))
      simp [hf.supp η this]
  rw [heq]
  exact (hgi.integrable_indicator hsm).bdd_smul M hf.meas
    (Eventually.of_forall fun x => by simpa using hf.bdd x)
end BddSupp
