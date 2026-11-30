-- Prove2me | solution 1 for PaperI.Split.Mcov_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:59:20.198819+00:00
-- url     : https://prove2.me/submissions/78d58ae9-00b0-4a6d-8a54-e4cc83d7904e

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_5a.hex_02.Thm_PaperI_Split_residualCover_one
public import Theorems.hex_6d.hex_c0.Thm_PaperI_Split_profile_convex_combo
public import Theorems.hex_39.hex_49.Thm_PaperI_Split_McovObj_concave
public import Theorems.hex_89.hex_17.Thm_PaperI_Split_pure_profile_ge
public import Theorems.hex_3e.hex_7d.Thm_PaperI_Split_q0_branch

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution :
    ((Rq (G.p : ℚ) (G.q : ℚ) : ℚ) : ℝ) - (G.p : ℝ) / 2 ≤ G.Mcov := by
  rcases Nat.eq_zero_or_pos G.q with hq0 | hqpos
  · have hqQ : (G.q : ℚ) = 0 := by exact_mod_cast hq0
    rw [hqQ]; exact q0_branch G hq0
  · obtain ⟨hsum, hcombo⟩ := profile_convex_combo G hqpos
    set lam : Finset (Fin G.p) → ℝ := fun S => (nS G S : ℝ) / (G.q : ℝ) with hlamdef
    -- objective convex combination: 1 − κ = Σ_S λ_S (1 − κ^S)
    have hc : ∀ e, (1 - kappa G e) = ∑ S ∈ Profiles G, lam S * (1 - kappaS G S e) := by
      intro e
      have hcomboe := hcombo e
      rw [show (∑ S ∈ Profiles G, lam S * (1 - kappaS G S e))
            = (∑ S ∈ Profiles G, lam S) - (∑ S ∈ Profiles G, lam S * kappaS G S e) from by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun S _ => by ring)]
      rw [hsum, ← hcomboe]
    -- concavity ⇒ Σ λ_S M(1−κ^S) ≤ M(1−κ) = Mcov
    have hconc := McovObj_concave G (Profiles G) lam (fun S e => 1 - kappaS G S e)
      (fun e => 1 - kappa G e) ⟨_, residualCover_one G⟩ (fun S _ => by positivity) hc
    -- each pure profile ≥ R − p/2, weighted by λ (Σλ = 1) ⇒ average ≥ R − p/2
    have hlow : ((Rq (G.p : ℚ) (G.q : ℚ) : ℚ) : ℝ) - (G.p : ℝ) / 2
        ≤ ∑ S ∈ Profiles G, lam S * McovObj G (fun e => 1 - kappaS G S e) := by
      have hRsum : ((Rq (G.p : ℚ) (G.q : ℚ) : ℚ) : ℝ) - (G.p : ℝ) / 2
          = ∑ S ∈ Profiles G, lam S * (((Rq (G.p : ℚ) (G.q : ℚ) : ℚ) : ℝ) - (G.p : ℝ) / 2) := by
        rw [← Finset.sum_mul, hsum, one_mul]
      rw [hRsum]
      exact Finset.sum_le_sum
        (fun S hS => mul_le_mul_of_nonneg_left (pure_profile_ge G S hS) (by positivity))
    calc ((Rq (G.p : ℚ) (G.q : ℚ) : ℚ) : ℝ) - (G.p : ℝ) / 2
        ≤ ∑ S ∈ Profiles G, lam S * McovObj G (fun e => 1 - kappaS G S e) := hlow
      _ ≤ McovObj G (fun e => 1 - kappa G e) := hconc
      _ = G.Mcov := rfl
end PaperI.Split
