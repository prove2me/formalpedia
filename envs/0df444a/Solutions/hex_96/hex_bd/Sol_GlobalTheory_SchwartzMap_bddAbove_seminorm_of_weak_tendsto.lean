-- Prove2me | solution 1 for GlobalTheory.SchwartzMap.bddAbove_seminorm_of_weak_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:48:06.222935+00:00
-- url     : https://prove2.me/submissions/c40863d5-894a-4064-bb00-4de2593a629e

import Mathlib
import Definitions.hex_a8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeaklyConvergentSchwartzBounded
import Theorems.hex_2a.hex_60.Thm_GlobalTheory_WeakBddSchwartz_pair_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
open GlobalTheory.WeakBddSchwartz
namespace GlobalTheory
namespace SchwartzMap
theorem _root_.solution :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (f : ℕ → SchwartzMap V ℂ) (f₀ : SchwartzMap V ℂ),
      (∀ T : SchwartzMap V ℂ →L[ℂ] ℂ, Tendsto (fun j => T (f j)) atTop (𝓝 (T f₀))) →
      ∀ k n : ℕ, BddAbove (Set.range fun j => SchwartzMap.seminorm ℂ k n (f j)) := by
  intro V _ _ _ f f₀ hf k n
  classical
  let A : ℕ → lp (fun _ : V × (Fin n → V) => ℂ) 1 →L[ℂ] ℂ :=
    fun j => pair (lam k n (f j)) _ (lam_bound k n (f j))
  have hpt : ∀ c, ∃ C, ∀ j, ‖A j c‖ ≤ C := by
    intro c
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (Metric.isBounded_range_of_tendsto _ (hf (testCLM k n c)))
    exact ⟨C, fun j => hC _ ⟨j, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨max C 0, ?_⟩
  rintro _ ⟨j, rfl⟩
  refine _root_.SchwartzMap.seminorm_le_bound ℂ k n (f j) (le_max_right _ _) (fun x => ?_)
  set B := max C 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  have hl : ∀ m : Fin n → V, ‖lam k n (f j) (x, m)‖ ≤ B := by
    intro m
    have h1 := (A j).le_opNorm (lp.single 1 (x, m) 1)
    rw [show A j (lp.single 1 (x, m) 1) = lam k n (f j) (x, m) from pair_single _ _ _ _,
      lp.norm_single (by norm_num), norm_one, mul_one] at h1
    exact h1.trans ((hC j).trans (le_max_left _ _))
  by_cases hx : ‖x‖ ^ k = 0
  · rw [hx, zero_mul]; exact hB0
  have hxpos : 0 < ‖x‖ ^ k := lt_of_le_of_ne (by positivity) (Ne.symm hx)
  rw [← le_div_iff₀' hxpos]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) (fun m => ?_)
  by_cases hp : ∏ i, ‖m i‖ = 0
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 hp
    rw [(iteratedFDeriv ℝ n (f j) x).map_coord_zero i (norm_eq_zero.1 hi)]
    simp [hp]
  have hppos : 0 < ∏ i, ‖m i‖ := lt_of_le_of_ne (by positivity) (Ne.symm hp)
  have h := hl m
  simp only [lam, norm_mul, Complex.norm_real] at h
  rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hppos] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hxpos]
  linarith [mul_comm (‖x‖ ^ k) ‖iteratedFDeriv ℝ n (f j) x m‖]
end SchwartzMap
end GlobalTheory
