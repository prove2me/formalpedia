-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.qualitative_least_monotone_size_conversion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T07:16:45.823143+00:00
-- url     : https://prove2.me/submissions/84e79e64-6aef-47af-b878-7e251a4e9042

import Theorems.hex_6f.hex_68.Thm_StudentTeacher976_Adaptivity_qualitative_sublinear_monotone_fixed_points
import Theorems.hex_63.hex_4e.Thm_StudentTeacher976_Adaptivity_bounded_monotone_conversion_crossing

set_option autoImplicit false

section
set_option autoImplicit false
open Filter
open scoped Topology
namespace StudentTeacher976.Adaptivity.QualitativeMonotoneSizeConversion

/-- The least exact size choice preserves order without an effective sublinear rate. -/
theorem conversion (g : ℕ → ℕ) (hg : Monotone g)
    (hpos : ∀ m : ℕ, 0 < m → 1 ≤ g m)
    (hsub : Tendsto (fun m : ℕ => (g m : ℝ)/(m : ℝ)) atTop (𝓝 0)) :
    ∃ p : ℕ → ℕ, p 0 = 1 ∧ (∀ n, 1 ≤ p n) ∧ Monotone p ∧
      StrictMono (fun n => n*p n) ∧
      (∀ n : ℕ, 0 < n → g n ≤ p n ∧ p n = g (n*p n) ∧
        ∀ k : ℕ, 0 < k → k = g (n*k) → p n ≤ k) ∧
      ((∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K ≤ g n) →
        ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K ≤ p n) := by
  classical
  have hex : ∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧ k = g (n*k) :=
    fun n hn => qualitative_sublinear_monotone_fixed_points g hg hpos hsub n hn
  let p : ℕ → ℕ := fun n => if hn : 0 < n then Nat.find (hex n hn) else 1
  have h0 : p 0 = 1 := by simp [p]
  have hp : ∀ n : ℕ, 1 ≤ p n := by
    intro n
    by_cases hn : 0 < n
    · simpa only [p, dif_pos hn, Nat.succ_le_iff] using (Nat.find_spec (hex n hn)).1
    · simp only [p, dif_neg hn, le_refl]
  have hf : ∀ n : ℕ, 0 < n → p n = g (n*p n) := by
    intro n hn
    simpa only [p,dif_pos hn] using (Nat.find_spec (hex n hn)).2
  have hmin : ∀ n : ℕ, 0 < n → ∀ k : ℕ, 0 < k → k = g (n*k) → p n ≤ k := by
    intro n hn k hk hfix
    simpa only [p,dif_pos hn] using Nat.find_min' (hex n hn) ⟨hk,hfix⟩
  have hm : Monotone p := by
    intro n s hns
    by_cases hn : n = 0
    · subst n
      rw [h0]
      exact hp s
    · have hn : 0 < n := by omega
      have hs : 0 < s := by omega
      have hend : g (n*p s) ≤ p s := by
        calc
          g (n*p s) ≤ g (s*p s) := hg (Nat.mul_le_mul_right (p s) hns)
          _ = p s := (hf s hs).symm
      obtain ⟨j,hj,hjb,hje⟩ := bounded_monotone_conversion_crossing g hg n (p s)
        (hpos n hn) (by have := hp s;omega) hend
      exact (hmin n hn j hj hje).trans hjb
  have hdom : ∀ n : ℕ, 0 < n → g n ≤ p n := by
    intro n hn
    rw [hf n hn]
    exact hg (by simpa using Nat.mul_le_mul_left n (hp n))
  refine ⟨p,h0,hp,hm,?_,fun n hn => ⟨hdom n hn,hf n hn,hmin n hn⟩,?_⟩
  · intro n s hns
    exact (Nat.mul_le_mul_left n (hm hns.le)).trans_lt
      (Nat.mul_lt_mul_of_pos_right hns (by have := hp s;omega))
  · intro hgrow K
    obtain ⟨N,hN⟩ := hgrow K
    refine ⟨max 1 N,?_⟩
    intro n hn
    exact (hN n ((le_max_right _ _).trans hn)).trans (hdom n (by omega))
end StudentTeacher976.Adaptivity.QualitativeMonotoneSizeConversion
end

section
open Filter StudentTeacher976.Adaptivity
open scoped Topology
theorem solution (g : ℕ → ℕ) (hg : Monotone g)
    (hpos : ∀ m : ℕ, 0 < m → 1 ≤ g m)
    (hsub : Tendsto (fun m : ℕ => (g m : ℝ)/(m : ℝ)) atTop (𝓝 0)) :
    ∃ p : ℕ → ℕ, p 0 = 1 ∧ (∀ n, 1 ≤ p n) ∧ Monotone p ∧
      StrictMono (fun n => n*p n) ∧
      (∀ n : ℕ, 0 < n → g n ≤ p n ∧ p n = g (n*p n) ∧
        ∀ k : ℕ, 0 < k → k = g (n*k) → p n ≤ k) ∧
      ((∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K ≤ g n) →
        ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K ≤ p n) := QualitativeMonotoneSizeConversion.conversion g hg hpos hsub
end
