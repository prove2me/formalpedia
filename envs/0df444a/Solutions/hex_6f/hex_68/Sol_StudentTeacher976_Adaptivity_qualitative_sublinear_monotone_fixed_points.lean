-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.qualitative_sublinear_monotone_fixed_points
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T07:12:29.874468+00:00
-- url     : https://prove2.me/submissions/83cd3d61-8c8c-4cca-a4ba-8a2ddaf83e7a

import Theorems.hex_63.hex_4e.Thm_StudentTeacher976_Adaptivity_bounded_monotone_conversion_crossing
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false

section
set_option autoImplicit false
open Filter
open scoped Topology
namespace StudentTeacher976.Adaptivity.QualitativeSublinearFixedPoints

/-- Appendix A's crossing argument needs qualitative sublinearity for existence. -/
theorem exists_fixed_point (g : ℕ → ℕ) (hg : Monotone g)
    (hpos : ∀ m : ℕ, 0 < m → 1 ≤ g m)
    (hsub : Tendsto (fun m : ℕ => (g m : ℝ)/(m : ℝ)) atTop (𝓝 0))
    (n : ℕ) (hn : 0 < n) : ∃ k : ℕ, 0 < k ∧ k = g (n*k) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : ∀ᶠ m : ℕ in atTop, (g m : ℝ)/(m : ℝ) < 1/(n : ℝ) :=
    hsub.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1/(n : ℝ)))
  obtain ⟨M,hM⟩ := eventually_atTop.1 he
  let B := max 1 M
  have hB : 0 < B := by dsimp [B];omega
  have hnB : M ≤ n*B := by
    calc
      M ≤ B := le_max_right _ _
      _ = 1*B := by simp
      _ ≤ n*B := Nat.mul_le_mul_right B hn
  have hmR : 0 < ((n*B : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hB
  have hb := (div_lt_iff₀ hmR).mp (hM (n*B) hnB)
  have hid : 1/(n : ℝ)*((n*B : ℕ) : ℝ) = (B : ℝ) := by
    rw [Nat.cast_mul]
    field_simp [ne_of_gt hnR]
  rw [hid] at hb
  have hend : g (n*B) ≤ B := (show g (n*B) < B by exact_mod_cast hb).le
  obtain ⟨k,hk,_,hfix⟩ := bounded_monotone_conversion_crossing g hg n B (hpos n hn) hB hend
  exact ⟨k,hk,hfix⟩
end StudentTeacher976.Adaptivity.QualitativeSublinearFixedPoints
end

section
open Filter StudentTeacher976.Adaptivity
open scoped Topology
theorem solution (g : ℕ → ℕ) (hg : Monotone g)
    (hpos : ∀ m : ℕ, 0 < m → 1 ≤ g m)
    (hsub : Tendsto (fun m : ℕ => (g m : ℝ)/(m : ℝ)) atTop (𝓝 0))
    (n : ℕ) (hn : 0 < n) : ∃ k : ℕ, 0 < k ∧ k = g (n*k) := QualitativeSublinearFixedPoints.exists_fixed_point g hg hpos hsub n hn
end
