-- Prove2me | solution 1 for EfronSteinApp.sq_diff_flipped_eq_sq_ZPlus_ZMinus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:13:24.854136+00:00
-- url     : https://prove2.me/submissions/28dfc7fc-c727-47f1-8aeb-afb4084eeb9c

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Theorems.hex_68.hex_e8.Thm_EfronSteinApp_Z_minus_condExp_eps_pos
import Theorems.hex_df.hex_3d.Thm_EfronSteinApp_Z_minus_condExp_eps_neg

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
open RademacherApprox
variable {Ω : Type*} {n : ℕ}
namespace EfronSteinApp
theorem _root_.solution (f : ℝ → ℝ) (ε : ℕ → Ω → ℝ) (i : Fin n)
    (ω : Ω) (hε : ε i ω = 1 ∨ ε i ω = -1) :
    (f (rademacherSum ε n ω) - f (rademacherSumFlipped ε i ω))^2 =
    (ZPlus f ε i ω - ZMinus f ε i ω)^2 := by
  rcases hε with h | h
  · -- εᵢ = +1: Z = Z⁺, Z^{(i)} = Z⁻
    rw [Z_minus_condExp_eps_pos f ε i ω h]
    have : f (rademacherSumFlipped ε i ω) = ZMinus f ε i ω := by
      unfold ZMinus rademacherSumFlipped rademacherSum
      congr 1
      have herase : (Finset.univ.erase i).sum (fun j : Fin n => ε j ω) + ε i ω =
                    (Finset.univ : Finset (Fin n)).sum (fun j => ε j ω) :=
        Finset.sum_erase_add Finset.univ (fun j : Fin n => ε j ω) (Finset.mem_univ i)
      have hsum : ∑ j : Fin n, ε j ω = ∑ j ∈ Finset.univ.erase i, ε j ω + ε i ω := herase.symm
      simp only [h] at hsum ⊢
      -- Goal: (√n)⁻¹ * (s + 1) - 2/√n = (√n)⁻¹ * (-1 + s)  where s = ∑_{j≠i} ε_j
      have hsumFin : ∑ j : Fin n, ε (↑j) ω = ∑ j ∈ Finset.univ.erase i, ε (↑j) ω + 1 := hsum
      calc (√↑n)⁻¹ * ∑ j : Fin n, ε (↑j) ω - 2 * 1 / √↑n
          = (√↑n)⁻¹ * (∑ j ∈ Finset.univ.erase i, ε (↑j) ω + 1) - 2 / √↑n := by rw [hsumFin]; ring
        _ = (√↑n)⁻¹ * (-1 + ∑ j ∈ Finset.univ.erase i, ε (↑j) ω) := by ring
    rw [this]
  · -- εᵢ = -1: Z = Z⁻, Z^{(i)} = Z⁺
    rw [Z_minus_condExp_eps_neg f ε i ω h]
    have : f (rademacherSumFlipped ε i ω) = ZPlus f ε i ω := by
      unfold ZPlus rademacherSumFlipped rademacherSum
      congr 1
      have herase : (Finset.univ.erase i).sum (fun j : Fin n => ε j ω) + ε i ω =
                    (Finset.univ : Finset (Fin n)).sum (fun j => ε j ω) :=
        Finset.sum_erase_add Finset.univ (fun j : Fin n => ε j ω) (Finset.mem_univ i)
      have hsum : ∑ j : Fin n, ε j ω = ∑ j ∈ Finset.univ.erase i, ε j ω + ε i ω := herase.symm
      simp only [h] at hsum ⊢
      -- Goal: (√n)⁻¹ * (s - 1) + 2/√n = (√n)⁻¹ * (1 + s)  where s = ∑_{j≠i} ε_j
      have hsumFin : ∑ j : Fin n, ε (↑j) ω = ∑ j ∈ Finset.univ.erase i, ε (↑j) ω + -1 := hsum
      calc (√↑n)⁻¹ * ∑ j : Fin n, ε (↑j) ω - 2 * -1 / √↑n
          = (√↑n)⁻¹ * (∑ j ∈ Finset.univ.erase i, ε (↑j) ω + -1) + 2 / √↑n := by rw [hsumFin]; ring
        _ = (√↑n)⁻¹ * (1 + ∑ j ∈ Finset.univ.erase i, ε (↑j) ω) := by ring
    rw [this]
    ring
end EfronSteinApp
