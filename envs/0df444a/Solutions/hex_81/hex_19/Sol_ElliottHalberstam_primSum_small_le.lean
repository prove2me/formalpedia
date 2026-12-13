-- Prove2me | solution 1 for ElliottHalberstam.primSum_small_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:21:06.426348+00:00
-- url     : https://prove2.me/submissions/832cbc87-3176-45d1-b51a-cf9fd198af66

import Mathlib
import Definitions.hex_d7.hex_b6.Def_EH_LargeModuli
import Definitions.hex_02.hex_0f.Def_EH_Conductor
import Theorems.hex_4f.hex_a1.Thm_ElliottHalberstam_norm_psiChar_le

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem EPsi_nonneg (x : ℝ) (q : ℕ) : 0 ≤ EPsi x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

end ElliottHalberstam
end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

open scoped Classical in
/-- There are at most `φ(q)` primitive characters mod `q`. -/
theorem card_primitive_le (q : ℕ) [NeZero q] :
    ((univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)).card ≤ q.totient := by
  have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [Nat.card_eq_fintype_card] at h
  rw [← h]
  exact card_le_univ _

/-- A primitive character to a modulus `q ≥ 2` is non-principal. -/
theorem ne_one_of_isPrimitive {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  rintro rfl
  rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hχ
  omega

end ElliottHalberstam
end

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    ((d.totient : ℝ))⁻¹ * primSum ⌊x⌋₊ d ≤ d * EPsi x d := by
  have : NeZero d := ⟨by omega⟩
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hE : 0 ≤ EPsi x d := EPsi_nonneg x d
  have h1 : primSum ⌊x⌋₊ d ≤ ∑ _χ : DirichletCharacter ℂ d with _χ.IsPrimitive,
      (d.totient : ℝ) * EPsi x d := by
    refine sum_le_sum fun χ hχ ↦ ?_
    exact norm_psiChar_le (ne_one_of_isPrimitive hd (mem_filter.1 hχ).2) x
  rw [sum_const, nsmul_eq_mul] at h1
  have hc : ((((univ : Finset (DirichletCharacter ℂ d)).filter (·.IsPrimitive)).card : ℕ) : ℝ)
      ≤ d.totient := by exact_mod_cast card_primitive_le d
  have hφd : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  calc ((d.totient : ℝ))⁻¹ * primSum ⌊x⌋₊ d
      ≤ ((d.totient : ℝ))⁻¹ * ((d.totient : ℝ) * ((d.totient : ℝ) * EPsi x d)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (d.totient : ℝ) * EPsi x d := by field_simp
    _ ≤ d * EPsi x d := mul_le_mul_of_nonneg_right hφd hE
