-- Prove2me | solution 1 for ElliottHalberstam.offDiagonal_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:24:21.526714+00:00
-- url     : https://prove2.me/submissions/10fbe306-3855-48fd-807e-3f98293ca468

import Mathlib
import Definitions.hex_d4.hex_7c.Def_EH_CharacterOffDiagonal

section
open Finset ArithmeticFunction
open scoped Classical

namespace ElliottHalberstam

theorem characterDiagonal_nonneg (x : ℝ) (D q : ℕ) : 0 ≤ characterDiagonal x D q := by
  unfold characterDiagonal
  split
  · exact le_rfl
  · exact sum_nonneg fun _ _ ↦ sq_nonneg _

end ElliottHalberstam
end

section
open Finset
open scoped Classical

namespace ElliottHalberstam

theorem norm_sum_sq_split {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ S, f i‖ ^ 2 = (∑ i ∈ S, ‖f i‖ ^ 2) + crossTerms S f := by
  have he : ((‖∑ i ∈ S, f i‖ ^ 2 : ℝ) : ℂ) =
      ((∑ i ∈ S, ‖f i‖ ^ 2 : ℝ) : ℂ) +
        ∑ i ∈ S, ∑ j ∈ S.erase i, f i * (starRingEnd ℂ) (f j) := by
    push_cast
    simp_rw [← Complex.mul_conj', map_sum, sum_mul_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    exact (add_sum_erase S (fun j ↦ f i * (starRingEnd ℂ) (f j)) hi).symm
  simpa only [Complex.ofReal_re, Complex.add_re, crossTerms] using congrArg Complex.re he

theorem largeConductorWave_sq (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    ‖largeConductorWave x D a‖ ^ 2 = characterDiagonal x D q + characterCross x D a := by
  rw [largeConductorWave, norm_sum_sq_split, characterDiagonal, dif_neg (NeZero.ne q)]
  unfold characterCross
  simp only [norm_mul, RCLike.norm_conj, DirichletCharacter.unit_norm_eq_one, one_mul]

end ElliottHalberstam
end

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] :
    EOff x D q ≤ ELarge x D q ∧ ELarge x D q ≤ EOff x D q + diagonalRoot x D q := by
  let F := fun a : (ZMod q)ˣ ↦ ‖largeConductorWave x D a‖ / (q.totient : ℝ)
  let G := fun a : (ZMod q)ˣ ↦ √(max 0 (characterCross x D a)) / (q.totient : ℝ)
  have he : ELarge x D q = ⨆ a, F a := by rw [ELarge, dif_neg (NeZero.ne q)]
  have hg : EOff x D q = ⨆ a, G a := by rw [EOff, dif_neg (NeZero.ne q)]
  have hd := characterDiagonal_nonneg x D q
  rw [he, hg]
  constructor
  · refine ciSup_le fun a ↦ le_trans ?_ (le_ciSup (Set.finite_range F).bddAbove a)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    apply (Real.sqrt_le_left (norm_nonneg _)).mpr
    exact max_le (sq_nonneg _) (by rw [largeConductorWave_sq]; exact le_add_of_nonneg_left hd)
  · refine ciSup_le fun a ↦ le_trans ?_ (add_le_add (le_ciSup (Set.finite_range G).bddAbove a) le_rfl)
    unfold G F diagonalRoot
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [largeConductorWave_sq, add_sq, Real.sq_sqrt (le_max_left _ _), Real.sq_sqrt hd]
    linarith only [le_max_right (0 : ℝ) (characterCross x D a),
      show 0 ≤ 2 * √(max 0 (characterCross x D a)) * √(characterDiagonal x D q) by positivity]
