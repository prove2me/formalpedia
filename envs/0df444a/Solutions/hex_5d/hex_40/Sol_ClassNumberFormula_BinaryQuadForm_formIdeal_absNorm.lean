-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.formIdeal_absNorm
-- status  : ACCEPTED   (disprove)
-- author  : @HaZeLnU7
-- created : 2026-12-03T18:30:58.576568+00:00
-- url     : https://prove2.me/submissions/0068d650-80db-46a6-9d99-a455ce307a5d

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace

namespace ClassNumberFormula.Aux

open Polynomial

theorem no_rat_sq8 (b : ℚ) : b ^ 2 ≠ 8 := by
  intro h
  have hirr : Irrational (Real.sqrt (8:ℕ)) := by
    rw [irrational_sqrt_natCast_iff]
    rintro ⟨k, hk⟩
    have : k ≤ 3 := by nlinarith
    interval_cases k <;> omega
  apply hirr
  refine ⟨|b|, ?_⟩
  have h' : ((8:ℕ):ℝ) = (b:ℝ) ^ 2 := by exact_mod_cast h.symm
  rw [h', Real.sqrt_sq_eq_abs]
  push_cast
  rfl

instance fact8 : Fact (Irreducible (X ^ 2 - C ((8:ℤ) : ℚ))) := ⟨by
  have := X_pow_sub_C_irreducible_of_prime (K := ℚ) Nat.prime_two (a := ((8:ℤ):ℚ))
    (fun b => by push_cast; exact no_rat_sq8 b)
  simpa using this⟩

abbrev K8 := AdjoinRoot (X ^ 2 - C ((8:ℤ) : ℚ))

theorem root_sq : (AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ))) ^ 2 = (8 : K8) := by
  have h := AdjoinRoot.mk_self (f := X ^ 2 - C ((8:ℤ) : ℚ))
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  rw [sub_eq_zero.mp h]
  simp

theorem half_root_integral : IsIntegral ℤ (AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ)) / 2 : K8) := by
  apply IsIntegral.of_pow (n := 2) two_pos
  have : (AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ)) / 2 : K8) ^ 2 = ((2 : ℤ) : K8) := by
    rw [div_pow, root_sq]; push_cast; norm_num
  rw [this]
  exact isIntegral_algebraMap

end ClassNumberFormula.Aux

open ClassNumberFormula ClassNumberFormula.Aux in
theorem solution : ¬ (∀ (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (f : BinaryQuadForm) (hf : f.disc = quadDisc m),
    (f.formIdeal m hf).absNorm = f.a.natAbs) := by
  intro H
  have hf : (⟨2, 0, -4⟩ : BinaryQuadForm).disc = quadDisc 8 := by
    simp [BinaryQuadForm.disc, quadDisc]
  have h := H 8 ⟨2, 0, -4⟩ hf
  set r := AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C ((8:ℤ) : ℚ)) with hrdef
  let s : 𝓞 K8 := ⟨r / 2, half_root_integral⟩
  have hbeta : (⟨2, 0, -4⟩ : BinaryQuadForm).betaSub 8 hf = 2 * s := by
    apply RingOfIntegers.ext
    show (⟨2, 0, -4⟩ : BinaryQuadForm).beta 8 = 2 * (r / 2)
    simp only [BinaryQuadForm.beta, quadSqrtD, r]
    norm_num
    exact (mul_div_cancel₀ _ two_ne_zero).symm
  have hI : (⟨2, 0, -4⟩ : BinaryQuadForm).formIdeal 8 hf = Ideal.span {(2 : 𝓞 K8)} := by
    unfold BinaryQuadForm.formIdeal
    rw [hbeta]
    apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · apply Ideal.span_mono
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      left; simp
  have hrank : Module.finrank ℤ (𝓞 K8) = 2 := by
    rw [RingOfIntegers.rank, (AdjoinRoot.powerBasis (Irreducible.ne_zero fact8.out)).finrank]
    simp [AdjoinRoot.powerBasis_dim]
  rw [hI, Ideal.absNorm_span_singleton] at h
  have h2 : (2 : 𝓞 K8) = algebraMap ℤ (𝓞 K8) 2 := by simp
  rw [h2, Algebra.norm_algebraMap, hrank] at h
  norm_num at h
