-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.formIdeal_basis
-- status  : ACCEPTED   (disprove)
-- author  : @HaZeLnU7
-- created : 2026-12-03T18:29:59.625676+00:00
-- url     : https://prove2.me/submissions/fd272181-a915-44bc-8da3-aef03cfbe247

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

/-- If `r/2 = x + y r` with integers `x`, `y`, contradiction. -/
theorem no_half (x y : ℤ) (h : (AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ)) / 2 : K8)
    = (x : K8) + (y : K8) * AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ))) : False := by
  set r := AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ)) with hrdef
  have hy : (1/2 - (y:ℚ) : ℚ) ≠ 0 := by
    intro h0
    have : (2 * y : ℚ) = 1 := by linarith
    have : (2 * y : ℤ) = 1 := by exact_mod_cast this
    omega
  have h2 : algebraMap ℚ K8 (1/2 - (y:ℚ)) * r = algebraMap ℚ K8 (x:ℚ) := by
    simp only [map_sub, map_div₀, map_one, map_ofNat, map_intCast]
    linear_combination h
  have hne : algebraMap ℚ K8 (1/2 - (y:ℚ)) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap ℚ K8).injective]; exact hy
  have hr : r = algebraMap ℚ K8 ((x:ℚ) / (1/2 - (y:ℚ))) := by
    rw [map_div₀, ← h2, mul_div_cancel_left₀ _ hne]
  have h8 := root_sq
  rw [← hrdef, hr, ← map_pow] at h8
  have : (((x:ℚ) / (1/2 - (y:ℚ))) ^ 2 : ℚ) = 8 := by
    apply (algebraMap ℚ K8).injective
    rw [h8]; simp
  exact no_rat_sq8 _ this

end ClassNumberFormula.Aux

open ClassNumberFormula ClassNumberFormula.Aux in
theorem solution : ¬ (∀ (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (f : BinaryQuadForm) (hf : f.disc = quadDisc m),
    ∃ e : Module.Basis (Fin 2) ℤ (f.formIdeal m hf),
      ((e 0 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = (f.a : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) ∧ ((e 1 : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = f.beta m) := by
  intro H
  have hf : (⟨1, 0, -8⟩ : BinaryQuadForm).disc = quadDisc 8 := by
    simp [BinaryQuadForm.disc, quadDisc]
  obtain ⟨e, he0, he1⟩ := H 8 ⟨1, 0, -8⟩ hf
  set r := AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C ((8:ℤ) : ℚ)) with hrdef
  let s : 𝓞 K8 := ⟨r / 2, half_root_integral⟩
  have hs : s ∈ (⟨1, 0, -8⟩ : BinaryQuadForm).formIdeal 8 hf := by
    have h1 : ((1:ℤ) : 𝓞 K8) ∈ (⟨1, 0, -8⟩ : BinaryQuadForm).formIdeal 8 hf :=
      Ideal.subset_span (Set.mem_insert _ _)
    have := Ideal.mul_mem_left _ s h1
    simpa using this
  have hsum := e.sum_repr ⟨s, hs⟩
  set c0 := e.repr ⟨s, hs⟩ 0
  set c1 := e.repr ⟨s, hs⟩ 1
  have h𝓞 : s = (c0 : 𝓞 K8) * (e 0 : 𝓞 K8) + (c1 : 𝓞 K8) * (e 1 : 𝓞 K8) := by
    have := congrArg Subtype.val hsum
    rw [Fin.sum_univ_two] at this
    simp only [Submodule.coe_add] at this
    rw [← this, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, zsmul_eq_mul, zsmul_eq_mul]
  have hK := congrArg (fun z : 𝓞 K8 => (z : K8)) h𝓞
  simp only [map_add, map_mul, map_intCast] at hK
  have he0' : algebraMap (𝓞 K8) K8 (e 0 : 𝓞 K8) = 1 := by simpa using he0
  have hbeta : (⟨1, 0, -8⟩ : BinaryQuadForm).beta 8 = r := by
    simp only [BinaryQuadForm.beta, quadSqrtD, r]
    norm_num
  have he1' : algebraMap (𝓞 K8) K8 (e 1 : 𝓞 K8) = r := by rw [← hbeta]; exact he1
  apply no_half c0 c1
  have : ((s : 𝓞 K8) : K8) = r / 2 := rfl
  rw [← this, hK, he0', he1', mul_one]
