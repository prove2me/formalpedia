-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.discr_ofIdealBasis
-- status  : ACCEPTED   (disprove)
-- author  : @HaZeLnU7
-- created : 2026-12-03T18:34:59.784314+00:00
-- url     : https://prove2.me/submissions/c4976492-e844-4644-9f7a-979a53bdebae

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

theorem finrank8 : Module.finrank ℚ K8 = 2 := by
  rw [(AdjoinRoot.powerBasis (Irreducible.ne_zero fact8.out)).finrank]
  simp [AdjoinRoot.powerBasis_dim]

theorem trace_root : Algebra.trace ℚ K8 (AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ))) = 0 := by
  have hne := Irreducible.ne_zero fact8.out
  have := PowerBasis.trace_gen_eq_nextCoeff_minpoly (AdjoinRoot.powerBasis hne)
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hne] at this
  erw [this]
  have hl : (X ^ 2 - C ((8:ℤ) : ℚ)).leadingCoeff = 1 := by
    apply Polynomial.Monic.leadingCoeff
    exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
  rw [hl]
  simp [Polynomial.nextCoeff]

theorem trace_const (q : ℚ) : Algebra.trace ℚ K8 (algebraMap ℚ K8 q) = 2 * q := by
  rw [Algebra.trace_algebraMap, finrank8]; simp

theorem discr_v : Algebra.discr ℚ ![(1 : K8), AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ)) / 2] = 8 := by
  set r := AdjoinRoot.root (X ^ 2 - C ((8:ℤ) : ℚ)) with hr
  have hrr : r / 2 * (r / 2) = algebraMap ℚ K8 2 := by
    have := root_sq; rw [← hr] at this
    calc r / 2 * (r / 2) = r ^ 2 * (1/4) := by ring
      _ = 8 * (1/4) := by rw [this]
      _ = algebraMap ℚ K8 2 := by
        rw [show (8:K8) = algebraMap ℚ K8 8 from (map_ofNat _ 8).symm,
          show (1/4:K8) = algebraMap ℚ K8 (1/4) by rw [map_div₀, map_one, map_ofNat], ← map_mul]
        norm_num
  have t1 : Algebra.trace ℚ K8 1 = 2 := by
    have := trace_const 1; simpa using this
  have t2 : Algebra.trace ℚ K8 (r / 2) = 0 := by
    rw [div_eq_mul_inv, show (2:K8)⁻¹ = algebraMap ℚ K8 (1/2) by simp, mul_comm,
      ← Algebra.smul_def, LinearMap.map_smul, hr, trace_root, smul_zero]
  have t3 : Algebra.trace ℚ K8 (r / 2 * (r / 2)) = 4 := by
    rw [hrr, trace_const]; norm_num
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, mul_one]
  rw [t1, t2, t3]; norm_num

end ClassNumberFormula.Aux

open ClassNumberFormula ClassNumberFormula.Aux in
theorem solution : ¬ (∀ (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    {I : Ideal (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))))} (e : Module.Basis (Fin 2) ℤ I),
    Algebra.discr ℚ (fun i => ((e i : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) =
      (Matrix.det (fun i j => ((b.repr (e j) i : ℤ) : ℚ))) ^ 2 * (quadDisc m : ℚ)) := by
  intro H
  have hrank : Module.finrank ℤ (𝓞 K8) = 2 := by
    rw [RingOfIntegers.rank, finrank8]
  let b0 : Module.Basis (Fin 2) ℤ (𝓞 K8) := Module.finBasisOfFinrankEq ℤ (𝓞 K8) hrank
  let E : (⊤ : Ideal (𝓞 K8)) ≃ₗ[ℤ] 𝓞 K8 :=
    (Submodule.topEquiv : (⊤ : Submodule (𝓞 K8) (𝓞 K8)) ≃ₗ[𝓞 K8] 𝓞 K8).restrictScalars ℤ
  let e : Module.Basis (Fin 2) ℤ (⊤ : Ideal (𝓞 K8)) := b0.map E.symm
  have he : ∀ i, ((e i : 𝓞 K8)) = b0 i := fun i => rfl
  have h := H 8 b0 e
  simp only [he, Module.Basis.repr_self] at h
  have hdet : Matrix.det (fun i j : Fin 2 => (((Finsupp.single j (1:ℤ)) i : ℤ) : ℚ)) = 1 := by
    rw [show (fun i j : Fin 2 => (((Finsupp.single j (1:ℤ)) i : ℤ) : ℚ)) = (1 : Matrix (Fin 2) (Fin 2) ℚ) from by
      ext i j; simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]]
    exact Matrix.det_one
  rw [hdet] at h
  have hq : (quadDisc 8 : ℚ) = 32 := by simp [quadDisc]
  rw [hq, one_pow, one_mul] at h
  -- the vector (1, r/2)
  set r := AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C ((8:ℤ) : ℚ)) with hrdef
  let s : 𝓞 K8 := ⟨r / 2, half_root_integral⟩
  let w : Fin 2 → 𝓞 K8 := ![1, s]
  let Pz : Matrix (Fin 2) (Fin 2) ℤ := fun i j => b0.repr (w j) i
  let P : Matrix (Fin 2) (Fin 2) ℚ := Pz.map (Int.castRingHom ℚ)
  have hv : Matrix.vecMul (fun i => ((b0 i : 𝓞 K8) : K8)) (P.map (algebraMap ℚ K8)) = ![(1 : K8), r / 2] := by
    funext j
    have hs := congrArg (fun z : 𝓞 K8 => (z : K8)) (b0.sum_repr (w j))
    simp only [map_sum, map_zsmul] at hs
    rw [Matrix.vecMul]
    simp only [dotProduct, Matrix.map_apply, P, Pz, Int.coe_castRingHom]
    have hw : ((w j : 𝓞 K8) : K8) = ![(1 : K8), r / 2] j := by
      fin_cases j <;> rfl
    rw [← hw, ← hs]
    apply Finset.sum_congr rfl
    intro i _
    simp only [zsmul_eq_mul]
    rw [mul_comm]; rfl
  have key := Algebra.discr_of_matrix_vecMul (A := ℚ) (fun i => ((b0 i : 𝓞 K8) : K8)) P
  rw [hv, discr_v] at key
  erw [h] at key
  have hP : P.det = ((Pz.det : ℤ) : ℚ) := by
    exact (RingHom.map_det (Int.castRingHom ℚ) Pz).symm
  rw [hP] at key
  have : (4 * (Pz.det ^ 2) : ℤ) = 1 := by
    have h4 : (4 : ℚ) * (Pz.det : ℚ) ^ 2 = 1 := by linarith
    have h5 : ((4 * Pz.det ^ 2 : ℤ) : ℚ) = 1 := by rw [Int.cast_mul, Int.cast_pow]; exact_mod_cast h4
    exact_mod_cast h5
  omega
