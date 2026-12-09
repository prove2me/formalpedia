-- Prove2me | solution 1 for RamanujanPetersson.CoreB.charpoly_frobenius_tateModule_Pic0_eq_Lpoly
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:16:39.65868+00:00
-- url     : https://prove2.me/submissions/60b6ce69-fd63-4038-902d-b5643569082c

import Mathlib
import Definitions.hex_ac.hex_6d.Def_RPLib_F2_066
set_option autoImplicit false

open scoped Polynomial
open RamanujanPetersson.Places RamanujanPetersson.RR RamanujanPetersson.CoreA

theorem solution
    (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
    (F : Type) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
    [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
    [Algebra.IsSeparable (RatFunc Fq) F]
    (Ω : Type) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω] [IsAlgClosed Ω]
    (hk : constField Fq F = ⊥) :
    ∃ (P : ℤ[X]) (ω : Multiset ℂ), P.Monic ∧ Multiset.card ω = 2 * genusF Fq F ∧
      P.map (Int.castRingHom ℂ) = (ω.map fun w => Polynomial.X - Polynomial.C w).prod ∧
      (∀ m : ℕ, 1 ≤ m →
        (numPoints Fq F m : ℂ) = 1 + (Fintype.card Fq : ℂ) ^ m - (ω.map (· ^ m)).sum) ∧
      ∀ (l : ℕ) [Fact l.Prime], ¬ l ∣ Fintype.card Fq →
        (∀ y : Aℓ Ω hk l, ∃ z, l • z = y) ∧
        (∃ (k0 : ℕ) (hdiv : ∀ y : (smulHom (Aℓ Ω hk l) (l ^ k0)).range, ∃ z, l • z = y)
          (b1 : Fin (2 * genusF Fq F) → (smulHom (Aℓ Ω hk l) (l ^ k0)).range) (hb1 : ∀ i, l • b1 i = 0)
          (M : Matrix (Fin (2 * genusF Fq F)) (Fin (2 * genusF Fq F)) ℤ_[l]),
          (∀ N, Function.Injective (tateMap hdiv b1 hb1 N) ∧
            ∀ x : (smulHom (Aℓ Ω hk l) (l ^ k0)).range, l ^ N • x = 0 → ∃ cb, tateMap hdiv b1 hb1 N cb = x) ∧
          IsTateMat hdiv b1 hb1 (endD (piA Ω hk l) (l ^ k0)) M) ∧
        ∀ (k0 : ℕ) (hdiv : ∀ y : (smulHom (Aℓ Ω hk l) (l ^ k0)).range, ∃ z, l • z = y)
          (b1 : Fin (2 * genusF Fq F) → (smulHom (Aℓ Ω hk l) (l ^ k0)).range) (hb1 : ∀ i, l • b1 i = 0)
          (M : Matrix (Fin (2 * genusF Fq F)) (Fin (2 * genusF Fq F)) ℤ_[l]),
          (∀ N, Function.Injective (tateMap hdiv b1 hb1 N)) →
          IsTateMat hdiv b1 hb1 (endD (piA Ω hk l) (l ^ k0)) M →
          M.charpoly = P.map (Int.castRingHom ℤ_[l]) ∧
          ∀ m : ℕ, 1 ≤ m →
            ((numPoints Fq F m : ℕ) : ℤ_[l]) = 1 + (Fintype.card Fq : ℤ_[l]) ^ m - Matrix.trace (M ^ m) := by
  obtain ⟨c, hcard, -, -, hNm, -, -, -, P0, hP0m, hP0c⟩ := RamanujanPetersson.CP4a.zeta_RH_FE hk
  refine ⟨P0, c, hP0m, hcard, hP0c, hNm, ?_⟩
  intro l _ hlq
  refine ⟨RamanujanPetersson.CoreB.divisible_Aℓ Fq F Ω hk l hlq, ?_, ?_⟩
  · obtain ⟨k0, hdiv, b1, hb1, M, hT, hM, -⟩ := tate_module_Pic (Ω := Ω) hk l hlq
    exact ⟨k0, hdiv, b1, hb1, M, hT, hM⟩
  · intro k0 hdiv b1 hb1 M hinj hM
    obtain ⟨gD, ⟨D⟩⟩ := RamanujanPetersson.CoreB.exists_degreeData Fq F Ω hk
    obtain ⟨hg, hz⟩ := RamanujanPetersson.CoreB.zeta_link Fq F Ω hk D
    obtain ⟨P1, hP1c, hP1⟩ := hz c hcard.le hNm
    have hP : P1 = P0 :=
      Polynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℂ)) (hP1c.trans hP0c.symm)
    rw [hP] at hP1
    have hp : (ringChar Fq).Prime := CharP.char_is_prime Fq (ringChar Fq)
    have hpl : ringChar Fq ≠ l := fun h =>
      RamanujanPetersson.CoreB.not_ringChar_dvd Fq l hlq (by rw [h])
    have key := RamanujanPetersson.CoreB.charpoly_eq_of_deg_ne D hp hpl hP1 (Matrix.toLin' M)
      fun Q hQ hd => by
        rw [RamanujanPetersson.CoreB.aeval_toLin', LinearMap.det_toLin']
        exact RamanujanPetersson.CoreB.norm_deg_eq_norm_det Fq F Ω hk l k0 hlq hdiv b1 hb1 M hinj hM D
          (by rw [hg]) Q hQ hd
    rw [Matrix.charpoly_toLin'] at key
    refine ⟨key, fun m hm => ?_⟩
    have htr : ∃ s : ℕ → ℤ, ∀ k : ℕ, Matrix.trace (M ^ (k + 1)) = (s k : ℤ_[l]) ∧
        (c.map (· ^ (k + 1))).sum = (s k : ℂ) := by
      have hdeg : P0.natDegree = Multiset.card c := by
        have := congrArg Polynomial.natDegree hP0c
        rwa [hP0m.natDegree_map, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card] at this
      have hL0 : (P0.reflect (Multiset.card c)).coeff 0 = 1 := by
        rw [Polynomial.coeff_reflect, Polynomial.revAt_zero, ← hdeg]
        exact hP0m
      have hLM : M.charpolyRev = (P0.reflect (Multiset.card c)).map (Int.castRingHom ℤ_[l]) := by
        rw [← Matrix.reverse_charpoly, key, Polynomial.reverse, hP0m.natDegree_map, hdeg,
          Polynomial.reflect_map]
      have hLc : (P0.reflect (Multiset.card c)).map (Int.castRingHom ℂ) =
          (c.map fun r => 1 - Polynomial.C r * Polynomial.X).prod := by
        rw [← Polynomial.reflect_map, hP0c, RamanujanPetersson.CP4a.reflect_prod_X_sub_C]
      exact RamanujanPetersson.CP4a.exists_trace_pow_eq_sum_pow M _ c hL0 hLM hLc
    obtain ⟨s, hs⟩ := htr
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [(hs k).1]
    have h := hNm (k + 1) (by omega)
    rw [(hs k).2] at h
    have hz' : (numPoints Fq F (k + 1) : ℤ) = 1 + (Fintype.card Fq : ℤ) ^ (k + 1) - s k := by
      exact_mod_cast h
    have h2 := congrArg (Int.cast : ℤ → ℤ_[l]) hz'
    push_cast at h2
    exact h2
