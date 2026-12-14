-- Prove2me | solution 1 for FourCubes.Minimum.progression_avoids_of_fresh_residues
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:00:01.028455+00:00
-- url     : https://prove2.me/submissions/3626b74f-81b7-4435-ba78-1b2c1d2f8d0d

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue
import Theorems.hex_0a.hex_83.Thm_FourCubes_Minimum_no_fixed_prime_on_affine_progression

set_option autoImplicit false


section


namespace FourCubes.Minimum

open MvPolynomial

private theorem eval_modEq_of_point_modEq {σ : Type*} (P : MvPolynomial σ ℤ)
    (n : ℕ) {a b : σ → ℤ} (h : ∀ i, a i ≡ b i [ZMOD (n : ℤ)]) :
    P.eval a ≡ P.eval b [ZMOD (n : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  let f := Int.castRingHom (ZMod n)
  have he (u : σ → ℤ) : ((P.eval u : ℤ) : ZMod n) =
      P.eval₂ f (fun i => (u i : ZMod n)) := by
    exact MvPolynomial.eval₂_comp (Int.castRingHom (ZMod n)) u P
  have hp : (fun i => (a i : ZMod n)) = fun i => (b i : ZMod n) :=
    funext (fun i => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h i))
  rw [he, he, hp]

private theorem adjoining_fresh_residue {σ : Type*} (M p : ℕ) (hp : p.Prime)
    (hfresh : ¬ p ∣ M) (r a : σ → ℤ) :
    ∃ r' : σ → ℤ, (∀ i, r' i ≡ r i [ZMOD (M : ℤ)]) ∧
      ∀ i, r' i ≡ a i [ZMOD (p : ℤ)] := by
  letI : Fact p.Prime := ⟨hp⟩
  let z (i : σ) : ZMod p := ((a i : ZMod p) - (r i : ZMod p)) / (M : ZMod p)
  let t (i : σ) : ℤ := (z i).val
  have hm : (M : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hfresh
  have ht (i : σ) : (t i : ZMod p) = z i := by
    simp only [t, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨fun i => r i + (M : ℤ)*t i, ?_, ?_⟩
  · intro i
    exact (Int.modEq_iff_add_fac.mpr ⟨t i,rfl⟩).symm
  · intro i
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ht, mul_comm (M : ZMod p)]
    simp [z, div_mul_cancel₀ _ hm]

/-- Fresh prime exclusions can be imposed successively without losing
the local witnesses for primitivity on the resulting progression. -/
theorem _root_.solution {σ ι κ : Type*}
    (branches : Finset ι) (H : κ → MvPolynomial σ ℤ) (Bad : ι → (σ → ℤ) → Prop)
    (base r₀ : σ → ℤ) (N : ℕ) (hN : N ≠ 0)
    (hbase : ∀ p : ℕ, p.Prime → ∃ j, ¬ (p : ℤ) ∣ (H j).eval base)
    (h₀ : ∀ p : ℕ, p.Prime → p ∣ N → ∃ j, ¬ (p : ℤ) ∣ (H j).eval r₀)
    (hlocal : ∀ b ∈ branches, ∀ m : ℕ, m ≠ 0 → ∃ (p : ℕ) (r : σ → ℤ) (j : κ),
      p.Prime ∧ ¬ p ∣ m ∧ ¬ (p : ℤ) ∣ (H j).eval r ∧
      ∀ s, (∀ i, s i ≡ r i [ZMOD (p : ℤ)]) → ¬ Bad b s) :
    ∃ (M : ℕ) (r : σ → ℤ), M ≠ 0 ∧ N ∣ M ∧
      (∀ i, r i ≡ r₀ i [ZMOD (N : ℤ)]) ∧
      (∀ p : ℕ, p.Prime → ∃ t : σ → ℤ, ∃ j,
        ¬ (p : ℤ) ∣ (H j).eval (fun i => r i + (M : ℤ)*t i)) ∧
      ∀ (t : σ → ℤ) b, b ∈ branches → ¬ Bad b (fun i => r i + (M : ℤ)*t i) := by
  classical
  let PropFor (B : Finset ι) : Prop :=
    ∃ (M : ℕ) (r : σ → ℤ), M ≠ 0 ∧ N ∣ M ∧
      (∀ i, r i ≡ r₀ i [ZMOD (N : ℤ)]) ∧
      (∀ p : ℕ, p.Prime → p ∣ M → ∃ j, ¬ (p : ℤ) ∣ (H j).eval r) ∧
      ∀ (s : σ → ℤ), (∀ i, s i ≡ r i [ZMOD (M : ℤ)]) →
        ∀ b ∈ B, ¬ Bad b s
  have inductionProof : ∀ B ⊆ branches, PropFor B := by
    intro B
    induction B using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨N,r₀,hN,dvd_rfl,fun _ => Int.ModEq.refl _,h₀,
        fun _ _ _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert b B hb ih =>
      intro hsub
      obtain ⟨M,r,hM,hNM,hr0,hgood,hreject⟩ := ih ((Finset.subset_insert b B).trans hsub)
      obtain ⟨p,a,j,hp,hfresh,hj,havoid⟩ := hlocal b (hsub (Finset.mem_insert_self b B)) M hM
      obtain ⟨r',hOld,hNew⟩ := adjoining_fresh_residue M p hp hfresh r a
      have castMdvd : (M : ℤ) ∣ ((M*p : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)
      have castpdvd : (p : ℤ) ∣ ((M*p : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)
      refine ⟨M*p,r',mul_ne_zero hM hp.ne_zero,hNM.trans (dvd_mul_right _ _),?_,?_,?_⟩
      · intro i
        exact ((hOld i).of_dvd (Int.natCast_dvd_natCast.mpr hNM)).trans (hr0 i)
      · intro q hq hqM
        rcases hq.dvd_mul.mp hqM with hqold | hqp
        · obtain ⟨k,hk⟩ := hgood q hq hqold
          have hm := eval_modEq_of_point_modEq (H k) q (fun i =>
            (hOld i).of_dvd (Int.natCast_dvd_natCast.mpr hqold))
          exact ⟨k,fun h => hk (Int.modEq_zero_iff_dvd.mp (hm.symm.trans h.modEq_zero_int))⟩
        · have hqp' : q = p := (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
          subst q
          have hm := eval_modEq_of_point_modEq (H j) p hNew
          exact ⟨j,fun h => hj (Int.modEq_zero_iff_dvd.mp (hm.symm.trans h.modEq_zero_int))⟩
      · intro s hs k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact havoid s (fun i => ((hs i).of_dvd castpdvd).trans (hNew i))
        · exact hreject s (fun i => ((hs i).of_dvd castMdvd).trans (hOld i)) k hk
  obtain ⟨M,r,hM,hNM,hr0,hgood,hreject⟩ := inductionProof branches (by rfl)
  refine ⟨M,r,hM,hNM,hr0,no_fixed_prime_on_affine_progression H base r _ hbase
    (fun p hp hm => hgood p hp (Int.natCast_dvd_natCast.mp hm)),?_⟩
  intro t b hb
  exact hreject _ (fun i => (Int.modEq_iff_add_fac.mpr ⟨t i,rfl⟩).symm) b hb





end FourCubes.Minimum

end
