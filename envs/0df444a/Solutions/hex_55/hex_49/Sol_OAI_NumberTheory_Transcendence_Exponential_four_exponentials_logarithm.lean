-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Exponential.four_exponentials_logarithm
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T17:37:50.469952+00:00
-- url     : https://prove2.me/submissions/b58bb407-5212-415e-b774-90aae9209ee5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_88.hex_f7.Thm_OAI_NumberTheory_Transcendence_MixedTate_algebraicIndependent_logarithms
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.LinearAlgebra.LinearIndependent.Defs

open IntermediateField Set MvPolynomial

namespace Q829

attribute [-instance] instCommCStarAlgebraComplex

section
variable {K σ : Type*} [Field K]

theorem prime_of_totalDegree_one {u : MvPolynomial σ K} (hu : u.totalDegree = 1) : Prime u := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun h => ?_, fun p q e => ?_⟩
  · obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 h
    rw [hr, totalDegree_C] at hu; omega
  · have hp := (mul_ne_zero_iff.mp (e ▸ hu0))
    have := congrArg totalDegree e
    rw [totalDegree_mul_of_isDomain hp.1 hp.2, hu] at this
    rcases (by omega : p.totalDegree = 0 ∨ q.totalDegree = 0) with h | h
    · obtain ⟨r, hr⟩ : ∃ r, p = C r := ⟨_, totalDegree_eq_zero_iff_eq_C.1 h⟩
      refine .inl (isUnit_iff_eq_C_of_isReduced.2 ⟨r, Ne.isUnit ?_, hr⟩)
      rintro rfl; apply hp.1; rw [hr]; simp
    · obtain ⟨r, hr⟩ : ∃ r, q = C r := ⟨_, totalDegree_eq_zero_iff_eq_C.1 h⟩
      refine .inr (isUnit_iff_eq_C_of_isReduced.2 ⟨r, Ne.isUnit ?_, hr⟩)
      rintro rfl; apply hp.2; rw [hr]; simp

theorem dvd_const {u v : MvPolynomial σ K} (hu : u.totalDegree = 1) (hv : v.totalDegree ≤ 1)
    (hv0 : v ≠ 0) (h : u ∣ v) : ∃ k : K, v = C k * u := by
  obtain ⟨q, rfl⟩ := h
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hq0 : q ≠ 0 := by rintro rfl; simp at hv0
  rw [totalDegree_mul_of_isDomain hu0 hq0, hu] at hv
  have : q.totalDegree = 0 := by omega
  obtain ⟨k, rfl⟩ : ∃ k, q = C k := ⟨_, totalDegree_eq_zero_iff_eq_C.1 this⟩
  exact ⟨k, by rw [mul_comm]⟩

theorem core4 (a b c d : MvPolynomial σ K)
    (ha : a.totalDegree ≤ 1) (hb : b.totalDegree ≤ 1) (hc : c.totalDegree ≤ 1) (hd : d.totalDegree ≤ 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (h : a * d = b * c) :
    (∃ k : K, b = C k * a ∧ d = C k * c) ∨ (∃ k : K, c = C k * a ∧ d = C k * b) := by
  -- a nonconstant entry divides the product of the two entries on the other diagonal
  by_cases hA : a.totalDegree = 1
  · have hp := prime_of_totalDegree_one hA
    have hdv : a ∣ b * c := ⟨d, h.symm⟩
    rcases hp.dvd_or_dvd hdv with hb' | hc'
    · obtain ⟨k, hk⟩ := dvd_const hA hb hb0 hb'
      refine .inl ⟨k, hk, ?_⟩
      apply mul_left_cancel₀ ha0
      rw [h, hk]; ring
    · obtain ⟨k, hk⟩ := dvd_const hA hc hc0 hc'
      refine .inr ⟨k, hk, ?_⟩
      apply mul_left_cancel₀ ha0
      rw [h, hk]; ring
  · have hA0 : a.totalDegree = 0 := by omega
    obtain ⟨α, rfl⟩ : ∃ α, a = C α := ⟨_, totalDegree_eq_zero_iff_eq_C.1 hA0⟩
    have hα : α ≠ 0 := by rintro rfl; simp at ha0
    have hunit : IsUnit (C α : MvPolynomial σ K) := isUnit_iff_eq_C_of_isReduced.2 ⟨α, Ne.isUnit hα, rfl⟩
    by_cases hB : b.totalDegree = 1
    · have hp := prime_of_totalDegree_one hB
      have hdv : b ∣ C α * d := ⟨c, h⟩
      rcases hp.dvd_or_dvd hdv with hb' | hd'
      · exact absurd (isUnit_of_dvd_unit hb' hunit) hp.not_isUnit
      · obtain ⟨k, hk⟩ := dvd_const hB hd hd0 hd'
        refine .inr ⟨k, ?_, hk⟩
        have h2 : b * (C α * C k) = b * c := by
          calc b * (C α * C k) = C α * (C k * b) := by ring
            _ = C α * d := by rw [← hk]
            _ = b * c := h
        have h3 := mul_left_cancel₀ hb0 h2
        rw [← h3]; ring
    · have hB0 : b.totalDegree = 0 := by omega
      obtain ⟨β, rfl⟩ : ∃ β, b = C β := ⟨_, totalDegree_eq_zero_iff_eq_C.1 hB0⟩
      by_cases hC : c.totalDegree = 1
      · have hp := prime_of_totalDegree_one hC
        have hdv : c ∣ C α * d := ⟨C β, by rw [h]; ring⟩
        rcases hp.dvd_or_dvd hdv with hc' | hd'
        · exact absurd (isUnit_of_dvd_unit hc' hunit) hp.not_isUnit
        · obtain ⟨k, hk⟩ := dvd_const hC hd hd0 hd'
          refine .inl ⟨k, ?_, hk⟩
          have h2 : c * (C α * C k) = c * C β := by
            calc c * (C α * C k) = C α * (C k * c) := by ring
              _ = C α * d := by rw [← hk]
              _ = C β * c := h
              _ = c * C β := by ring
          have := mul_left_cancel₀ (by rintro rfl; simp at hc0) h2
          rw [← this]; ring
      · have hC0 : c.totalDegree = 0 := by omega
        obtain ⟨γ, rfl⟩ : ∃ γ, c = C γ := ⟨_, totalDegree_eq_zero_iff_eq_C.1 hC0⟩
        refine .inl ⟨β / α, ?_, ?_⟩
        · rw [← C_mul]; congr 1; exact (div_mul_cancel₀ β hα).symm
        · have : C α * d = C (β * γ) := by rw [h, C_mul]
          have h3 : d = C (β * γ / α) := by
            apply mul_left_cancel₀ (by simpa using hα : (C α : MvPolynomial σ K) ≠ 0)
            rw [this, ← C_mul]; congr 1; exact (mul_div_cancel₀ _ hα).symm
          rw [h3, ← C_mul]; congr 1; ring

end

theorem fe_core {K : Type*} [Field K] [Algebra K ℂ] {σ : Type*} (b : σ → ℂ)
    (hb : AlgebraicIndependent K b) (x y : Fin 2 → ℂ) (p : Fin 2 → Fin 2 → MvPolynomial σ K)
    (hdeg : ∀ i j, (p i j).totalDegree ≤ 1) (hev : ∀ i j, aeval b (p i j) = x i * y j)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0) :
    (∃ c : K, y 1 = c • y 0) ∨ (∃ c : K, x 1 = c • x 0) := by
  have hne : ∀ i j, p i j ≠ 0 := by
    intro i j h
    have := hev i j
    rw [h, map_zero] at this
    exact mul_ne_zero (hx i) (hy j) this.symm
  have hrel : p 0 0 * p 1 1 = p 0 1 * p 1 0 := by
    apply (algebraicIndependent_iff_injective_aeval.1 hb)
    simp only [map_mul, hev]
    ring
  rcases core4 (p 0 0) (p 0 1) (p 1 0) (p 1 1) (hdeg _ _) (hdeg _ _) (hdeg _ _) (hdeg _ _)
    (hne _ _) (hne _ _) (hne _ _) (hne _ _) hrel with ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩
  · left
    refine ⟨k, ?_⟩
    have := congrArg (aeval b) h1
    rw [map_mul, aeval_C, hev, hev] at this
    apply mul_left_cancel₀ (hx 0)
    rw [Algebra.smul_def]
    linear_combination this
  · right
    refine ⟨k, ?_⟩
    have := congrArg (aeval b) h1
    rw [map_mul, aeval_C, hev, hev] at this
    apply mul_right_cancel₀ (hy 0)
    rw [Algebra.smul_def]
    linear_combination this

theorem affine_form {K : Type*} [Field K] [Algebra K ℂ] {σ : Type*} (b : σ → ℂ) (z : ℂ)
    (hz : z ∈ Submodule.span K (insert (1 : ℂ) (Set.range b))) :
    ∃ p : MvPolynomial σ K, p.totalDegree ≤ 1 ∧ aeval b p = z := by
  rw [Submodule.mem_span_insert] at hz
  obtain ⟨r, y, hy, rfl⟩ := hz
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hy
  refine ⟨C r + c.sum (fun i a => C a * X i), ?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_finsetSum_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    simp [totalDegree_X]
  · rw [map_add, aeval_C, map_finsuppSum]
    simp only [map_mul, aeval_C, aeval_X]
    rw [← hc]
    simp [Finsupp.sum, Algebra.smul_def]

local notation "ℚ̄" => algebraicClosure ℚ ℂ

theorem reduce_basis (S : Set ℂ) (F : Finset ℂ) (hF : ∀ z ∈ F, z ∈ Submodule.span ℚ̄ (insert (1 : ℂ) S)) :
    ∃ b : Set ℂ, b.Finite ∧ b ⊆ S ∧ LinearIndependent ℚ ((↑) : b → ℂ) ∧
      ∀ z ∈ F, z ∈ Submodule.span ℚ̄ (insert (1 : ℂ) b) := by
  classical
  have hT : ∀ z : F, ∃ T : Finset ℂ, (T : Set ℂ) ⊆ insert 1 S ∧ (z : ℂ) ∈ Submodule.span ℚ̄ (T : Set ℂ) :=
    fun z => Submodule.mem_span_finite_of_mem_span (hF z z.2)
  choose T hT1 hT2 using hT
  let U : Finset ℂ := (F.attach.biUnion T).erase 1
  have hUS : (U : Set ℂ) ⊆ S := by
    intro u hu
    simp only [U, Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Finset.mem_biUnion, Set.mem_singleton_iff] at hu
    obtain ⟨⟨z, _, hz⟩, hne⟩ := hu
    rcases hT1 z hz with h | h
    · exact absurd h hne
    · exact h
  obtain ⟨b, hbU, hspan, hli⟩ := exists_linearIndependent ℚ (U : Set ℂ)
  refine ⟨b, (U.finite_toSet.subset hbU), hbU.trans hUS, hli, ?_⟩
  intro z hz
  have hsub : (T ⟨z, hz⟩ : Set ℂ) ⊆ (Submodule.span ℚ̄ (insert (1 : ℂ) b) : Set ℂ) := by
    intro t ht
    by_cases h1 : t = 1
    · subst h1; exact Submodule.subset_span (Set.mem_insert _ _)
    · have htU : t ∈ (U : Set ℂ) := by
        simp only [U, Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Finset.mem_biUnion, Set.mem_singleton_iff]
        exact ⟨⟨⟨z, hz⟩, Finset.mem_attach _ _, ht⟩, h1⟩
      have : t ∈ Submodule.span ℚ b := hspan ▸ Submodule.subset_span htU
      have h2 : t ∈ (Submodule.span ℚ̄ b).restrictScalars ℚ :=
        Submodule.span_le_restrictScalars ℚ ℚ̄ b this
      exact Submodule.span_mono (Set.subset_insert _ _) h2
  exact (Submodule.span_le.2 hsub) (hT2 ⟨z, hz⟩)

theorem lin_dep_pair {K : Type*} [Field K] [Algebra K ℂ] (v : Fin 2 → ℂ) (hv : LinearIndependent K v)
    (c : K) (h : v 1 = c • v 0) : False := by
  have := Fintype.linearIndependent_iff.1 hv ![c, -1] (by
    simp [Fin.sum_univ_two, h])
  have := this 1
  simp at this

theorem strong_dev (x y : Fin 2 → ℂ) (hx : LinearIndependent ℚ̄ x) (hy : LinearIndependent ℚ̄ y) :
    ∃ i j, x i * y j ∉ Submodule.span ℚ̄ (insert 1 {z | Complex.exp z ∈ ℚ̄}) := by
  classical
  by_contra hcon
  push_neg at hcon
  let F : Finset ℂ := Finset.univ.image (fun p : Fin 2 × Fin 2 => x p.1 * y p.2)
  obtain ⟨b, -, hbS, hli, hz⟩ := reduce_basis {z | Complex.exp z ∈ ℚ̄} F (by
    intro z hz
    simp only [F, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨⟨i, j⟩, rfl⟩ := hz
    exact hcon i j)
  have hlogs := OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms.{0} b
    (fun u => (u : ℂ)) (fun u => hbS u.2) hli
  have hz' : ∀ i j, ∃ p : MvPolynomial b ℚ̄, p.totalDegree ≤ 1 ∧
      aeval (fun u : b => (u : ℂ)) p = x i * y j := by
    intro i j
    apply affine_form
    rw [show Set.range (fun u : b => (u : ℂ)) = b from Subtype.range_coe]
    exact hz _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩)
  choose p hp1 hp2 using hz'
  rcases fe_core (K := ℚ̄) _ hlogs x y p hp1 hp2 (fun i => hx.ne_zero i) (fun j => hy.ne_zero j) with
    ⟨c, hc⟩ | ⟨c, hc⟩
  · exact lin_dep_pair y hy c hc
  · exact lin_dep_pair x hx c hc

end Q829

theorem solution (x y : Fin 2 → ℂ)
    (hx : LinearIndependent (algebraicClosure ℚ ℂ) x) (hy : LinearIndependent (algebraicClosure ℚ ℂ) y) :
    ∃ i j, x i * y j ∉ Submodule.span (algebraicClosure ℚ ℂ) (insert 1 {z | Complex.exp z ∈ algebraicClosure ℚ ℂ}) :=
  Q829.strong_dev x y hx hy
