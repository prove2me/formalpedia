-- Prove2me | solution 1 for HardCoreBochner.lamMin_le_neg_sqrt_two
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:38:45.805153+00:00
-- url     : https://prove2.me/submissions/aad936af-d15f-402f-aa18-9e63050497a7

import Definitions.hex_24.hex_04.Def_BlockBochner_lamMin
import Mathlib
import Definitions.hex_94.hex_ec.Def_HardCoreBochner_lamMin

section
namespace HardCoreBochner.Dev.Spec

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem rayleigh_ge (A : Matrix n n ℝ) (hA : A.IsHermitian) (x : n → ℝ) :
    BlockBochner.lamMin A * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  set c := BlockBochner.lamMin A with hc
  have hherm : (A - c • (1 : Matrix n n ℝ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA.eq, Matrix.conjTranspose_one]
    simp
  have hB : (A - c • (1 : Matrix n n ℝ)).PosSemidef := by
    rw [posSemidef_iff_isHermitian_and_spectrum_nonneg]
    refine ⟨hherm, ?_⟩
    intro a ha
    have e : A - c • (1 : Matrix n n ℝ) = A - algebraMap ℝ (Matrix n n ℝ) c := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [e, ← spectrum.sub_singleton_eq] at ha
    obtain ⟨b, hb, d, hd, rfl⟩ := ha
    simp only [Set.mem_singleton_iff] at hd; subst hd
    have : c ≤ b := by
      have hbdd : BddBelow (spectrum ℝ A) := by
        rw [hA.spectrum_real_eq_range_eigenvalues]; exact (Set.finite_range _).bddBelow
      exact csInf_le hbdd hb
    simp only [Set.mem_setOf_eq]; linarith
  have := hB.dotProduct_mulVec_nonneg x
  simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at this
  simp only [star_trivial] at this
  linarith

theorem exists_eigvec {m : Type*} [Fintype m] [DecidableEq m] (B : Matrix m m ℝ) (l : ℝ)
    (hl : l ∈ spectrum ℝ B) : ∃ x : m → ℝ, x ≠ 0 ∧ B *ᵥ x = l • x := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hl
  have h0 : (algebraMap ℝ (Matrix m m ℝ) l - B).det = 0 := hl
  obtain ⟨x, hx, hx2⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  refine ⟨x, hx, ?_⟩
  have : (algebraMap ℝ (Matrix m m ℝ) l - B) *ᵥ x = 0 := hx2
  rw [Matrix.sub_mulVec, sub_eq_zero] at this
  rw [← this]
  simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]

theorem lamMin_ge_of_rayleigh {m : Type*} [Fintype m] [DecidableEq m] (B : Matrix m m ℝ) (c : ℝ)
    (hc0 : c ≤ 0) (hc : ∀ x : m → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) : c ≤ BlockBochner.lamMin B := by
  unfold BlockBochner.lamMin
  by_cases hne : (spectrum ℝ B).Nonempty
  · apply le_csInf hne
    intro l hl
    obtain ⟨x, hx, hBx⟩ := exists_eigvec B l hl
    have h1 := hc x
    rw [hBx, dotProduct_smul, smul_eq_mul] at h1
    have h2 : 0 < x ⬝ᵥ x := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      calc (0:ℝ) < x i * x i := mul_self_pos.mpr hi
        _ ≤ x ⬝ᵥ x := Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    nlinarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]; exact hc0

end HardCoreBochner.Dev.Spec
end

section
namespace HardCoreBochner

open Matrix

namespace Dev.LM
open HardCoreBochner.Dev.Spec

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem herm : (G.adjMatrix ℝ).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp [SimpleGraph.adjMatrix_apply, G.adj_comm]

end Dev.LM

end HardCoreBochner
end

section
namespace HardCoreBochner

open Matrix

namespace Dev.LM2
open HardCoreBochner.Dev.Spec HardCoreBochner.Dev.LM

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cluster_psd (hP : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ a ≠ c ∧ ¬ G.Adj a c)
    (x : V → ℝ) : 0 ≤ ∑ u, ∑ v, (if u = v ∨ G.Adj u v then x u * x v else 0) := by
  classical
  let s : Setoid V := ⟨fun u v => u = v ∨ G.Adj u v, ⟨fun u => Or.inl rfl, by
    rintro a b (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm, by
    rintro a b c (h1 | h1) (h2 | h2)
    · exact Or.inl (h1.trans h2)
    · subst h1; exact Or.inr h2
    · subst h2; exact Or.inr h1
    · by_cases hac : a = c
      · exact Or.inl hac
      · right; by_contra hn; exact hP ⟨a, b, c, h1, h2, hac, hn⟩⟩⟩
  let q : V → Quotient s := fun v => Quotient.mk s v
  have hq : ∀ u v, (u = v ∨ G.Adj u v) ↔ q u = q v := fun u v => (Quotient.eq (r := s)).symm
  have : ∀ u, ∑ v, (if u = v ∨ G.Adj u v then x u * x v else 0) =
      x u * ∑ v, (if q v = q u then x v else 0) := by
    intro u
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    by_cases h : u = v ∨ G.Adj u v
    · rw [if_pos h, if_pos ((hq u v).1 h).symm]
    · rw [if_neg h, if_neg (fun e => h ((hq u v).2 e.symm))]; simp
  simp only [this]
  set T : Quotient s → ℝ := fun k => ∑ v, (if q v = k then x v else 0) with hT
  have h2 : ∑ u, x u * T (q u) = ∑ k, T k * T k := by
    rw [← Finset.sum_fiberwise Finset.univ q (fun u => x u * T (q u))]
    apply Finset.sum_congr rfl; intro k _
    have : ∀ u ∈ Finset.univ.filter (fun u => q u = k), x u * T (q u) = x u * T k := by
      intro u hu; rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    congr 1
    rw [hT]; simp only
    rw [Finset.sum_filter]
  have : ∑ u, x u * ∑ v, (if q v = q u then x v else 0) = ∑ u, x u * T (q u) := rfl
  rw [this, h2]
  exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)

theorem p3_rayleigh (a b c : V) (h1 : G.Adj a b) (h2 : G.Adj b c) (hac : a ≠ c) (hn : ¬ G.Adj a c) :
    lamMin G ≤ -Real.sqrt 2 := by
  have hab : a ≠ b := G.ne_of_adj h1
  have hbc : b ≠ c := G.ne_of_adj h2
  set x : V → ℝ := fun v => (if v = a then 1 else 0) + (if v = c then 1 else 0) - Real.sqrt 2 * (if v = b then 1 else 0) with hx
  have h := rayleigh_ge (G.adjMatrix ℝ) (herm G) x
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hxx : x ⬝ᵥ x = 4 := by
    unfold dotProduct
    have : ∀ v, x v * x v = (if v = a then 1 else 0) + (if v = c then 1 else 0) + 2 * (if v = b then 1 else 0) := by
      intro v
      by_cases va : v = a
      · subst va; simp [hx, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
      · by_cases vc : v = c
        · subst vc; simp [hx, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, va]
        · by_cases vb : v = b
          · subst vb; simp [hx, va, vc]
          · simp [hx, va, vb, vc]
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp; norm_num
  have hxA : x ⬝ᵥ ((G.adjMatrix ℝ) *ᵥ x) = -4 * Real.sqrt 2 := by
    have hsum : ∀ f : V → ℝ, ∑ v, x v * f v = f a + f c - Real.sqrt 2 * f b := by
      intro f
      simp only [hx, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        mul_assoc, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hin : ∀ v, ∑ w, (if G.Adj v w then (1:ℝ) else 0) * x w =
        (if G.Adj v a then 1 else 0) + (if G.Adj v c then 1 else 0) - Real.sqrt 2 * (if G.Adj v b then 1 else 0) := by
      intro v
      rw [← hsum (fun w => if G.Adj v w then (1:ℝ) else 0)]
      apply Finset.sum_congr rfl; intro w _; ring
    unfold dotProduct Matrix.mulVec
    simp only [dotProduct, SimpleGraph.adjMatrix_apply, hin, hsum]
    have hn' : ¬ G.Adj c a := fun h => hn h.symm
    simp [h1, h2, hn, hn', h1.symm, h2.symm, G.irrefl]
    ring
  rw [hxx, hxA] at h
  unfold lamMin
  nlinarith [Real.sqrt_nonneg 2]

end Dev.LM2

theorem chk_lamMin_le_neg_sqrt_two {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : lamMin G < -1) : lamMin G ≤ -Real.sqrt 2 := by
  by_cases hP : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ a ≠ c ∧ ¬ G.Adj a c
  · obtain ⟨a, b, c, h1, h2, h3, h4⟩ := hP
    exact Dev.LM2.p3_rayleigh G a b c h1 h2 h3 h4
  · exfalso
    have : (-1 : ℝ) ≤ lamMin G := by
      unfold lamMin
      apply Dev.Spec.lamMin_ge_of_rayleigh _ _ (by norm_num)
      intro x
      have hc := Dev.LM2.cluster_psd G hP x
      have e : ∑ u, ∑ v, (if u = v ∨ G.Adj u v then x u * x v else 0) =
          x ⬝ᵥ x + x ⬝ᵥ ((G.adjMatrix ℝ) *ᵥ x) := by
        unfold dotProduct Matrix.mulVec
        simp only [dotProduct, SimpleGraph.adjMatrix_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        have : ∀ v, (if u = v ∨ G.Adj u v then x u * x v else 0) =
            (if u = v then x u * x v else 0) + x u * ((if G.Adj u v then 1 else 0) * x v) := by
          intro v
          by_cases h1 : u = v
          · subst h1; simp [G.irrefl]
          · by_cases h2 : G.Adj u v <;> simp [h1, h2]
        simp only [this, Finset.sum_add_distrib]
        simp
      linarith
    linarith

end HardCoreBochner
end

theorem solution : type_of% @HardCoreBochner.chk_lamMin_le_neg_sqrt_two := @HardCoreBochner.chk_lamMin_le_neg_sqrt_two
