-- Prove2me | solution 1 for ThreshRankBIS.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:40:33.38516+00:00
-- url     : https://prove2.me/submissions/0116d4a7-b7f4-45a6-8f6b-c20c7a9d8e4e

import Mathlib
import Definitions.hex_03.hex_6a.Def_ThreshRankBIS_closure
import Definitions.hex_69.hex_c5.Def_ThreshRankBIS_hardcoreZ
import Definitions.hex_c3.hex_c2.Def_ThreshRankBIS_thresholdRank
import Definitions.hex_a3.hex_c9.Def_ThreshRankBIS_SatisfiesEq7

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Basic

theorem adj_iff {n : ℕ} (E : Fin n → Fin n → Bool) (u v : V n) :
    (HiddenPartition.bip E).Adj u v ↔
      (∃ x y, u = Sum.inl x ∧ v = Sum.inr y ∧ E x y = true) ∨
      (∃ x y, v = Sum.inl x ∧ u = Sum.inr y ∧ E x y = true) := by
  unfold HiddenPartition.bip
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (⟨x, y, h1, h2, h3⟩ | ⟨x, y, h1, h2, h3⟩)
    · refine ⟨?_, Or.inl ⟨x, y, h1, h2, h3⟩⟩
      subst h1; subst h2; simp
    · refine ⟨?_, Or.inr ⟨x, y, h1, h2, h3⟩⟩
      subst h1; subst h2; simp

theorem isIndep_iff {n : ℕ} (E : Fin n → Fin n → Bool) (I : Finset (V n)) :
    IsIndep E I ↔ ∀ x y, Sum.inl x ∈ I → Sum.inr y ∈ I → E x y = false := by
  unfold IsIndep
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h x y hx hy
    by_contra hE
    have hE' : E x y = true := by simpa using hE
    have := @h (Sum.inl x) (by simpa using hx) (Sum.inr y) (by simpa using hy) (by simp)
    exact this ((adj_iff E _ _).2 (Or.inl ⟨x, y, rfl, rfl, hE'⟩))
  · intro h u hu v hv _ hadj
    rw [adj_iff] at hadj
    rcases hadj with ⟨x, y, rfl, rfl, hE⟩ | ⟨x, y, rfl, rfl, hE⟩
    · have := h x y (by simpa using hu) (by simpa using hv); simp_all
    · have := h x y (by simpa using hv) (by simpa using hu); simp_all

end ThreshRankBIS.Dev.Basic
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.L4
open ThreshRankBIS ThreshRankBIS.Dev.Basic

/-- assemble a vertex set from its two sides -/
def mk {n : ℕ} (A B : Finset (Fin n)) : Finset (V n) :=
  A.map Function.Embedding.inl ∪ B.map Function.Embedding.inr

theorem card_mk {n : ℕ} (A B : Finset (Fin n)) : #(mk A B) = #A + #B := by
  unfold mk
  rw [card_union_of_disjoint]
  · simp
  · rw [disjoint_left]; intro v hv hv'
    simp only [mem_map] at hv hv'
    obtain ⟨a, _, rfl⟩ := hv
    obtain ⟨b, _, h⟩ := hv'
    simp at h

theorem leftPart_mk {n : ℕ} (A B : Finset (Fin n)) : leftPart (mk A B) = A := by
  ext x; simp [mk, leftPart]

theorem mem_nbhd {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (y : Fin n) :
    y ∈ nbhd E A ↔ ∃ x ∈ A, E x y = true := by simp [nbhd]

end ThreshRankBIS.Dev.L4
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Comb
open ThreshRankBIS ThreshRankBIS.Dev.Basic

theorem mem_closure {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (x : Fin n) :
    x ∈ closure E A ↔ ∀ y, E x y = true → y ∈ nbhd E A := by
  simp only [closure, nbhd, mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left,
    subset_iff]

theorem subset_closure {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    A ⊆ closure E A := by
  intro x hx
  rw [mem_closure]
  intro y hy
  rw [L4.mem_nbhd]; exact ⟨x, hx, hy⟩

theorem mem_mk_inl {n : ℕ} (A B : Finset (Fin n)) (x : Fin n) : (Sum.inl x : V n) ∈ L4.mk A B ↔ x ∈ A := by
  simp [L4.mk]

theorem mem_mk_inr {n : ℕ} (A B : Finset (Fin n)) (y : Fin n) : (Sum.inr y : V n) ∈ L4.mk A B ↔ y ∈ B := by
  simp [L4.mk]

theorem MA_eq_mk {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    MA E A = L4.mk (closure E A) (univ \ nbhd E A) := rfl

theorem SA_eq_mk {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    SA E A = L4.mk (closure E A) (nbhd E A) := rfl

theorem mem_MA_inl {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (x : Fin n) :
    (Sum.inl x : V n) ∈ MA E A ↔ x ∈ closure E A := by rw [MA_eq_mk, mem_mk_inl]

theorem mem_MA_inr {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (y : Fin n) :
    (Sum.inr y : V n) ∈ MA E A ↔ y ∉ nbhd E A := by rw [MA_eq_mk, mem_mk_inr]; simp

theorem MA_indep {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) : IsIndep E (MA E A) := by
  rw [isIndep_iff]
  intro x y hx hy
  rw [mem_MA_inl, mem_closure] at hx
  rw [mem_MA_inr] at hy
  by_contra h
  exact hy (hx y (by simpa using h))

theorem card_MA {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    (#(MA E A) : ℤ) = (n : ℤ) - deficit E A := by
  rw [MA_eq_mk, L4.card_mk, card_sdiff_of_subset (subset_univ _)]
  have : #(nbhd E A) ≤ n := by simpa using card_le_univ (nbhd E A)
  unfold deficit
  simp only [card_univ, Fintype.card_fin]
  push_cast [Nat.cast_sub this]; ring

theorem indep_subset_MA {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (J : Finset (V n))
    (hJ : IsIndep E J) (hA : leftPart J = A) : J ⊆ MA E A := by
  have h := (isIndep_iff E J).1 hJ
  intro v hv
  rcases v with x | y
  · have : x ∈ A := by rw [← hA]; simp [leftPart, hv]
    rw [mem_MA_inl]; exact subset_closure E A this
  · rw [mem_MA_inr, L4.mem_nbhd]
    rintro ⟨x, hx, hE⟩
    have hxJ : Sum.inl x ∈ J := by
      have : x ∈ leftPart J := by rw [hA]; exact hx
      simpa [leftPart] using this
    have := h x y hxJ hv; simp_all

theorem indep_mono {n : ℕ} (E : Fin n → Fin n → Bool) {I J : Finset (V n)} (h : J ⊆ I)
    (hI : IsIndep E I) : IsIndep E J := by
  rw [isIndep_iff] at *
  intro x y hx hy; exact hI x y (h hx) (h hy)

theorem MA_maximal {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) : IsMaxIndep E (MA E A) := by
  refine ⟨MA_indep E A, ?_⟩
  intro v hv hind
  rw [isIndep_iff] at hind
  rcases v with x | y
  · have hx : x ∉ closure E A := by rwa [← mem_MA_inl E A x]
    rw [mem_closure] at hx
    push_neg at hx
    obtain ⟨y, hE, hy⟩ := hx
    have := hind x y (by simp) (by simp [mem_MA_inr, hy])
    simp_all
  · have hy : y ∈ nbhd E A := by
      by_contra h; exact hv ((mem_MA_inr E A y).2 h)
    rw [L4.mem_nbhd] at hy
    obtain ⟨x, hx, hE⟩ := hy
    have := hind x y (by simp [mem_MA_inl, subset_closure E A hx]) (by simp)
    simp_all

theorem leftPart_MA {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    leftPart (MA E A) = closure E A := by
  rw [MA_eq_mk, L4.leftPart_mk]

theorem max_eq_MA {n : ℕ} (E : Fin n → Fin n → Bool) (I : Finset (V n)) (hI : IsMaxIndep E I) :
    MA E (leftPart I) = I := by
  have hsub : I ⊆ MA E (leftPart I) := indep_subset_MA E _ I hI.1 rfl
  by_contra hne
  have hss : I ⊂ MA E (leftPart I) := lt_of_le_of_ne hsub (Ne.symm hne)
  obtain ⟨v, hvM, hvI⟩ := Finset.exists_of_ssubset hss
  apply hI.2 v hvI
  exact indep_mono E (insert_subset hvM hsub) (MA_indep E _)

theorem closed_of_max {n : ℕ} (E : Fin n → Fin n → Bool) (I : Finset (V n)) (hI : IsMaxIndep E I) :
    IsClosedLeft E (leftPart I) := by
  unfold IsClosedLeft
  have := congrArg leftPart (max_eq_MA E I hI)
  rw [leftPart_MA] at this
  exact this

theorem MA_inj {n : ℕ} (E : Fin n → Fin n → Bool) (A A' : Finset (Fin n)) (hA : IsClosedLeft E A)
    (hA' : IsClosedLeft E A') (h : MA E A = MA E A') : A = A' := by
  have := congrArg leftPart h
  rw [leftPart_MA, leftPart_MA] at this
  rw [← hA, ← hA']; exact this

end ThreshRankBIS.Dev.Comb
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Spec1
open ThreshRankBIS ThreshRankBIS.Dev.Basic
open scoped Classical

theorem adjMat_apply {n : ℕ} (E : Fin n → Fin n → Bool) (u v : V n) :
    adjMat E u v = if (HiddenPartition.bip E).Adj u v then 1 else 0 := by
  classical
  unfold adjMat; simp only

theorem adjMat_symm {n : ℕ} (E : Fin n → Fin n → Bool) (u v : V n) : adjMat E u v = adjMat E v u := by
  rw [adjMat_apply, adjMat_apply]
  have : (HiddenPartition.bip E).Adj u v ↔ (HiddenPartition.bip E).Adj v u := ⟨fun h => h.symm, fun h => h.symm⟩
  simp only [this]

theorem adjMat_nonneg {n : ℕ} (E : Fin n → Fin n → Bool) (u v : V n) : 0 ≤ adjMat E u v := by
  rw [adjMat_apply]; split_ifs <;> norm_num

theorem adj_inl_inr {n : ℕ} (E : Fin n → Fin n → Bool) (x y : Fin n) :
    (HiddenPartition.bip E).Adj (Sum.inl x) (Sum.inr y) ↔ E x y = true := by
  rw [adj_iff]; simp

theorem adj_inr_inl {n : ℕ} (E : Fin n → Fin n → Bool) (x y : Fin n) :
    (HiddenPartition.bip E).Adj (Sum.inr y) (Sum.inl x) ↔ E x y = true := by
  rw [adj_iff]; simp

theorem adj_inl_inl {n : ℕ} (E : Fin n → Fin n → Bool) (x x' : Fin n) :
    ¬ (HiddenPartition.bip E).Adj (Sum.inl x) (Sum.inl x') := by
  rw [adj_iff]; simp

theorem adj_inr_inr {n : ℕ} (E : Fin n → Fin n → Bool) (y y' : Fin n) :
    ¬ (HiddenPartition.bip E).Adj (Sum.inr y) (Sum.inr y') := by
  rw [adj_iff]; simp

theorem deg_eq {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d) (u : V n) :
    ∑ v, adjMat E u v = d := by
  rw [Fintype.sum_sum_type]
  rcases u with x | y
  · simp only [adjMat_apply, adj_inl_inl, adj_inl_inr]
    simp only [if_false, Finset.sum_const_zero, zero_add]
    have := hreg.1 x
    rw [Finset.sum_boole]
    exact_mod_cast this
  · simp only [adjMat_apply, adj_inr_inr, adj_inr_inl]
    simp only [if_false, Finset.sum_const_zero, add_zero]
    have := hreg.2 y
    rw [Finset.sum_boole]; exact_mod_cast this

theorem quad_le {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d) (x : V n → ℝ) :
    ∑ u, ∑ v, adjMat E u v * (x u * x v) ≤ d * ∑ u, x u ^ 2 := by
  have h1 : ∀ u v, 2 * (adjMat E u v * (x u * x v)) ≤ adjMat E u v * (x u ^ 2) + adjMat E u v * (x v ^ 2) := by
    intro u v
    have := adjMat_nonneg E u v
    nlinarith [mul_nonneg this (sq_nonneg (x u - x v))]
  have h2 : 2 * ∑ u, ∑ v, adjMat E u v * (x u * x v) ≤
      ∑ u, ∑ v, (adjMat E u v * (x u ^ 2) + adjMat E u v * (x v ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => h1 u v
  have h3 : ∑ u, ∑ v, (adjMat E u v * (x u ^ 2) + adjMat E u v * (x v ^ 2)) = 2 * (d * ∑ u, x u ^ 2) := by
    simp only [Finset.sum_add_distrib]
    have a1 : ∑ u, ∑ v, adjMat E u v * (x u ^ 2) = d * ∑ u, x u ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_mul, deg_eq E hreg u]
    have a2 : ∑ u, ∑ v, adjMat E u v * (x v ^ 2) = d * ∑ u, x u ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [adjMat_symm E _ v]
      rw [← Finset.sum_mul, deg_eq E hreg v]
    rw [a1, a2]; ring
  linarith

end ThreshRankBIS.Dev.Spec1
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Spec2
open ThreshRankBIS ThreshRankBIS.Dev.Basic ThreshRankBIS.Dev.Spec1
open scoped Classical

theorem lapMat_herm {n : ℕ} (E : Fin n → Fin n → Bool) (d : ℕ) : (lapMat E d).IsHermitian := by
  refine Matrix.IsHermitian.ext fun u v => ?_
  simp only [lapMat, star_trivial, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [adjMat_symm E u v]
  by_cases h : u = v
  · subst h; simp
  · have : v ≠ u := fun h' => h h'.symm
    simp [h, this]

theorem quad_expand {n : ℕ} (E : Fin n → Fin n → Bool) (d : ℕ) (x : V n → ℝ) :
    dotProduct x ((lapMat E d).mulVec x) = d * ∑ u, x u ^ 2 - ∑ u, ∑ v, adjMat E u v * (x u * x v) := by
  unfold lapMat
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, mul_sub,
    Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring

theorem quad_nonneg {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d) (x : V n → ℝ) :
    0 ≤ dotProduct x ((lapMat E d).mulVec x) := by
  rw [quad_expand]; linarith [quad_le E hreg x]

theorem dist_sq_le {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d)
    (ρ : ℝ) (hρ : 0 < ρ) (hd : 1 ≤ d) (v : EuclideanSpace ℝ (V n)) :
    Metric.infDist v (specSub ρ E d : Set (EuclideanSpace ℝ (V n))) ^ 2 * (ρ * d) ≤
      dotProduct v.ofLp ((lapMat E d).mulVec v.ofLp) := by
  set L := lapMat E d with hL
  have hLH : L.IsHermitian := lapMat_herm E d
  set b := hLH.eigenvectorBasis with hb
  set μ := hLH.eigenvalues with hμ
  set T := Matrix.toEuclideanLin L with hT
  have hTb : ∀ j, T (b j) = μ j • b j := by
    intro j
    ext i
    have := congrFun (hLH.mulVec_eigenvectorBasis j) i
    simpa [hT, Matrix.toEuclideanLin_apply] using this
  have hsymm : T.IsSymmetric := Matrix.isHermitian_iff_isSymmetric.1 hLH
  -- quadratic form in coordinates
  have hQ : ∀ x : EuclideanSpace ℝ (V n), dotProduct x.ofLp (L.mulVec x.ofLp) = inner ℝ x (T x) := by
    intro x
    simp [hT, Matrix.toEuclideanLin_apply, EuclideanSpace.inner_eq_star_dotProduct]
    exact dotProduct_comm _ _
  have hμnn : ∀ j, 0 ≤ μ j := by
    intro j
    have := quad_nonneg E hreg (b j).ofLp
    rw [hQ, hTb] at this
    simpa [inner_smul_right] using this
  set c : V n → ℝ := fun i => inner ℝ (b i) v with hc
  have hQv : inner ℝ v (T v) = ∑ i, μ i * c i ^ 2 := by
    rw [← b.sum_inner_mul_inner v (T v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : inner ℝ (b i) (T v) = μ i * inner ℝ (b i) v := by
      rw [← hsymm (b i) v, hTb, inner_smul_left]; simp
    rw [h1, real_inner_comm (b i) v]
    simp only [hc]; ring
  set w : EuclideanSpace ℝ (V n) := ∑ i ∈ univ.filter (fun i => μ i ≤ ρ * d), c i • b i with hw
  have hwU : w ∈ specSub ρ E d := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : μ i ≤ ρ * d := (mem_filter.1 hi).2
    refine Submodule.smul_mem _ _ ?_
    unfold specSub
    refine Submodule.mem_iSup_of_mem (μ i) (Submodule.mem_iSup_of_mem hi' ?_)
    rw [Module.End.mem_eigenspace_iff]
    exact hTb i
  have hinner : ∀ j, inner ℝ (b j) (v - w) = if μ j ≤ ρ * d then 0 else c j := by
    intro j
    rw [inner_sub_right, hw, inner_sum]
    simp only [inner_smul_right, b.inner_eq_ite]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases h : μ j ≤ ρ * d
    · simp [h, hc]
    · simp [h, hc]
  have hnorm : ‖v - w‖ ^ 2 = ∑ j, (if μ j ≤ ρ * d then 0 else c j) ^ 2 := by
    rw [← b.sum_sq_norm_inner_right (v - w)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hinner, Real.norm_eq_abs, sq_abs]
  have hdist : Metric.infDist v (specSub ρ E d : Set (EuclideanSpace ℝ (V n))) ≤ ‖v - w‖ := by
    rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hwU
  have hsq : Metric.infDist v (specSub ρ E d : Set (EuclideanSpace ℝ (V n))) ^ 2 ≤ ‖v - w‖ ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg hdist 2
  have hρd : 0 ≤ ρ * d := by positivity
  calc Metric.infDist v (specSub ρ E d : Set (EuclideanSpace ℝ (V n))) ^ 2 * (ρ * d)
      ≤ ‖v - w‖ ^ 2 * (ρ * d) := mul_le_mul_of_nonneg_right hsq hρd
    _ = ∑ j, (if μ j ≤ ρ * d then 0 else c j) ^ 2 * (ρ * d) := by
        rw [hnorm, Finset.sum_mul]
    _ ≤ ∑ j, μ j * c j ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases h : μ j ≤ ρ * d
        · simp only [h, if_true]; nlinarith [mul_nonneg (hμnn j) (sq_nonneg (c j))]
        · simp only [h, if_false]
          have := not_le.1 h
          nlinarith [sq_nonneg (c j)]
    _ = dotProduct v.ofLp (L.mulVec v.ofLp) := by rw [hQ, hQv]

end ThreshRankBIS.Dev.Spec2
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.L5
open ThreshRankBIS ThreshRankBIS.Dev.Basic ThreshRankBIS.Dev.Spec1 ThreshRankBIS.Dev.Comb
open scoped Classical

theorem indE_apply {n : ℕ} (S : Finset (V n)) (u : V n) :
    (indE S).ofLp u = if u ∈ S then 1 else 0 := by
  unfold indE; simp only [WithLp.ofLp_toLp]; congr

/-- indicator `E x y` as a real -/
noncomputable def ι {n : ℕ} (E : Fin n → Fin n → Bool) (x y : Fin n) : ℝ := if E x y = true then 1 else 0

theorem sum_ι_row {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d) (x : Fin n) :
    ∑ y, ι E x y = d := by
  unfold ι; rw [Finset.sum_boole]; exact_mod_cast hreg.1 x

theorem sum_ι_col {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d) (y : Fin n) :
    ∑ x, ι E x y = d := by
  unfold ι; rw [Finset.sum_boole]; exact_mod_cast hreg.2 y

theorem T1 {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d) (A : Finset (Fin n)) :
    ∑ x, ∑ y, ((if x ∈ closure E A then (1:ℝ) else 0) * (if y ∈ nbhd E A then 1 else 0) * ι E x y)
      = d * #(closure E A) := by
  have : ∀ x, ∑ y, ((if x ∈ closure E A then (1:ℝ) else 0) * (if y ∈ nbhd E A then 1 else 0) * ι E x y)
      = if x ∈ closure E A then (d : ℝ) else 0 := by
    intro x
    by_cases hx : x ∈ closure E A
    · simp only [hx, if_true, one_mul]
      rw [← sum_ι_row E hreg x]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ nbhd E A
      · simp [hy]
      · have : E x y ≠ true := fun h => hy ((mem_closure E A x).1 hx y h)
        simp [ι, this]
    · simp [hx]
  simp only [this]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  simp [nsmul_eq_mul, mul_comm]

theorem Q_SA {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d) (A : Finset (Fin n)) :
    dotProduct (indE (SA E A)).ofLp ((lapMat E d).mulVec (indE (SA E A)).ofLp) =
      d * ((#(nbhd E A) : ℝ) - #(closure E A)) := by
  rw [Spec2.quad_expand]
  simp only [Fintype.sum_sum_type, indE_apply, adjMat_apply, SA_eq_mk, mem_mk_inl, mem_mk_inr,
    adj_inl_inl, adj_inr_inr, adj_inl_inr, adj_inr_inl, if_false, mul_zero, Finset.sum_const_zero,
    zero_add, add_zero]
  have hsq : ∀ (P : Prop) [Decidable P], ((if P then (1:ℝ) else 0)) ^ 2 = if P then 1 else 0 := by
    intro P _; split_ifs <;> norm_num
  simp only [hsq, Finset.sum_boole, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  have h1 := T1 E hreg A
  have h2 : ∑ y, ∑ x, (if E x y = true then (1:ℝ) else 0) *
      ((if y ∈ nbhd E A then (1:ℝ) else 0) * (if x ∈ closure E A then (1:ℝ) else 0)) = d * #(closure E A) := by
    rw [Finset.sum_comm, ← h1]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [ι]; ring
  have h3 : ∑ x, ∑ y, (if E x y = true then (1:ℝ) else 0) *
      ((if x ∈ closure E A then (1:ℝ) else 0) * (if y ∈ nbhd E A then (1:ℝ) else 0)) = d * #(closure E A) := by
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [ι]; ring
  rw [h2, h3]
  simp
  ring

theorem boundary_SA {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d) (A : Finset (Fin n)) :
    (#(boundary E (SA E A)) : ℝ) = d * ((#(nbhd E A) : ℝ) - #(closure E A)) := by
  unfold boundary
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, SA_eq_mk, mem_mk_inl, mem_mk_inr,
    adj_inl_inl, adj_inr_inr, adj_inl_inr, adj_inr_inl, and_false, if_false, Finset.sum_const_zero,
    zero_add, add_zero]
  have h1 : ∀ x y : Fin n, ((if x ∈ closure E A ∧ ¬ y ∈ nbhd E A ∧ E x y = true then (1:ℝ) else 0)) = 0 := by
    intro x y
    rw [if_neg]
    rintro ⟨hx, hy, hE⟩
    exact hy ((mem_closure E A x).1 hx y hE)
  simp only [h1, Finset.sum_const_zero, zero_add]
  have h2 : ∀ y : Fin n, ∑ x, (if y ∈ nbhd E A ∧ ¬ x ∈ closure E A ∧ E x y = true then (1:ℝ) else 0)
      = if y ∈ nbhd E A then (d : ℝ) - ∑ x, (if x ∈ closure E A then (1:ℝ) else 0) * ι E x y else 0 := by
    intro y
    by_cases hy : y ∈ nbhd E A
    · simp only [hy, true_and, if_true]
      rw [← sum_ι_col E hreg y, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ closure E A <;> by_cases hE : E x y = true <;> simp [hx, hE, ι]
    · simp [hy]
  simp only [h2]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_sub_distrib, Finset.sum_const]
  have h3 : ∑ y ∈ univ.filter (fun y => y ∈ nbhd E A), ∑ x, (if x ∈ closure E A then (1:ℝ) else 0) * ι E x y
      = d * #(closure E A) := by
    rw [← T1 E hreg A, Finset.sum_filter]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ nbhd E A <;> simp [hy]
  rw [h3]
  have : (univ.filter (fun y => y ∈ nbhd E A)) = nbhd E A := by ext; simp
  rw [this]
  simp [nsmul_eq_mul]
  ring

theorem deficit_cast {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    (deficit E A : ℝ) = (#(nbhd E A) : ℝ) - #(closure E A) := by
  unfold deficit; push_cast; ring

theorem distU2_SA {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d) (hd : 1 ≤ d)
    (ρ : ℝ) (hρ0 : 0 < ρ) (A : Finset (Fin n)) :
    distU2 ρ E d (SA E A) ≤ (deficit E A : ℝ) / ρ := by
  have h := Spec2.dist_sq_le E hreg ρ hρ0 hd (indE (SA E A))
  rw [Q_SA E hreg A, ← deficit_cast] at h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold distU2
  rw [le_div_iff₀ hρ0]
  have : (Metric.infDist (indE (SA E A)) (specSub ρ E d : Set (EuclideanSpace ℝ (V n)))) ^ 2 * ρ * d ≤
      d * (deficit E A : ℝ) := by nlinarith [h]
  nlinarith [this, hd']

theorem lemma_5 {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d)
    (hd : 1 ≤ d) (ρ : ℝ) (hρ0 : 0 < ρ) :
    (∀ A : Finset (Fin n),
      (#(boundary E (SA E A)) : ℝ) =
          dotProduct (indE (SA E A)).ofLp ((lapMat E d).mulVec (indE (SA E A)).ofLp) ∧
        dotProduct (indE (SA E A)).ofLp ((lapMat E d).mulVec (indE (SA E A)).ofLp) =
          (d : ℝ) * (deficit E A : ℝ) ∧
        distU2 ρ E d (SA E A) ≤ (deficit E A : ℝ) / ρ ∧
        IsMaxIndep E (MA E A) ∧
        (#(MA E A) : ℤ) = (n : ℤ) - deficit E A ∧
        ∀ J : Finset (V n), IsIndep E J → leftPart J = A → J ⊆ MA E A) ∧
    (∀ I : Finset (V n), IsMaxIndep E I →
      IsClosedLeft E (leftPart I) ∧ MA E (leftPart I) = I) ∧
    (∀ A A' : Finset (Fin n), IsClosedLeft E A → IsClosedLeft E A' → MA E A = MA E A' →
      A = A') := by
  refine ⟨fun A => ?_, fun I hI => ⟨closed_of_max E I hI, max_eq_MA E I hI⟩,
    fun A A' hA hA' h => MA_inj E A A' hA hA' h⟩
  refine ⟨?_, ?_, distU2_SA E hreg hd ρ hρ0 A, MA_maximal E A, card_MA E A,
    fun J hJ hA => indep_subset_MA E A J hJ hA⟩
  · rw [boundary_SA E hreg A, Q_SA E hreg A]
  · rw [Q_SA E hreg A, deficit_cast]

end ThreshRankBIS.Dev.L5
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS

theorem chk_lemma_5 {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d)
    (hd : 1 ≤ d) (hn : 0 < n) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∀ A : Finset (Fin n),
      (#(boundary E (SA E A)) : ℝ) =
          dotProduct (indE (SA E A)).ofLp ((lapMat E d).mulVec (indE (SA E A)).ofLp) ∧
        dotProduct (indE (SA E A)).ofLp ((lapMat E d).mulVec (indE (SA E A)).ofLp) =
          (d : ℝ) * (deficit E A : ℝ) ∧
        distU2 ρ E d (SA E A) ≤ (deficit E A : ℝ) / ρ ∧
        IsMaxIndep E (MA E A) ∧
        (#(MA E A) : ℤ) = (n : ℤ) - deficit E A ∧
        ∀ J : Finset (V n), IsIndep E J → leftPart J = A → J ⊆ MA E A) ∧
    (∀ I : Finset (V n), IsMaxIndep E I →
      IsClosedLeft E (leftPart I) ∧ MA E (leftPart I) = I) ∧
    (∀ A A' : Finset (Fin n), IsClosedLeft E A → IsClosedLeft E A' → MA E A = MA E A' →
      A = A') :=
  Dev.L5.lemma_5 E hreg hd ρ hρ0

end ThreshRankBIS
end

theorem solution : type_of% @ThreshRankBIS.chk_lemma_5 := @ThreshRankBIS.chk_lemma_5
