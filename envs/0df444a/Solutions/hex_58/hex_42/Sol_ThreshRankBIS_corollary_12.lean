-- Prove2me | solution 1 for ThreshRankBIS.corollary_12
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:48:43.94731+00:00
-- url     : https://prove2.me/submissions/b308fb96-3cf7-4092-8940-c7e46cef2905

import Mathlib
import Definitions.hex_03.hex_6a.Def_ThreshRankBIS_closure
import Definitions.hex_69.hex_c5.Def_ThreshRankBIS_hardcoreZ
import Definitions.hex_c3.hex_c2.Def_ThreshRankBIS_thresholdRank
import Definitions.hex_a3.hex_c9.Def_ThreshRankBIS_SatisfiesEq7
import Definitions.hex_04.hex_35.Def_ThreshRankBIS_mWeight
import Theorems.hex_e9.hex_2c.Thm_ThreshRankBIS_eq_16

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

def rightPart {n : ℕ} (J : Finset (V n)) : Finset (Fin n) :=
  univ.filter (fun y => Sum.inr y ∈ J)

theorem card_mk {n : ℕ} (A B : Finset (Fin n)) : #(mk A B) = #A + #B := by
  unfold mk
  rw [card_union_of_disjoint]
  · simp
  · rw [disjoint_left]; intro v hv hv'
    simp only [mem_map] at hv hv'
    obtain ⟨a, _, rfl⟩ := hv
    obtain ⟨b, _, h⟩ := hv'
    simp at h

theorem mk_leftPart_rightPart {n : ℕ} (J : Finset (V n)) : mk (leftPart J) (rightPart J) = J := by
  ext v; rcases v with x | y <;> simp [mk, leftPart, rightPart]

theorem leftPart_mk {n : ℕ} (A B : Finset (Fin n)) : leftPart (mk A B) = A := by
  ext x; simp [mk, leftPart]

theorem rightPart_mk {n : ℕ} (A B : Finset (Fin n)) : rightPart (mk A B) = B := by
  ext x; simp [mk, rightPart]

theorem mem_nbhd {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (y : Fin n) :
    y ∈ nbhd E A ↔ ∃ x ∈ A, E x y = true := by simp [nbhd]

theorem indep_mk_iff {n : ℕ} (E : Fin n → Fin n → Bool) (A B : Finset (Fin n)) :
    IsIndep E (mk A B) ↔ B ⊆ univ \ nbhd E A := by
  rw [isIndep_iff]
  constructor
  · intro h y hy
    simp only [mem_sdiff, mem_univ, true_and, mem_nbhd]
    rintro ⟨x, hx, hE⟩
    have := h x y (by simp [mk, hx]) (by simp [mk, hy]); simp_all
  · intro h x y hx hy
    have hy' := h (by simpa [mk] using hy)
    simp only [mem_sdiff, mem_univ, true_and, mem_nbhd, not_exists, not_and] at hy'
    have hx' : x ∈ A := by simpa [mk] using hx
    simpa using hy' x hx'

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

theorem mem_mk_inl {n : ℕ} (A B : Finset (Fin n)) (x : Fin n) : (Sum.inl x : V n) ∈ L4.mk A B ↔ x ∈ A := by
  simp [L4.mk]

theorem mem_mk_inr {n : ℕ} (A B : Finset (Fin n)) (y : Fin n) : (Sum.inr y : V n) ∈ L4.mk A B ↔ y ∈ B := by
  simp [L4.mk]

theorem SA_eq_mk {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    SA E A = L4.mk (closure E A) (nbhd E A) := rfl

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

end ThreshRankBIS.Dev.Spec1
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Spec2
open ThreshRankBIS ThreshRankBIS.Dev.Basic ThreshRankBIS.Dev.Spec1
open scoped Classical

end ThreshRankBIS.Dev.Spec2
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.L5
open ThreshRankBIS ThreshRankBIS.Dev.Basic ThreshRankBIS.Dev.Spec1 ThreshRankBIS.Dev.Comb
open scoped Classical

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

theorem deficit_nonneg {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d) (hd : 1 ≤ d)
    (A : Finset (Fin n)) : (0 : ℝ) ≤ deficit E A := by
  have h := boundary_SA E hreg A
  rw [← deficit_cast] at h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have : (0 : ℝ) ≤ d * (deficit E A : ℝ) := by rw [← h]; positivity
  exact nonneg_of_mul_nonneg_right this hd'

end ThreshRankBIS.Dev.L5
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Cor12
open ThreshRankBIS ThreshRankBIS.Dev.Basic ThreshRankBIS.Dev.L4

theorem rank_pos {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d) (hn : 0 < n)
    (ρ : ℝ) (hρ : 0 < ρ) : 1 ≤ thresholdRank ρ E d := by
  have hA := adjMat_isHermitian E
  have hne : Nonempty (V n) := ⟨Sum.inl ⟨0, hn⟩⟩
  have hv : (adjMat E).mulVec (fun _ => (1:ℝ)) = (d:ℝ) • (fun _ => (1:ℝ)) := by
    ext u
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
    exact ThreshRankBIS.Dev.Spec1.deg_eq E hreg u
  have hmem : (d:ℝ) ∈ spectrum ℝ (adjMat E) := by
    rw [← Matrix.spectrum_toLin']
    refine Module.End.HasEigenvalue.mem_spectrum ?_
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun _ => (1:ℝ)) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; exact hv
    · intro h
      have := congrFun h (Sum.inl ⟨0, hn⟩)
      simp at this
  rw [hA.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨i, hi⟩ := hmem
  unfold thresholdRank
  refine Fintype.card_pos_iff.2 ⟨⟨i, ?_⟩⟩
  have hi' : (adjMat_isHermitian E).eigenvalues i = d := hi
  rw [hi']
  have : 0 ≤ ρ * (d:ℝ) := by positivity
  nlinarith

theorem tail_eq {n : ℕ} (E : Fin n → Fin n → Bool) (T : ℤ) (lam : ℝ) :
    Ztail E T lam = ∑ A ∈ univ.filter (fun A : Finset (Fin n) => T ≤ deficit E A),
      lam ^ #A * (1 + lam) ^ (n - #(nbhd E A)) := by
  classical
  unfold Ztail
  have h1 : ∑ I ∈ univ.filter (fun I : Finset (V n) => IsIndep E I ∧ T ≤ deficit E (leftPart I)),
        lam ^ #I =
      ∑ p ∈ (univ.filter (fun A : Finset (Fin n) => T ≤ deficit E A)).sigma
          (fun A => (univ \ nbhd E A).powerset), lam ^ (#p.1 + #p.2) := by
    refine Finset.sum_bij' (fun I _ => ⟨leftPart I, rightPart I⟩) (fun p _ => mk p.1 p.2) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      simp only [mem_filter, mem_univ, true_and] at hI
      simp only [mem_sigma, mem_filter, mem_univ, mem_powerset, true_and]
      refine ⟨hI.2, ?_⟩
      rw [← indep_mk_iff, mk_leftPart_rightPart]; exact hI.1
    · rintro ⟨A, B⟩ hp
      simp only [mem_sigma, mem_filter, mem_univ, mem_powerset, true_and] at hp
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨(indep_mk_iff E A B).2 hp.2, ?_⟩
      rw [leftPart_mk]; exact hp.1
    · intro I _; exact mk_leftPart_rightPart I
    · rintro ⟨A, B⟩ _; simp [leftPart_mk, rightPart_mk]
    · intro I _
      rw [← ThreshRankBIS.Dev.L4.card_mk, mk_leftPart_rightPart]
  rw [h1, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun A _ => ?_
  have := Finset.sum_pow_mul_eq_add_pow lam 1 (univ \ nbhd E A)
  have hc : #(univ \ nbhd E A) = n - #(nbhd E A) := by
    rw [card_sdiff_of_subset (subset_univ _)]; simp
  rw [hc] at this
  rw [add_comm 1 lam, ← this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  simp [pow_add]

theorem hardcore_ge {n : ℕ} (E : Fin n → Fin n → Bool) (lam : ℝ) (hlam : 0 ≤ lam) :
    (1 + lam) ^ n ≤ hardcoreZ E lam := by
  classical
  unfold hardcoreZ
  have h1 : (1 + lam) ^ n = ∑ I ∈ (univ : Finset (Finset (Fin n))).image (fun B => mk ∅ B), lam ^ #I := by
    rw [sum_image]
    · have := Finset.sum_pow_mul_eq_add_pow lam 1 (univ : Finset (Fin n))
      simp only [one_pow, mul_one, card_univ, Fintype.card_fin, powerset_univ] at this
      rw [add_comm, ← this]
      refine sum_congr rfl (fun B _ => ?_)
      rw [ThreshRankBIS.Dev.L4.card_mk]; simp
    · intro a _ b _ h
      have := congrArg rightPart h
      rwa [rightPart_mk, rightPart_mk] at this
  rw [h1]
  refine sum_le_sum_of_subset_of_nonneg (fun I hI => ?_) (fun _ _ _ => pow_nonneg hlam _)
  rw [mem_image] at hI
  obtain ⟨B, _, rfl⟩ := hI
  rw [mem_filter]
  refine ⟨mem_univ _, (indep_mk_iff E ∅ B).2 (fun y _ => ?_)⟩
  simp [mem_nbhd]

theorem tail_bound {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d) (hd : 1 ≤ d)
    (T : ℤ) (lam B : ℝ) (hlam : 0 < lam) (hB : 0 ≤ B)
    (hm : ∀ w t : ℕ, T ≤ (t:ℤ) → t ≤ n → mWeight E lam w t ≤ B) :
    Ztail E T lam ≤ ((n:ℝ) + 1) ^ 2 * B * (1 + lam) ^ n := by
  classical
  have hq : (0:ℝ) < 1 + lam := by linarith
  set P := ((range (n+1)) ×ˢ (range (n+1))).filter (fun p => T ≤ (p.2:ℤ)) with hP
  have hmain : Ztail E T lam ≤ ∑ p ∈ P, mWeight E lam p.1 p.2 * (1 + lam) ^ n := by
    rw [tail_eq]
    have hdef : ∀ A : Finset (Fin n), 0 ≤ deficit E A := by
      intro A
      have := ThreshRankBIS.Dev.L5.deficit_nonneg E hreg hd A
      exact_mod_cast this
    have h1 : ∀ A ∈ univ.filter (fun A : Finset (Fin n) => T ≤ deficit E A),
        lam ^ #A * (1 + lam) ^ (n - #(nbhd E A)) ≤
          ∑ p ∈ P, if A ∈ Hwt E p.1 p.2 then
            ((1 + lam) ^ p.1)⁻¹ * lam ^ #A * (1 + lam) ^ n else 0 := by
      intro A hA
      rw [mem_filter] at hA
      set w := #(nbhd E A) with hw
      set t := (deficit E A).toNat with ht
      have htc : (t:ℤ) = deficit E A := Int.toNat_of_nonneg (hdef A)
      have hwn : w ≤ n := by
        rw [hw]; simpa using card_le_univ (nbhd E A)
      have htw : t ≤ w := by
        have : deficit E A ≤ w := by
          unfold deficit; rw [← hw]; omega
        omega
      have hp : (w, t) ∈ P := by
        rw [hP, mem_filter, mem_product, mem_range, mem_range]
        exact ⟨⟨by omega, by omega⟩, by show T ≤ (t:ℤ); rw [htc]; exact hA.2⟩
      have hmem : A ∈ Hwt E w t := by
        rw [Hwt, mem_filter]
        refine ⟨mem_univ _, by rw [hw], ?_⟩
        rw [htc]; unfold deficit; rw [← hw]; ring
      have h2 := single_le_sum (f := fun p : ℕ × ℕ => if A ∈ Hwt E p.1 p.2 then
          ((1 + lam) ^ p.1)⁻¹ * lam ^ #A * (1 + lam) ^ n else 0)
        (fun p _ => by split_ifs <;> positivity) hp
      refine le_trans (le_of_eq ?_) h2
      simp only [if_pos hmem]
      have e : (1 + lam) ^ n = (1 + lam) ^ w * (1 + lam) ^ (n - w) := by
        rw [← pow_add, Nat.add_sub_cancel' hwn]
      rw [e]
      field_simp
    refine (sum_le_sum h1).trans ?_
    rw [sum_comm]
    refine sum_le_sum (fun p _ => ?_)
    unfold mWeight
    rw [sum_ite_mem, mul_sum, sum_mul]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => by positivity)
  refine hmain.trans ?_
  have h3 : ∀ p ∈ P, mWeight E lam p.1 p.2 * (1 + lam) ^ n ≤ B * (1 + lam) ^ n := by
    intro p hp
    rw [hP, mem_filter, mem_product, mem_range, mem_range] at hp
    exact mul_le_mul_of_nonneg_right (hm p.1 p.2 hp.2 (by omega)) (by positivity)
  refine (sum_le_sum h3).trans ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hB) (by positivity)
  have : #P ≤ (n+1) * (n+1) := by
    refine (card_filter_le _ _).trans (le_of_eq ?_)
    rw [card_product, card_range]
  have : (#P : ℝ) ≤ ((n+1) * (n+1) : ℕ) := by exact_mod_cast this
  refine this.trans (le_of_eq ?_)
  push_cast; ring

/-- the cutoff is bounded when the list size obeys the randomized bound -/
theorem cut_le (c0 : ℝ) (hc0 : 0 < c0) (a c : ℝ) (hc : 0 < c) (n d K : ℕ) (hn : 0 < n)
    (k : ℝ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (β : ℝ) (hβ : β = 1 / 16 ∨ β = ε / 4)
    (hK : (K : ℝ) ≤ c0 * (2 : ℝ) ^ (c0 * k) * (2 * (n : ℝ)) ^ c0 * Real.log (2 / β)) :
    (cutoffT n d K a c ε : ℝ) ≤
      (3 * (n : ℝ) * Real.exp (-(a * d)) +
        (30 + 4 * c0) * (k + Real.log (n / ε))) / c + 1 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  set v := 3 * (n : ℝ) * Real.exp (-(a * d)) with hv
  set ℓ := Real.log (n / ε) with hℓ
  have hln : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hle : Real.log ε ≤ 0 := Real.log_nonpos hε.le hε1
  have hℓ' : ℓ = Real.log n - Real.log ε := Real.log_div hn0.ne' hε.ne'
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ)); linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have hl16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
  have hkey : Real.log (4 * K * ((n : ℝ) + 1) ^ 2 / ε) ≤ (30 + 4 * c0) * (k + ℓ) := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · rw [h0]
      simp only [CharP.cast_eq_zero, mul_zero, zero_mul, zero_div, Real.log_zero]
      have : 0 ≤ k + ℓ := by linarith
      positivity
    have hK0 : (0:ℝ) < K := by exact_mod_cast h0
    have hβ0 : 0 < β := by rcases hβ with h | h <;> rw [h] <;> positivity
    have hβ4 : β ≤ 1/4 := by rcases hβ with h | h <;> rw [h] <;> linarith
    have h2β : 8 ≤ 2 / β := by
      rw [le_div_iff₀ hβ0]; linarith
    have hlog2β : 0 < Real.log (2 / β) := Real.log_pos (by linarith)
    have hlb : Real.log (2/β) ≤ 5 * Real.log 2 - Real.log ε := by
      rcases hβ with h | h
      · have e : (2:ℝ) / β = 2^5 := by rw [h]; norm_num
        rw [e, Real.log_pow]; push_cast; linarith
      · have e : (2:ℝ) / β = 2^3 / ε := by rw [h]; field_simp; ring
        rw [e, Real.log_div (by positivity) hε.ne', Real.log_pow]; push_cast; linarith
    have hllb : Real.log (Real.log (2/β)) ≤ Real.log (2/β) := by
      have := Real.log_le_sub_one_of_pos hlog2β; linarith
    have hlc : Real.log c0 ≤ c0 := by
      have := Real.log_le_sub_one_of_pos hc0; linarith
    have hlK : Real.log K ≤ Real.log c0 + (c0 * k) * Real.log 2 + c0 * Real.log (2 * n) +
        Real.log (Real.log (2/β)) := by
      have h := Real.log_le_log hK0 hK
      have p1 : (0:ℝ) < (2:ℝ) ^ (c0 * k) := Real.rpow_pos_of_pos two_pos _
      have p2 : (0:ℝ) < (2 * (n:ℝ)) ^ c0 := Real.rpow_pos_of_pos (by positivity) _
      rw [Real.log_mul (mul_pos (mul_pos hc0 p1) p2).ne' hlog2β.ne',
        Real.log_mul (mul_pos hc0 p1).ne' p2.ne', Real.log_mul hc0.ne' p1.ne',
        Real.log_rpow two_pos, Real.log_rpow (by positivity)] at h
      exact h
    have hl2n : Real.log (2 * n) = Real.log 2 + Real.log n :=
      Real.log_mul two_ne_zero hn0.ne'
    have hln1 : Real.log ((n:ℝ)+1) ≤ Real.log 2 + Real.log n := by
      rw [← hl2n]; exact Real.log_le_log (by positivity) (by linarith)
    have hsplit : Real.log (4 * K * ((n : ℝ) + 1) ^ 2 / ε) =
        Real.log 4 + Real.log K + 2 * Real.log ((n:ℝ)+1) - Real.log ε := by
      rw [Real.log_div (by positivity) hε.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_mul four_ne_zero hK0.ne', Real.log_pow]
      push_cast; ring
    rw [hsplit]
    have hk0 : 0 ≤ k := by linarith
    have a1 : (c0 * k) * Real.log 2 ≤ c0 * k := by
      have := mul_le_mul_of_nonneg_left hl2 (mul_nonneg hc0.le hk0); linarith
    have a2 : c0 * Real.log (2 * n) ≤ c0 * k + c0 * Real.log n := by
      rw [hl2n, mul_add]
      have : c0 * Real.log 2 ≤ c0 * k := mul_le_mul_of_nonneg_left (by linarith) hc0.le
      linarith
    have a3 : c0 * Real.log n ≤ c0 * ℓ := mul_le_mul_of_nonneg_left (by linarith) hc0.le
    have a4 : c0 ≤ c0 * k := by
      have := mul_le_mul_of_nonneg_left hk hc0.le; linarith
    have a5 : 0 ≤ c0 * ℓ := mul_nonneg hc0.le hℓ0
    have a6 : 0 ≤ c0 * k := mul_nonneg hc0.le hk0
    have e : (30 + 4 * c0) * (k + ℓ) = 30 * k + 30 * ℓ + 4 * (c0 * k) + 4 * (c0 * ℓ) := by ring
    rw [e]
    have : Real.log K ≤ 3 * (c0 * k) + c0 * ℓ + (5 - Real.log ε) := by
      linarith
    linarith
  unfold cutoffT
  rw [← hv]
  have h1 : (((min ((n : ℤ) + 1) ⌈(v + Real.log (4 * K * ((n : ℝ) + 1) ^ 2 / ε)) / c⌉ : ℤ)) : ℝ) ≤
      (v + Real.log (4 * K * ((n : ℝ) + 1) ^ 2 / ε)) / c + 1 :=
    (Int.cast_le.2 (min_le_right _ _)).trans (Int.ceil_lt_add_one _).le
  refine h1.trans ?_
  gcongr

end ThreshRankBIS.Dev.Cor12

set_option maxHeartbeats 600000 in
open ThreshRankBIS ThreshRankBIS.Dev.Cor12 in
theorem ThreshRankBIS.chk_corollary_12 (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (lam0 : ℝ) (hlam0 : 0 < lam0) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
      (∀ {n d : ℕ} (E : Fin n → Fin n → Bool), IsRegular E d → 1 ≤ d → 0 < n →
        ∀ 𝒞 : Finset (Finset (V n)), SatisfiesEq7 ρ E 𝒞 →
        ∀ lam : ℝ, lam0 ≤ lam → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          Ztail E (cutoffT n d #𝒞 a c ε) lam ≤ (ε / 4) * (1 + lam) ^ n ∧
            (ε / 4) * (1 + lam) ^ n ≤ (ε / 4) * hardcoreZ E lam) ∧
      (∀ c0 : ℝ, 0 < c0 → ∃ C1 : ℝ, 0 < C1 ∧
        ∀ {n d : ℕ} (E : Fin n → Fin n → Bool), IsRegular E d → 1 ≤ d → 0 < n →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ β : ℝ, (β = 1 / 16 ∨ β = ε / 4) → ∀ K : ℕ,
          (K : ℝ) ≤ c0 * (2 : ℝ) ^ (c0 * thresholdRank ρ E d) * (2 * (n : ℝ)) ^ c0 *
            Real.log (2 / β) →
          (cutoffT n d K a c ε : ℝ) ≤
            C1 * (thresholdRank ρ E d + n * Real.exp (-(a * d)) + Real.log (n / ε))) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ c0 : ℝ, 0 < c0 → ∃ C1 : ℝ, 0 < C1 ∧
        ∀ {n d : ℕ} (E : Fin n → Fin n → Bool), IsRegular E d → 1 ≤ d → 0 < n →
          C * Real.log ((n : ℝ) + 1) ≤ d →
          3 * (n : ℝ) * Real.exp (-(a * d)) ≤ 1 ∧
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ β : ℝ, (β = 1 / 16 ∨ β = ε / 4) → ∀ K : ℕ,
            (K : ℝ) ≤ c0 * (2 : ℝ) ^ (c0 * thresholdRank ρ E d) * (2 * (n : ℝ)) ^ c0 *
              Real.log (2 / β) →
            (cutoffT n d K a c ε : ℝ) ≤ C1 * (thresholdRank ρ E d + Real.log (n / ε))) := by
  classical
  obtain ⟨a, c, θ, ha, hc, hθ0, hθ, h16⟩ := ThreshRankBIS.eq_16 ρ hρ0 hρ1 lam0 hlam0
  refine ⟨a, c, ha, hc, ?_, ?_, ?_⟩
  · intro n d E hreg hd hn 𝒞 h7 lam hlam ε hε hε1
    have hlp : 0 < lam := lt_of_lt_of_le hlam0 hlam
    refine ⟨?_, mul_le_mul_of_nonneg_left (hardcore_ge E lam hlp.le) (by positivity)⟩
    have hne : 𝒞.Nonempty := by
      have hcl : IsClosedLeft E (∅ : Finset (Fin n)) := by
        unfold IsClosedLeft closure
        rw [filter_eq_empty_iff]
        intro x _ h
        have h1 : (univ.filter (fun y => E x y = true)).Nonempty := by
          rw [← card_pos, hreg.1 x]; omega
        obtain ⟨y, hy⟩ := h1
        have : y ∈ nbhd E {x} := by simpa [nbhd] using (mem_filter.1 hy).2
        have := h this
        simp [nbhd] at this
      obtain ⟨C, hC, _⟩ := h7 ∅ hcl
      exact ⟨C, hC⟩
    have hK : (1:ℝ) ≤ #𝒞 := by exact_mod_cast hne.card_pos
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    set K := #𝒞 with hKdef
    set v := 3 * (n : ℝ) * Real.exp (-(a * d)) with hv
    have hv0 : 0 ≤ v := by positivity
    set X := 4 * (K:ℝ) * ((n : ℝ) + 1) ^ 2 / ε with hX
    have hX1 : 1 < X := by
      rw [hX, lt_div_iff₀ hε]
      have h2 : (1:ℝ) ≤ ((n:ℝ)+1)^2 := one_le_pow₀ (by linarith)
      have h3 : (1:ℝ) * 1 ≤ K * ((n:ℝ)+1)^2 := mul_le_mul hK h2 zero_le_one (by positivity)
      nlinarith
    have hL : 0 < Real.log X := Real.log_pos hX1
    set T := cutoffT n d K a c ε with hT
    have hTdef : T = min ((n:ℤ)+1) ⌈(v + Real.log X) / c⌉ := rfl
    have hceil : 0 < ⌈(v + Real.log X) / c⌉ := Int.ceil_pos.2 (div_pos (by linarith) hc)
    have hb := tail_bound E hreg hd T lam (ε / (4 * ((n:ℝ)+1)^2)) hlp (by positivity)
      (fun w t hTt htn => by
        have ht1 : 1 ≤ t := by
          have : 0 < T := by rw [hTdef]; exact lt_min (by positivity) hceil
          omega
        have hTc : ⌈(v + Real.log X) / c⌉ ≤ (t:ℤ) := by
          rw [hTdef] at hTt
          rcases min_le_iff.1 hTt with h | h
          · omega
          · exact h
        have hct : v + Real.log X ≤ c * t := by
          have := Int.ceil_le.1 hTc
          rw [div_le_iff₀ hc] at this
          push_cast at this
          linarith
        have h := h16 E hreg hd hn 𝒞 h7 lam hlam w t ht1
        refine (h.1.trans h.2).trans ?_
        have e : 3 * (n:ℝ) * Real.exp (-(a * d)) = v := rfl
        rw [e, ← hKdef]
        have h2 : Real.exp (v - c * t) ≤ X⁻¹ := by
          rw [← Real.exp_log (inv_pos.2 (lt_trans one_pos hX1)), Real.exp_le_exp, Real.log_inv]
          linarith
        refine (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans (le_of_eq ?_)
        have hK0 : (K:ℝ) ≠ 0 := by positivity
        rw [hX]; field_simp)
    refine hb.trans (le_of_eq ?_)
    have : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp
  · intro c0 hc0
    refine ⟨(3 + (30 + 4 * c0)) / c + 1, by positivity, ?_⟩
    intro n d E hreg hd hn ε hε hε1 β hβ K hK
    have hk : (1:ℝ) ≤ thresholdRank ρ E d := by exact_mod_cast rank_pos E hreg hn ρ hρ0
    have h := cut_le c0 hc0 a c hc n d K hn _ hk ε hε hε1 β hβ hK
    set k : ℝ := (thresholdRank ρ E d : ℝ)
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hℓ : 0 ≤ Real.log (n / ε) := Real.log_nonneg (by
      rw [le_div_iff₀ hε]; linarith)
    set ℓ := Real.log (n / ε)
    set W := (n:ℝ) * Real.exp (-(a * d)) with hW
    have hW0 : 0 ≤ W := by positivity
    have e3 : 3 * (n:ℝ) * Real.exp (-(a * d)) = 3 * W := by rw [hW]; ring
    rw [e3] at h
    refine h.trans ?_
    have h1 : (3 * W + (30 + 4 * c0) * (k + ℓ)) ≤ (3 + (30 + 4 * c0)) * (k + W + ℓ) := by
      have : 0 ≤ (30 + 4 * c0) * W := by positivity
      nlinarith
    have h2 := div_le_div_of_nonneg_right h1 hc.le
    have e : ((3 + (30 + 4 * c0)) / c + 1) * (k + W + ℓ) =
        (3 + (30 + 4 * c0)) * (k + W + ℓ) / c + (k + W + ℓ) := by ring
    rw [e]
    linarith
  · refine ⟨2 / a, by positivity, fun c0 hc0 => ⟨(1 + (30 + 4 * c0)) / c + 1, by positivity, ?_⟩⟩
    intro n d E hreg hd hn hC
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hv : 3 * (n : ℝ) * Real.exp (-(a * d)) ≤ 1 := by
      have h1 : 2 * Real.log ((n:ℝ)+1) ≤ a * d := by
        have := mul_le_mul_of_nonneg_left hC ha.le
        have e : a * (2 / a * Real.log ((n:ℝ)+1)) = 2 * Real.log ((n:ℝ)+1) := by
          field_simp
        linarith
      have h2 : Real.exp (-(a * d)) ≤ (((n:ℝ)+1)^2)⁻¹ := by
        rw [← Real.exp_log (show (0:ℝ) < (((n:ℝ)+1)^2)⁻¹ by positivity), Real.exp_le_exp,
          Real.log_inv, Real.log_pow]
        push_cast; linarith
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith
    refine ⟨hv, ?_⟩
    intro ε hε hε1 β hβ K hK
    have hk : (1:ℝ) ≤ thresholdRank ρ E d := by exact_mod_cast rank_pos E hreg hn ρ hρ0
    have h := cut_le c0 hc0 a c hc n d K hn _ hk ε hε hε1 β hβ hK
    set k : ℝ := (thresholdRank ρ E d : ℝ)
    have hℓ : 0 ≤ Real.log (n / ε) := Real.log_nonneg (by
      rw [le_div_iff₀ hε]; linarith)
    set ℓ := Real.log (n / ε)
    refine h.trans ?_
    have h1 : (3 * (n : ℝ) * Real.exp (-(a * d)) + (30 + 4 * c0) * (k + ℓ)) ≤
        (1 + (30 + 4 * c0)) * (k + ℓ) := by
      nlinarith
    have h2 := div_le_div_of_nonneg_right h1 hc.le
    have e : ((1 + (30 + 4 * c0)) / c + 1) * (k + ℓ) =
        (1 + (30 + 4 * c0)) * (k + ℓ) / c + (k + ℓ) := by ring
    rw [e]
    linarith
end

theorem solution : type_of% @ThreshRankBIS.chk_corollary_12 := @ThreshRankBIS.chk_corollary_12
