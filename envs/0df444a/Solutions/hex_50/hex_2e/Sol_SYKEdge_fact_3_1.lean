-- Prove2me | solution 1 for SYKEdge.fact_3_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:12:52.674487+00:00
-- url     : https://prove2.me/submissions/ec7d1f50-37c6-489b-95e1-beef61085b81

import Mathlib
import Definitions.hex_45.hex_9a.Def_SYKEdge_Johnson
open Matrix

open SYKEdge

namespace P2M_502efe9c

/-- inclusion matrix: rows `b`-sets, columns `a`-sets -/
def Inc (n a b : ℕ) : Matrix (KSet n b) (KSet n a) ℂ := fun S A => if A.1 ⊆ S.1 then 1 else 0

lemma card_between {n : ℕ} (A S : Finset (Fin n)) (hAS : A ⊆ S) (t : ℕ) (ht : A.card ≤ t) :
    (Finset.univ.filter (fun B : KSet n t => A ⊆ B.1 ∧ B.1 ⊆ S)).card =
      (S.card - A.card).choose (t - A.card) := by
  rw [← Finset.card_sdiff_of_subset hAS, ← Finset.card_powersetCard]
  apply Finset.card_bij (fun B _ => B.1 \ A)
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.sdiff_subset_sdiff hB.2 le_rfl, by rw [Finset.card_sdiff_of_subset hB.1, B.2]⟩
  · intro B hB B' hB' h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB hB'
    apply Subtype.ext
    rw [← Finset.sdiff_union_of_subset hB.1, ← Finset.sdiff_union_of_subset hB'.1]
    rw [h]
  · intro E hE
    rw [Finset.mem_powersetCard] at hE
    have hdisj : Disjoint E A := Finset.disjoint_of_subset_left hE.1 Finset.sdiff_disjoint
    refine ⟨⟨E ∪ A, by rw [Finset.card_union_of_disjoint hdisj, hE.2]; omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.subset_union_right, Finset.union_subset (hE.1.trans Finset.sdiff_subset) hAS⟩
    · exact Finset.union_sdiff_cancel_right hdisj

lemma sum_ind_eq_card {n t : ℕ} (p : KSet n t → Prop) [DecidablePred p] :
    (∑ B : KSet n t, if p B then (1 : ℂ) else 0) = ((Finset.univ.filter p).card : ℂ) := by
  rw [Finset.sum_boole]

lemma Inc_self (n a : ℕ) : Inc n a a = 1 := by
  ext S A
  simp only [Inc, Matrix.one_apply]
  by_cases h : S = A
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro hAS
    apply h
    exact (Subtype.ext (Finset.eq_of_subset_of_card_le hAS (by rw [A.2, S.2]))).symm

lemma Inc_mul (n j t k : ℕ) (hjt : j ≤ t) :
    Inc n t k * Inc n j t = (((k - j).choose (t - j) : ℕ) : ℂ) • Inc n j k := by
  classical
  ext S A
  simp only [Matrix.mul_apply, Inc, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hrw : ∀ B : KSet n t, (if A.1 ⊆ B.1 then (if B.1 ⊆ S.1 then (1 : ℂ) else 0) else 0) =
      if (A.1 ⊆ B.1 ∧ B.1 ⊆ S.1) then 1 else 0 := by
    intro B; by_cases h1 : A.1 ⊆ B.1 <;> by_cases h2 : B.1 ⊆ S.1 <;> simp [h1, h2]
  simp only [hrw, sum_ind_eq_card]
  by_cases hAS : A.1 ⊆ S.1
  · rw [if_pos hAS, card_between A.1 S.1 hAS t (by rw [A.2]; exact hjt), A.2, S.2]
  · rw [if_neg hAS]
    norm_cast
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B _ hB
    exact hAS (hB.1.trans hB.2)

lemma Inc_mul_T (n j t k : ℕ) (hjt : j ≤ t) :
    (Inc n j t)ᵀ * (Inc n t k)ᵀ = (((k - j).choose (t - j) : ℕ) : ℂ) • (Inc n j k)ᵀ := by
  rw [← Matrix.transpose_mul, Inc_mul n j t k hjt, Matrix.transpose_smul]

lemma johnsonM_eq (n k t : ℕ) : johnsonM n k t = Inc n t k * (Inc n t k)ᵀ := by
  classical
  ext S T
  simp only [johnsonM, Matrix.mul_apply, Matrix.transpose_apply, Inc, mul_ite, mul_one, mul_zero]
  have hrw : ∀ B : KSet n t, (if B.1 ⊆ T.1 then (if B.1 ⊆ S.1 then (1 : ℂ) else 0) else 0) =
      if (∅ ⊆ B.1 ∧ B.1 ⊆ S.1 ∩ T.1) then 1 else 0 := by
    intro B; by_cases h1 : B.1 ⊆ T.1 <;> by_cases h2 : B.1 ⊆ S.1 <;>
      simp [h1, h2, Finset.subset_inter_iff]
  simp only [hrw, sum_ind_eq_card]
  rw [card_between ∅ (S.1 ∩ T.1) (Finset.empty_subset _) t (by simp)]
  simp

lemma comm_zero (n : ℕ) : (Inc n 0 1)ᵀ * Inc n 0 1 = (n : ℂ) • 1 := by
  classical
  ext A B
  have hA : A.1 = ∅ := Finset.card_eq_zero.1 A.2
  have hB : B.1 = ∅ := Finset.card_eq_zero.1 B.2
  have hAB : A = B := Subtype.ext (hA.trans hB.symm)
  subst hAB
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Inc, hA, Finset.empty_subset, if_true,
    mul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
  simp [Fintype.card_finset_len]

lemma comm_succ (n k : ℕ) :
    (Inc n (k + 1) (k + 2))ᵀ * Inc n (k + 1) (k + 2) =
      Inc n k (k + 1) * (Inc n k (k + 1))ᵀ + ((n : ℂ) - 2 * (k + 1)) • 1 := by
  classical
  ext A B
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Inc, mul_ite, mul_one,
    mul_zero, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hrw1 : ∀ S : KSet n (k + 2), (if B.1 ⊆ S.1 then (if A.1 ⊆ S.1 then (1 : ℂ) else 0) else 0) =
      if (A.1 ∪ B.1 ⊆ S.1 ∧ S.1 ⊆ Finset.univ) then 1 else 0 := by
    intro S; by_cases h1 : A.1 ⊆ S.1 <;> by_cases h2 : B.1 ⊆ S.1 <;>
      simp [h1, h2, Finset.union_subset_iff]
  have hrw2 : ∀ C : KSet n k, (if C.1 ⊆ B.1 then (if C.1 ⊆ A.1 then (1 : ℂ) else 0) else 0) =
      if (∅ ⊆ C.1 ∧ C.1 ⊆ A.1 ∩ B.1) then 1 else 0 := by
    intro C; by_cases h1 : C.1 ⊆ A.1 <;> by_cases h2 : C.1 ⊆ B.1 <;>
      simp [h1, h2, Finset.subset_inter_iff]
  simp only [hrw1, hrw2, sum_ind_eq_card]
  rw [card_between ∅ (A.1 ∩ B.1) (Finset.empty_subset _) k (by simp)]
  simp only [Finset.card_empty, Nat.sub_zero]
  have hcard := Finset.card_union_add_card_inter A.1 B.1
  rw [A.2, B.2] at hcard
  have hle : (A.1 ∩ B.1).card ≤ k + 1 := by
    have := Finset.card_le_card (Finset.inter_subset_left : A.1 ∩ B.1 ⊆ A.1); omega
  have hAn : k + 1 ≤ n := by
    have := Finset.card_le_univ A.1; simp only [Fintype.card_fin] at this; omega
  by_cases hAB : A = B
  · subst hAB
    simp only [Finset.inter_self, Finset.union_self, A.2, if_true]
    rw [card_between A.1 Finset.univ (Finset.subset_univ _) (k + 2) (by omega)]
    simp only [Finset.card_univ, Fintype.card_fin, A.2]
    rw [show k + 2 - (k + 1) = 1 by omega, Nat.choose_one_right, Nat.choose_succ_self_right]
    push_cast [Nat.cast_sub hAn]
    ring
  · rw [if_neg hAB, add_zero]
    have hlt : (A.1 ∩ B.1).card < k + 1 := by
      rcases Nat.lt_or_ge (A.1 ∩ B.1).card (k + 1) with h | h
      · exact h
      · exfalso
        apply hAB
        have h1 : A.1 ∩ B.1 = A.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [A.2]; exact h)
        have h2 : A.1 ∩ B.1 = B.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [B.2]; exact h)
        exact Subtype.ext (h1.symm.trans h2)
    rcases Nat.lt_or_ge (A.1 ∩ B.1).card k with h | h
    · -- union too big: no `S`
      rw [Nat.choose_eq_zero_of_lt h]
      norm_cast
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S _ hS
      have := Finset.card_le_card hS.1
      rw [S.2] at this
      omega
    · have hk : (A.1 ∩ B.1).card = k := by omega
      rw [hk, Nat.choose_self]
      rw [card_between (A.1 ∪ B.1) Finset.univ (Finset.subset_univ _) (k + 2) (by omega)]
      rw [show k + 2 - (A.1 ∪ B.1).card = 0 by omega, Nat.choose_zero_right]


/-- harmonic functions on `j`-sets -/
noncomputable def harm (n : ℕ) : (j : ℕ) → Submodule ℂ (KSet n j → ℂ)
  | 0 => ⊤
  | j + 1 => LinearMap.ker (Matrix.mulVecLin (Inc n j (j + 1))ᵀ)

lemma harm_succ_iff {n j : ℕ} {h : KSet n (j + 1) → ℂ} :
    h ∈ harm n (j + 1) ↔ (Inc n j (j + 1))ᵀ *ᵥ h = 0 := by
  simp only [harm, LinearMap.mem_ker, Matrix.mulVecLin_apply]

lemma stepA (n j : ℕ) (h : KSet n j → ℂ) (hh : h ∈ harm n j) :
    ∀ m, j ≤ m → (Inc n m (m + 1))ᵀ *ᵥ (Inc n j (m + 1) *ᵥ h) =
      ((n : ℂ) - m - j) • (Inc n j m *ᵥ h) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Inc_self, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    cases j with
    | zero =>
      rw [comm_zero, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp
    | succ j' =>
      rw [comm_succ, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, harm_succ_iff.1 hh,
        Matrix.mulVec_zero, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec]
      congr 1
      push_cast
      ring
  | succ m hm ih =>
    have hR1 := Inc_mul n j (m + 1) (m + 2) (by omega)
    have hR2 := Inc_mul n j m (m + 1) hm
    have e1 : (((m + 2 - j).choose (m + 1 - j) : ℕ) : ℂ) = ((m + 2 - j : ℕ) : ℂ) := by
      rw [show m + 2 - j = (m + 1 - j) + 1 by omega, Nat.choose_succ_self_right]
    have e2 : (((m + 1 - j).choose (m - j) : ℕ) : ℂ) = ((m + 1 - j : ℕ) : ℂ) := by
      rw [show m + 1 - j = (m - j) + 1 by omega, Nat.choose_succ_self_right]
    rw [e1] at hR1
    rw [e2] at hR2
    have hc : ((m + 2 - j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 2 - j ≠ 0)
    apply smul_right_injective _ hc
    simp only
    calc ((m + 2 - j : ℕ) : ℂ) • ((Inc n (m + 1) (m + 1 + 1))ᵀ *ᵥ (Inc n j (m + 1 + 1) *ᵥ h))
        = (Inc n (m + 1) (m + 2))ᵀ *ᵥ ((Inc n (m + 1) (m + 2) * Inc n j (m + 1)) *ᵥ h) := by
          rw [hR1, Matrix.smul_mulVec, Matrix.mulVec_smul]
      _ = ((Inc n (m + 1) (m + 2))ᵀ * Inc n (m + 1) (m + 2)) *ᵥ (Inc n j (m + 1) *ᵥ h) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Inc n m (m + 1) * (Inc n m (m + 1))ᵀ + ((n : ℂ) - 2 * (m + 1)) • 1) *ᵥ
            (Inc n j (m + 1) *ᵥ h) := by
          rw [comm_succ]
      _ = Inc n m (m + 1) *ᵥ ((Inc n m (m + 1))ᵀ *ᵥ (Inc n j (m + 1) *ᵥ h)) +
            ((n : ℂ) - 2 * (m + 1)) • (Inc n j (m + 1) *ᵥ h) := by
          rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = Inc n m (m + 1) *ᵥ (((n : ℂ) - m - j) • (Inc n j m *ᵥ h)) +
            ((n : ℂ) - 2 * (m + 1)) • (Inc n j (m + 1) *ᵥ h) := by
          rw [ih]
      _ = ((n : ℂ) - m - j) • ((Inc n m (m + 1) * Inc n j m) *ᵥ h) +
            ((n : ℂ) - 2 * (m + 1)) • (Inc n j (m + 1) *ᵥ h) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      _ = ((m + 2 - j : ℕ) : ℂ) • (((n : ℂ) - ((m + 1 : ℕ) : ℂ) - j) • (Inc n j (m + 1) *ᵥ h)) := by
          rw [hR2, Matrix.smul_mulVec, smul_smul, smul_smul, ← add_smul]
          congr 1
          push_cast [Nat.cast_sub (by omega : j ≤ m + 2), Nat.cast_sub (by omega : j ≤ m + 1)]
          ring

lemma stepB (n j t : ℕ) (h : KSet n j → ℂ) (hh : h ∈ harm n j) (hjt : j ≤ t) :
    ∀ k, t ≤ k → k + j ≤ n → (Inc n t k)ᵀ *ᵥ (Inc n j k *ᵥ h) =
      (((n - t - j).choose (k - t) : ℕ) : ℂ) • (Inc n j t *ᵥ h) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    rw [Inc_self, Matrix.transpose_one, Matrix.one_mulVec, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, one_smul]
  | succ k hk ih =>
    intro hkn
    have ih' := ih (by omega)
    have hT := Inc_mul_T n t k (k + 1) hk
    have e1 : (((k + 1 - t).choose (k - t) : ℕ) : ℂ) = ((k + 1 - t : ℕ) : ℂ) := by
      rw [show k + 1 - t = (k - t) + 1 by omega, Nat.choose_succ_self_right]
    rw [e1] at hT
    have hA := stepA n j h hh k (by omega)
    have hc : ((k + 1 - t : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + 1 - t ≠ 0)
    apply smul_right_injective _ hc
    simp only
    have hch := Nat.choose_succ_right_eq (n - t - j) (k - t)
    rw [show n - t - j - (k - t) = n - k - j by omega, show k - t + 1 = k + 1 - t by omega] at hch
    calc ((k + 1 - t : ℕ) : ℂ) • ((Inc n t (k + 1))ᵀ *ᵥ (Inc n j (k + 1) *ᵥ h))
        = ((Inc n t k)ᵀ * (Inc n k (k + 1))ᵀ) *ᵥ (Inc n j (k + 1) *ᵥ h) := by
          rw [hT, Matrix.smul_mulVec]
      _ = (Inc n t k)ᵀ *ᵥ ((Inc n k (k + 1))ᵀ *ᵥ (Inc n j (k + 1) *ᵥ h)) := by
          rw [← Matrix.mulVec_mulVec]
      _ = (Inc n t k)ᵀ *ᵥ (((n : ℂ) - k - j) • (Inc n j k *ᵥ h)) := by rw [hA]
      _ = ((n : ℂ) - k - j) • ((((n - t - j).choose (k - t) : ℕ) : ℂ) • (Inc n j t *ᵥ h)) := by
          rw [Matrix.mulVec_smul, ih']
      _ = ((k + 1 - t : ℕ) : ℂ) • ((((n - t - j).choose (k + 1 - t) : ℕ) : ℂ) •
            (Inc n j t *ᵥ h)) := by
          rw [smul_smul, smul_smul]
          congr 1
          have hch' : (((n - t - j).choose (k + 1 - t) * (k + 1 - t) : ℕ) : ℂ) =
              (((n - t - j).choose (k - t) * (n - k - j) : ℕ) : ℂ) := by rw [hch]
          have e3 : ((n - k - j : ℕ) : ℂ) = (n : ℂ) - k - j := by
            rw [Nat.sub_sub, Nat.cast_sub (by omega), Nat.cast_add]; ring
          rw [Nat.cast_mul, Nat.cast_mul, e3] at hch'
          linear_combination -hch'

lemma harm_down (n j t : ℕ) (h : KSet n j → ℂ) (hh : h ∈ harm n j) (htj : t < j) :
    (Inc n t j)ᵀ *ᵥ h = 0 := by
  cases j with
  | zero => omega
  | succ j' =>
    have hT := Inc_mul_T n t j' (j' + 1) (by omega)
    have e1 : (((j' + 1 - t).choose (j' - t) : ℕ) : ℂ) = ((j' + 1 - t : ℕ) : ℂ) := by
      rw [show j' + 1 - t = (j' - t) + 1 by omega, Nat.choose_succ_self_right]
    rw [e1] at hT
    have hc : ((j' + 1 - t : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : j' + 1 - t ≠ 0)
    apply smul_right_injective _ hc
    simp only [smul_zero]
    rw [← Matrix.smul_mulVec, ← hT, ← Matrix.mulVec_mulVec, harm_succ_iff.1 hh, Matrix.mulVec_zero]

lemma stepC (n j t k : ℕ) (h : KSet n j → ℂ) (hh : h ∈ harm n j) (htj : t < j) (hjk : j ≤ k)
    (hkn : k + j ≤ n) : (Inc n t k)ᵀ *ᵥ (Inc n j k *ᵥ h) = 0 := by
  have hT := Inc_mul_T n t j k htj.le
  have hB := stepB n j j h hh le_rfl k hjk hkn
  have hc : (((k - t).choose (j - t) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  apply smul_right_injective _ hc
  simp only [smul_zero]
  rw [← Matrix.smul_mulVec, ← hT, ← Matrix.mulVec_mulVec, hB, Inc_self, Matrix.one_mulVec,
    Matrix.mulVec_smul, harm_down n j t h hh htj, smul_zero]


lemma harm_zero (n : ℕ) : harm n 0 = ⊤ := rfl

lemma star_Inc_mulVec (n a b : ℕ) (h : KSet n a → ℂ) :
    star (Inc n a b *ᵥ h) = Inc n a b *ᵥ star h := by
  funext S
  simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, Inc]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  split_ifs <;> simp

lemma dot_Inc (n a b : ℕ) (h : KSet n a → ℂ) (w : KSet n b → ℂ) :
    star (Inc n a b *ᵥ h) ⬝ᵥ w = star h ⬝ᵥ ((Inc n a b)ᵀ *ᵥ w) := by
  rw [star_Inc_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- the eigenspaces -/
noncomputable def V (n k j : ℕ) : Submodule ℂ (KSet n k → ℂ) :=
  LinearMap.range ((Inc n j k).mulVecLin ∘ₗ (harm n j).subtype)

lemma mem_V {n k j : ℕ} {v : KSet n k → ℂ} :
    v ∈ V n k j ↔ ∃ h ∈ harm n j, Inc n j k *ᵥ h = v := by
  simp only [V, LinearMap.mem_range, LinearMap.coe_comp, Function.comp_apply,
    Submodule.coe_subtype, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨⟨h, hh⟩, rfl⟩; exact ⟨h, hh, rfl⟩
  · rintro ⟨h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩

lemma orth_lt (n k j j' : ℕ) (hjj : j' < j) (hjk : j ≤ k) (hkn : k + j ≤ n)
    (v w : KSet n k → ℂ) (hv : v ∈ V n k j) (hw : w ∈ V n k j') : star w ⬝ᵥ v = 0 := by
  obtain ⟨h, hh, rfl⟩ := mem_V.1 hv
  obtain ⟨h', hh', rfl⟩ := mem_V.1 hw
  rw [dot_Inc, stepC n j j' k h hh hjj hjk hkn, dotProduct_zero]

lemma inj (n k j : ℕ) (hjk : j ≤ k) (hkn : k + j ≤ n) :
    Function.Injective ((Inc n j k).mulVecLin ∘ₗ (harm n j).subtype) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hB := stepB n j j x.1 x.2 le_rfl k hjk hkn
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    Matrix.mulVecLin_apply] at hx
  rw [hx, Matrix.mulVec_zero, Inc_self, Matrix.one_mulVec] at hB
  have hc : (((n - j - j).choose (k - j) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  ext1
  exact (smul_eq_zero.1 hB.symm).resolve_left hc

lemma card_KSet (n a : ℕ) : Module.finrank ℂ (KSet n a → ℂ) = n.choose a := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_finset_len, Fintype.card_fin]

lemma finrank_harm (n j : ℕ) : dJ n j ≤ Module.finrank ℂ (harm n j) := by
  cases j with
  | zero =>
    rw [harm_zero, finrank_top, card_KSet]
    simp [dJ]
  | succ j' =>
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (Inc n j' (j' + 1))ᵀ)
    have h2 := Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin (Inc n j' (j' + 1))ᵀ))
    rw [card_KSet] at h1 h2
    simp only [dJ, if_neg (Nat.succ_ne_zero j'), Nat.add_sub_cancel]
    change _ ≤ Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (Inc n j' (j' + 1))ᵀ))
    omega

lemma finrank_V (n k j : ℕ) (hjk : j ≤ k) (hkn : k + j ≤ n) :
    dJ n j ≤ Module.finrank ℂ (V n k j) := by
  rw [V, LinearMap.finrank_range_of_inj (inj n k j hjk hkn)]
  exact finrank_harm n j

lemma sum_dJ (n : ℕ) : ∀ k, 2 * k ≤ n → ∑ j ∈ Finset.range (k + 1), dJ n j = n.choose k
  | 0, _ => by simp [dJ]
  | k + 1, hk => by
    rw [Finset.sum_range_succ, sum_dJ n k (by omega)]
    simp only [dJ, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
    have := Nat.choose_le_succ_of_lt_half_left (show k < n / 2 by omega)
    omega

lemma Inc_zero_mulVec (n k : ℕ) (f : KSet n 0 → ℂ) :
    Inc n 0 k *ᵥ f = fun _ => ∑ A, f A := by
  funext S
  simp only [Matrix.mulVec, dotProduct, Inc]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  rw [if_pos (by rw [Finset.card_eq_zero.1 A.2]; exact Finset.empty_subset _), one_mul]

lemma V_zero (n k : ℕ) : V n k 0 = Submodule.span ℂ {fun _ => (1 : ℂ)} := by
  apply le_antisymm
  · intro v hv
    obtain ⟨h, -, rfl⟩ := mem_V.1 hv
    rw [Inc_zero_mulVec, Submodule.mem_span_singleton]
    exact ⟨∑ A, h A, by funext S; simp⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_V]
    let A₀ : KSet n 0 := ⟨∅, rfl⟩
    refine ⟨fun A => if A = A₀ then 1 else 0, by rw [harm_zero]; exact Submodule.mem_top, ?_⟩
    rw [Inc_zero_mulVec]
    funext S
    simp

lemma eigen (n k j t : ℕ) (hjk : j ≤ k) (htk : t ≤ k) (hkn : 2 * k ≤ n) (v : KSet n k → ℂ)
    (hv : v ∈ V n k j) : johnsonM n k t *ᵥ v = ((muTJ n k t j : ℕ) : ℂ) • v := by
  obtain ⟨h, hh, rfl⟩ := mem_V.1 hv
  rw [johnsonM_eq, ← Matrix.mulVec_mulVec]
  by_cases hjt : j ≤ t
  · rw [stepB n j t h hh hjt k htk (by omega), Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Inc_mul n j t k hjt, Matrix.smul_mulVec, smul_smul, muTJ, if_pos hjt]
    congr 1
    push_cast
    ring
  · rw [stepC n j t k h hh (by omega) hjk (by omega), Matrix.mulVec_zero, muTJ, if_neg hjt]
    simp

/-- the permutation acting on `a`-sets -/
def pmap {n a : ℕ} (σ : Equiv.Perm (Fin n)) : KSet n a ≃ KSet n a where
  toFun A := ⟨A.1.map σ.symm.toEmbedding, by rw [Finset.card_map]; exact A.2⟩
  invFun A := ⟨A.1.map σ.toEmbedding, by rw [Finset.card_map]; exact A.2⟩
  left_inv A := by
    apply Subtype.ext
    simp [Finset.map_map]
  right_inv A := by
    apply Subtype.ext
    simp [Finset.map_map]

lemma Inc_perm (n a b : ℕ) (σ : Equiv.Perm (Fin n)) (f : KSet n a → ℂ) :
    Inc n a b *ᵥ permAct σ f = permAct σ (Inc n a b *ᵥ f) := by
  funext S
  simp only [Matrix.mulVec, dotProduct, permAct, Inc]
  refine Fintype.sum_equiv (pmap σ) _ _ (fun A => ?_)
  simp only [pmap, Equiv.coe_fn_mk, Finset.map_subset_map]

lemma IncT_perm (n a b : ℕ) (σ : Equiv.Perm (Fin n)) (g : KSet n b → ℂ) :
    (Inc n a b)ᵀ *ᵥ permAct σ g = permAct σ ((Inc n a b)ᵀ *ᵥ g) := by
  funext A
  simp only [Matrix.mulVec, dotProduct, permAct, Inc, Matrix.transpose_apply]
  refine Fintype.sum_equiv (pmap σ) _ _ (fun S => ?_)
  simp only [pmap, Equiv.coe_fn_mk, Finset.map_subset_map]

lemma harm_perm (n j : ℕ) (σ : Equiv.Perm (Fin n)) (h : KSet n j → ℂ) (hh : h ∈ harm n j) :
    permAct σ h ∈ harm n j := by
  cases j with
  | zero => rw [harm_zero]; exact Submodule.mem_top
  | succ j' =>
    rw [harm_succ_iff] at hh ⊢
    rw [IncT_perm, hh]
    rfl

lemma V_perm (n k j : ℕ) (σ : Equiv.Perm (Fin n)) (v : KSet n k → ℂ) (hv : v ∈ V n k j) :
    permAct σ v ∈ V n k j := by
  obtain ⟨h, hh, rfl⟩ := mem_V.1 hv
  exact mem_V.2 ⟨permAct σ h, harm_perm n j σ h hh, Inc_perm n j k σ h⟩

/-- the sum map -/
noncomputable def Psi (n k : ℕ) : ((j : Fin (k + 1)) → V n k j) →ₗ[ℂ] (KSet n k → ℂ) :=
  ∑ j : Fin (k + 1), (V n k j).subtype ∘ₗ LinearMap.proj j

lemma Psi_apply (n k : ℕ) (x : (j : Fin (k + 1)) → V n k j) :
    Psi n k x = ∑ j, (x j : KSet n k → ℂ) := by
  simp [Psi]

lemma orth (n k : ℕ) (hk : 2 * k ≤ n) (j j' : Fin (k + 1)) (hne : j ≠ j')
    (v : KSet n k → ℂ) (hv : v ∈ V n k j) (w : KSet n k → ℂ) (hw : w ∈ V n k j') :
    star v ⬝ᵥ w = 0 := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · exact orth_lt n k j' j h (by omega) (by omega) w v hw hv
  · rw [star_dotProduct, orth_lt n k j j' h (by omega) (by omega) v w hv hw, star_zero]

open scoped ComplexOrder in
lemma Psi_inj (n k : ℕ) (hk : 2 * k ≤ n) : Function.Injective (Psi n k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [Psi_apply] at hx
  funext i
  have h1 : star (x i : KSet n k → ℂ) ⬝ᵥ (∑ j, (x j : KSet n k → ℂ)) =
      star (x i : KSet n k → ℂ) ⬝ᵥ (x i : KSet n k → ℂ) := by
    rw [dotProduct_sum]
    refine Finset.sum_eq_single i (fun j _ hji => ?_) (fun hi => absurd (Finset.mem_univ i) hi)
    exact orth n k hk i j (Ne.symm hji) _ (x i).2 _ (x j).2
  rw [hx, dotProduct_zero] at h1
  ext1
  exact dotProduct_star_self_eq_zero.1 h1.symm

end P2M_502efe9c

open P2M_502efe9c in
theorem solution (n k : ℕ) (hk : 2 * k ≤ n) :
    ∃ V : Fin (k + 1) → Submodule ℂ (KSet n k → ℂ),
      (∀ j j' : Fin (k + 1), j ≠ j' → ∀ v ∈ V j, ∀ w ∈ V j', star v ⬝ᵥ w = 0) ∧
      (⨆ j, V j) = ⊤ ∧
      (∀ j : Fin (k + 1), Module.finrank ℂ (V j) = dJ n j) ∧
      V 0 = Submodule.span ℂ {fun _ => (1 : ℂ)} ∧
      (∀ j : Fin (k + 1), ∀ t : ℕ, t ≤ k → ∀ v ∈ V j,
        johnsonM n k t *ᵥ v = ((muTJ n k t j : ℕ) : ℂ) • v) ∧
      (∀ j : Fin (k + 1), ∀ σ : Equiv.Perm (Fin n), ∀ v ∈ V j, permAct σ v ∈ V j) := by
  -- dimension count
  have hle : ∀ j : Fin (k + 1), dJ n j ≤ Module.finrank ℂ (P2M_502efe9c.V n k j) :=
    fun j => finrank_V n k j (by omega) (by omega)
  have hpi : Module.finrank ℂ ((j : Fin (k + 1)) → P2M_502efe9c.V n k j) =
      ∑ j : Fin (k + 1), Module.finrank ℂ (P2M_502efe9c.V n k j) :=
    Module.finrank_pi_fintype ℂ
  have hinj := LinearMap.finrank_le_finrank_of_injective (Psi_inj n k hk)
  rw [hpi, card_KSet] at hinj
  have hsum : ∑ j : Fin (k + 1), dJ n j = n.choose k := by
    rw [Fin.sum_univ_eq_sum_range (fun j => dJ n j), sum_dJ n k hk]
  have hsum_le : ∑ j : Fin (k + 1), dJ n j ≤ ∑ j : Fin (k + 1), Module.finrank ℂ (P2M_502efe9c.V n k j) :=
    Finset.sum_le_sum (fun j _ => hle j)
  have heq : ∑ j : Fin (k + 1), dJ n j = ∑ j : Fin (k + 1), Module.finrank ℂ (P2M_502efe9c.V n k j) := by
    omega
  have hdim : ∀ j : Fin (k + 1), Module.finrank ℂ (P2M_502efe9c.V n k j) = dJ n j := fun j =>
    ((Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).1 heq j (Finset.mem_univ j)).symm
  refine ⟨fun j => P2M_502efe9c.V n k j, fun j j' hne v hv w hw => orth n k hk j j' hne v hv w hw,
    ?_, hdim, ?_, fun j t htk v hv => eigen n k j t (by omega) htk hk v hv,
    fun j σ v hv => V_perm n k j σ v hv⟩
  · -- the sum is everything
    have hrange : LinearMap.range (Psi n k) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj (Psi_inj n k hk), hpi, card_KSet]
      omega
    rw [eq_top_iff, ← hrange]
    rintro y ⟨x, rfl⟩
    rw [Psi_apply]
    exact Submodule.sum_mem _ (fun j _ => Submodule.mem_iSup_of_mem j (x j).2)
  · show P2M_502efe9c.V n k ((0 : Fin (k + 1)) : ℕ) = _
    rw [Fin.val_zero]
    exact V_zero n k
