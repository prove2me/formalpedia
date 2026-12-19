-- Prove2me | solution 1 for NetPriceDisc.Random.lemma_5_5_i
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T17:19:43.420534+00:00
-- url     : https://prove2.me/submissions/9ad8afdd-ba50-4b2c-9b7f-800a0f79f6b5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_31.hex_ad.Thm_NetPriceDisc_Random_netp_word_ineq
import Mathlib
import Definitions.hex_0c.hex_42.Def_NetPriceDisc_Random_Model
set_option autoImplicit false
open Matrix
namespace NetPriceDisc.Random

lemma sum_superset {α : Type} [DecidableEq α] (q : ℝ) (O T : Finset α) (hT : T ⊆ O) :
    ∑ S ∈ O.powerset, q ^ S.card * (1 - q) ^ (O.card - S.card) * (if T ⊆ S then (1:ℝ) else 0)
      = q ^ T.card := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have himg : O.powerset.filter (fun S => T ⊆ S) = (O \ T).powerset.image (fun R => T ∪ R) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hSO, hTS⟩
      refine ⟨S \ T, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_sdiff] at hx ⊢
        exact ⟨hSO hx.1, hx.2⟩
      · exact Finset.union_sdiff_of_subset hTS
    · rintro ⟨R, hR, rfl⟩
      refine ⟨Finset.union_subset hT (hR.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  rw [himg, Finset.sum_image]
  · have : ∀ R ∈ (O \ T).powerset, q ^ (T ∪ R).card * (1 - q) ^ (O.card - (T ∪ R).card)
        = q ^ T.card * (q ^ R.card * (1 - q) ^ ((O \ T).card - R.card)) := by
      intro R hR
      rw [Finset.mem_powerset] at hR
      have hd : Disjoint T R := by
        rw [Finset.disjoint_left]
        intro x hxT hxR
        have := hR hxR
        simp only [Finset.mem_sdiff] at this
        exact this.2 hxT
      rw [Finset.card_union_of_disjoint hd]
      have h1 : (O \ T).card = O.card - T.card := Finset.card_sdiff_of_subset hT
      have h2 : R.card ≤ (O \ T).card := Finset.card_le_card hR
      have h3 : O.card - (T.card + R.card) = (O \ T).card - R.card := by omega
      rw [h3, pow_add]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]
    simp
  · intro R hR R' hR' h
    replace hR := Finset.mem_powerset.1 (Finset.mem_coe.1 hR)
    replace hR' := Finset.mem_powerset.1 (Finset.mem_coe.1 hR')
    have hd : Disjoint T R := by
      rw [Finset.disjoint_left]
      intro x hxT hxR
      have := hR hxR
      simp only [Finset.mem_sdiff] at this
      exact this.2 hxT
    have hd' : Disjoint T R' := by
      rw [Finset.disjoint_left]
      intro x hxT hxR
      have := hR' hxR
      simp only [Finset.mem_sdiff] at this
      exact this.2 hxT
    have := congrArg (fun S => S \ T) h
    simp only [Finset.union_sdiff_left, hd.sdiff_eq_right, hd'.sdiff_eq_right] at this
    exact this

lemma pow_mulVec_ones {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (i : Fin n) :
    (A ^ k *ᵥ ones n) i = ∑ v : Fin (k + 1) → Fin n,
      if v 0 = i then ∏ t : Fin k, A (v t.castSucc) (v t.succ) else 0 := by
  induction k generalizing i with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp]
    simp [ones, Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have : (A *ᵥ (A ^ k *ᵥ ones n)) i = ∑ j, A i j * (A ^ k *ᵥ ones n) j := rfl
    rw [this]
    simp_rw [ih]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← (Fin.consEquiv (fun _ : Fin (k + 2) => Fin n)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl (fun u _ => ?_)
      simp only [if_true]
      rw [Fin.prod_univ_succ]
      simp
    · intro b _ hb
      simp [hb]
    · simp

lemma walks_expand {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    walks A k = ∑ v : Fin (k + 1) → Fin n, ∏ t : Fin k, A (v t.castSucc) (v t.succ) := by
  unfold walks
  simp only [dotProduct, ones, one_mul, pow_mulVec_ones]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp

lemma walks_H_expand {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    walks (G + Gᵀ) k = ∑ v : Fin (k + 1) → Fin n, ∑ w : Fin k → Bool, ∏ t : Fin k,
      (if w t then G (v t.succ) (v t.castSucc) else G (v t.castSucc) (v t.succ)) := by
  rw [walks_expand]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset Bool))
    (fun t b => if b then G (v t.succ) (v t.castSucc) else G (v t.castSucc) (v t.succ))
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  refine Finset.prod_congr rfl (fun t _ => ?_)
  simp [Matrix.add_apply, add_comm]

lemma erExpect_prod {n : ℕ} (q : ℝ) (k : ℕ) (a : Fin k → Fin n × Fin n) :
    erExpect n q (fun G => ∏ t : Fin k, G (a t).1 (a t).2)
      = if (∀ t, (a t).1 ≠ (a t).2) then q ^ (Finset.univ.image a).card else 0 := by
  classical
  unfold erExpect
  have h1 : ∀ S : Finset (Fin n × Fin n),
      (∏ t : Fin k, adjOf S (a t).1 (a t).2) = if (Finset.univ.image a) ⊆ S then 1 else 0 := by
    intro S
    simp only [adjOf]
    rw [Finset.prod_boole]
    simp [Finset.image_subset_iff]
  simp_rw [h1]
  by_cases hd : ∀ t, (a t).1 ≠ (a t).2
  · rw [if_pos hd]
    have hT : Finset.univ.image a ⊆ (Finset.univ : Finset (Fin n)).offDiag := by
      intro x hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hx
      simpa [Finset.mem_offDiag] using hd t
    rw [← sum_superset q _ _ hT]
  · rw [if_neg hd]
    refine Finset.sum_eq_zero (fun S hS => ?_)
    push_neg at hd
    obtain ⟨t, ht⟩ := hd
    have hS' := Finset.mem_powerset.1 hS
    have : ¬ (Finset.univ.image a ⊆ S) := by
      intro hsub
      have h2 := hS' (hsub (Finset.mem_image_of_mem a (Finset.mem_univ t)))
      simp [Finset.mem_offDiag, ht] at h2
    rw [if_neg this, mul_zero]

lemma erExpect_sum {n : ℕ} (q : ℝ) {ι : Type} (s : Finset ι)
    (F : ι → Matrix (Fin n) (Fin n) ℝ → ℝ) :
    erExpect n q (fun G => ∑ i ∈ s, F i G) = ∑ i ∈ s, erExpect n q (F i) := by
  unfold erExpect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

def arcsOf {n k : ℕ} (w : Fin k → Bool) (v : Fin (k + 1) → Fin n) (t : Fin k) : Fin n × Fin n :=
  if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ)

lemma erExpect_walksH {n : ℕ} (q : ℝ) (k : ℕ) :
    erExpect n q (fun G => walks (G + Gᵀ) k) =
      ∑ w : Fin k → Bool, ∑ v : Fin (k + 1) → Fin n,
        (if ∀ t : Fin k, v t.castSucc ≠ v t.succ then
          q ^ (Finset.univ.image (fun t : Fin k =>
            if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ))).card else 0) := by
  simp_rw [walks_H_expand]
  rw [erExpect_sum]
  simp_rw [erExpect_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun v _ => ?_))
  have h : (fun G : Matrix (Fin n) (Fin n) ℝ => ∏ t : Fin k,
      (if w t then G (v t.succ) (v t.castSucc) else G (v t.castSucc) (v t.succ)))
      = fun G => ∏ t : Fin k, G (arcsOf w v t).1 (arcsOf w v t).2 := by
    funext G
    refine Finset.prod_congr rfl (fun t _ => ?_)
    unfold arcsOf
    split_ifs <;> rfl
  rw [h, erExpect_prod]
  have h2 : (∀ t : Fin k, (arcsOf w v t).1 ≠ (arcsOf w v t).2) ↔
      (∀ t : Fin k, v t.castSucc ≠ v t.succ) := by
    refine forall_congr' (fun t => ?_)
    unfold arcsOf
    split_ifs <;> simp [ne_comm]
  have h3 : (fun t : Fin k => if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ))
      = arcsOf w v := rfl
  simp only [h3]
  simp only [h2]

lemma erExpect_walks {n : ℕ} (q : ℝ) (k : ℕ) :
    erExpect n q (fun G => walks G k) =
      ∑ v : Fin (k + 1) → Fin n,
        (if ∀ t : Fin k, v t.castSucc ≠ v t.succ then
          q ^ (Finset.univ.image (fun t : Fin k => (v t.castSucc, v t.succ))).card else 0) := by
  simp_rw [walks_expand]
  rw [erExpect_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [erExpect_prod (a := fun t : Fin k => (v t.castSucc, v t.succ))]

end NetPriceDisc.Random

theorem solution (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    2 ^ k * NetPriceDisc.Random.erExpect n q (fun G => NetPriceDisc.Random.walks G k) ≤
      NetPriceDisc.Random.erExpect n q
        (fun G => NetPriceDisc.Random.walks (G + Matrix.transpose G) k) := by
  rw [NetPriceDisc.Random.erExpect_walksH]
  have h2 : (2:ℝ) ^ k = ∑ _w : Fin k → Bool, (1:ℝ) := by simp
  rw [h2, Finset.sum_mul]
  refine Finset.sum_le_sum (fun w _ => ?_)
  rw [one_mul, NetPriceDisc.Random.erExpect_walks]
  exact NetPriceDisc.Random.netp_word_ineq n k q hq0 hq1 w
