-- Prove2me | solution 1 for NetPriceDisc.Random.lemma_5_5_ii
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T00:16:17.861361+00:00
-- url     : https://prove2.me/submissions/0614c3d6-dce6-468e-8aaf-8113eba43ad9

import Theorems.hex_1e.hex_8a.Thm_NetPriceDisc_Random_netp_lowimage
import Theorems.hex_e5.hex_c3.Thm_NetPriceDisc_Random_netp_singleswap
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

def Dw {n k : ℕ} (w : Fin k → Bool) (v : Fin (k + 1) → Fin n) : ℕ :=
  (Finset.univ.image (arcsOf w v)).card

lemma Dw_le {n k : ℕ} (w : Fin k → Bool) (v : Fin (k + 1) → Fin n) : Dw w v ≤ k := by
  unfold Dw
  calc _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := by simp

lemma Dw_inj {n k : ℕ} (w : Fin k → Bool) (v : Fin (k + 1) → Fin n)
    (hv : Function.Injective v) : Dw w v = k := by
  unfold Dw
  have : Function.Injective (arcsOf w v) := by
    intro s t h
    unfold arcsOf at h
    have hs := s.isLt
    have ht := t.isLt
    apply Fin.ext
    by_cases ws : w s <;> by_cases wt : w t <;> simp only [ws, wt, if_true, if_false, Bool.false_eq_true, Prod.mk.injEq] at h <;>
      (have e1 := hv h.1; have e2 := hv h.2; rw [Fin.ext_iff] at e1 e2; simp at e1 e2; omega)
  rw [Finset.card_image_of_injective _ this]; simp

lemma pt_ineq {n k : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (w : Fin k → Bool)
    (v : Fin (k + 1) → Fin n) :
    (if ∀ t : Fin k, v t.castSucc ≠ v t.succ then q ^ Dw w v else 0)
      - (if ∀ t : Fin k, v t.castSucc ≠ v t.succ then q ^ Dw (fun _ => false) v else 0)
    ≤ (if (∀ t : Fin k, v t.castSucc ≠ v t.succ) ∧ (Finset.univ.image v).card + 1 ≤ k then
        q ^ Dw w v else 0)
      + (if (∀ t : Fin k, v t.castSucc ≠ v t.succ) ∧ (Finset.univ.image v).card = k ∧
          Dw w v < k then q ^ Dw w v else 0) := by
  by_cases hnr : ∀ t : Fin k, v t.castSucc ≠ v t.succ
  · rw [if_pos hnr, if_pos hnr]
    have hnr' : (∀ t : Fin k, v t.castSucc ≠ v t.succ) = True := eq_true hnr
    simp only [hnr', true_and]
    have hc : (Finset.univ.image v).card ≤ k + 1 := by
      calc _ ≤ (Finset.univ : Finset (Fin (k+1))).card := Finset.card_image_le
        _ = k + 1 := by simp
    have h1 : 0 ≤ q ^ Dw w v := pow_nonneg hq0 _
    have h2 : 0 ≤ q ^ Dw (fun _ => false) v := pow_nonneg hq0 _
    by_cases hlow : (Finset.univ.image v).card + 1 ≤ k
    · simp only [hlow, if_true]
      have : ¬ (Finset.univ.image v).card = k := by omega
      simp only [this, false_and, if_false]; linarith
    · simp only [hlow, if_false, zero_add]
      by_cases hk : (Finset.univ.image v).card = k
      · simp only [hk, true_and]
        by_cases hd : Dw w v < k
        · simp only [hd, if_true]; linarith
        · simp only [hd, if_false]
          have e : Dw w v = k := le_antisymm (Dw_le w v) (not_lt.1 hd)
          have : q ^ Dw w v ≤ q ^ Dw (fun _ => false) v := by
            rw [e]; exact pow_le_pow_of_le_one hq0 hq1 (Dw_le _ v)
          linarith
      · simp only [hk, false_and, if_false]
        have hcard : (Finset.univ.image v).card = k + 1 := by omega
        have hinj : Function.Injective v := by
          have := (Finset.card_image_iff (s := (Finset.univ : Finset (Fin (k+1)))) (f := v)).1
            (by rw [hcard]; simp)
          intro a b hab; exact this (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) hab
        rw [Dw_inj w v hinj, Dw_inj _ v hinj]; linarith
  · simp [hnr]

lemma flip_sum {k : ℕ} (a b : Fin k) (hab : a ≠ b) :
    ∑ w : Fin k → Bool, (if w a = w b then (0 : ℝ) else 1) = 2 ^ (k - 1) := by
  have hk : 1 ≤ k := by have := a.isLt; omega
  let e : Equiv (Fin k → Bool) (Fin k → Bool) :=
    ⟨fun w => Function.update w a (!w a), fun w => Function.update w a (!w a),
      fun w => by simp, fun w => by simp⟩
  have h1 : ∑ w : Fin k → Bool, (if w a = w b then (0 : ℝ) else 1)
      = ∑ w : Fin k → Bool, (if e w a = e w b then (0 : ℝ) else 1) :=
    (Equiv.sum_comp e (fun w => if w a = w b then (0 : ℝ) else 1)).symm
  have h2 : ∀ w : Fin k → Bool, (if w a = w b then (0 : ℝ) else 1) + (if e w a = e w b then (0 : ℝ) else 1) = 1 := by
    intro w
    have : e w a = !w a := by simp [e]
    have h3 : e w b = w b := by simp [e, Function.update_of_ne hab.symm]
    rw [this, h3]
    cases w a <;> cases w b <;> simp
  have h4 : ∑ w : Fin k → Bool, ((if w a = w b then (0 : ℝ) else 1) + (if e w a = e w b then (0 : ℝ) else 1))
      = 2 ^ k := by
    simp_rw [h2]; simp
  rw [Finset.sum_add_distrib, ← h1] at h4
  have : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  linarith

lemma sum_changes {k : ℕ} (hk : 1 ≤ k) :
    ∑ w : Fin k → Bool, (∑ s : Fin k, if h : s.val + 1 < k then
      (if w s = w ⟨s.val + 1, h⟩ then (0 : ℝ) else 1) else 0) = ((k : ℝ) - 1) * 2 ^ (k - 1) := by
  rw [Finset.sum_comm]
  have : ∀ s : Fin k, ∑ w : Fin k → Bool, (if h : s.val + 1 < k then
      (if w s = w ⟨s.val + 1, h⟩ then (0 : ℝ) else 1) else 0)
      = if s.val + 1 < k then (2 : ℝ) ^ (k - 1) else 0 := by
    intro s
    by_cases h : s.val + 1 < k
    · simp only [h, dif_pos, if_true]
      exact flip_sum s ⟨s.val + 1, h⟩ (by intro e; have := congrArg Fin.val e; simp at this)
    · simp [h]
  simp_rw [this]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i + 1 < k then (2 : ℝ) ^ (k - 1) else 0) k]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ]
  have : ∀ i ∈ Finset.range m, (if i + 1 < m + 1 then (2 : ℝ) ^ (m + 1 - 1) else 0) = 2 ^ m := by
    intro i hi; have := Finset.mem_range.1 hi; simp [this]
  rw [Finset.sum_congr rfl this]
  simp

theorem main (n k : ℕ) (q : ℝ) (hk1 : 1 ≤ k) (hkn : k < n)
    (hq0 : 1 / ((n : ℝ) - k + 1) ≤ q) (hq1 : q < 1) :
    erExpect n q (fun G => walks (G + Gᵀ) k) - 2 ^ k * erExpect n q (fun G => walks G k) ≤
      ((k : ℝ) - 1) * 2 ^ (k - 1) * (n.descFactorial k : ℝ) * q ^ (k - 1) +
        ((k : ℝ) - 1) ^ k * 2 ^ k * (n.descFactorial (k - 1) : ℝ) * q ^ ((k : ℤ) - 2) := by
  have hqpos : 0 ≤ q := le_trans (by
    have : (0:ℝ) < (n : ℝ) - k + 1 := by
      have : (k : ℝ) < n := by exact_mod_cast hkn
      linarith
    positivity) hq0
  rw [erExpect_walksH]
  have h2k : (2:ℝ) ^ k * erExpect n q (fun G => walks G k) =
      ∑ _w : Fin k → Bool, erExpect n q (fun G => walks G k) := by simp
  rw [h2k]
  simp_rw [erExpect_walks]
  rw [← Finset.sum_sub_distrib]
  set B2 : ℝ := ((k : ℝ) - 1) ^ k * (n.descFactorial (k - 1) : ℝ) * q ^ ((k : ℤ) - 2) with hB2
  set X : ℝ := (n.descFactorial k : ℝ) * q ^ (k - 1) with hX
  have hw : ∀ w : Fin k → Bool, ((∑ v : Fin (k + 1) → Fin n,
        (if ∀ t : Fin k, v t.castSucc ≠ v t.succ then
          q ^ (Finset.univ.image (fun t : Fin k =>
            if w t then (v t.succ, v t.castSucc) else (v t.castSucc, v t.succ))).card else 0))
      - ∑ v : Fin (k + 1) → Fin n,
        (if ∀ t : Fin k, v t.castSucc ≠ v t.succ then
          q ^ (Finset.univ.image (fun t : Fin k => (v t.castSucc, v t.succ))).card else 0))
      ≤ ((∑ s : Fin k, if h : s.val + 1 < k then (if w s = w ⟨s.val + 1, h⟩ then (0 : ℝ) else 1)
        else 0) * X + B2) := by
    intro w
    have c1 := NetPriceDisc.Random.netp_lowimage n k q hk1 hkn hq0 hq1.le w
    have c2 := NetPriceDisc.Random.netp_singleswap n k q hqpos hq1.le w
    rw [← hB2] at c1
    rw [hX]
    have c2' := c2
    rw [mul_assoc] at c2'
    rw [← Finset.sum_sub_distrib]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (k + 1) → Fin n)))
      (fun v _ => pt_ineq q hqpos hq1.le w v)
    rw [Finset.sum_add_distrib] at this
    have hf : ∀ v : Fin (k + 1) → Fin n, Dw (fun _ => false) v =
        (Finset.univ.image (fun t : Fin k => (v t.castSucc, v t.succ))).card := by
      intro v; unfold Dw; congr 2
    simp only [hf] at this
    unfold Dw arcsOf at this
    linarith
  calc _ ≤ ∑ w : Fin k → Bool, ((∑ s : Fin k, if h : s.val + 1 < k then
          (if w s = w ⟨s.val + 1, h⟩ then (0 : ℝ) else 1) else 0) * X + B2) :=
        Finset.sum_le_sum (fun w _ => hw w)
    _ = ((k : ℝ) - 1) * 2 ^ (k - 1) * X + 2 ^ k * B2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_changes hk1]; simp
    _ = _ := by rw [hX, hB2]; ring

end NetPriceDisc.Random

theorem solution (n k : ℕ) (q : ℝ) (hk1 : 1 ≤ k) (hkn : k < n)
    (hq0 : 1 / ((n : ℝ) - k + 1) ≤ q) (hq1 : q < 1) :
    NetPriceDisc.Random.erExpect n q (fun G => NetPriceDisc.Random.walks (G + Gᵀ) k) -
        2 ^ k * NetPriceDisc.Random.erExpect n q (fun G => NetPriceDisc.Random.walks G k) ≤
      ((k : ℝ) - 1) * 2 ^ (k - 1) * (n.descFactorial k : ℝ) * q ^ (k - 1) +
        ((k : ℝ) - 1) ^ k * 2 ^ k * (n.descFactorial (k - 1) : ℝ) * q ^ ((k : ℤ) - 2) :=
  NetPriceDisc.Random.main n k q hk1 hkn hq0 hq1
