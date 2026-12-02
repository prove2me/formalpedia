-- Prove2me | solution 1 for SetMultCost.proposition_2_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:07:55.510538+00:00
-- url     : https://prove2.me/submissions/f1b92f7d-50ac-4b41-8b5a-34d544f644ec

import Mathlib
import Definitions.hex_8d.hex_49.Def_SetMultCost_imm
import Definitions.hex_03.hex_67.Def_SetMultCost_relrk
import Definitions.hex_d7.hex_ab.Def_SetMultCost_projection
import Definitions.hex_4c.hex_8f.Def_SetMultCost_IsBalanced

section
/-!
# Proposition 2.6 (q597) -- COMPLETE, no sorry.

PLAN.  Balanced P gives |o_t| <= k, o_t = l*p_t - k*q_t.  Labels: P-part i carries c_i < 2^l, N-part
j carries e_j < 2^k.  U = sum_{i in P} c_i 2^(l p_i), V = sum_{j in N} e_j 2^(k q_j) (two bit-streams).
ABP state after layer t = |U_t - V_t| / 2^(min(l p_t, k q_t)) (< 2^k by balancedness).  rho(i,a,b)
= the unique label c making the transition legal (TR, via Lc/Dl).  A path with all labels exists iff
U = V (sound / complete), and is unique, so the coefficient of the monomial of a labelling is [U = V].
Rows x, columns y < 2^L (L = min(l dP, k dN)) given by base-2^l / base-2^k digits of x / y give an
identity submatrix, hence rank >= 2^L; `bookkeeping` turns this into the stated real bound.
-/

namespace SetMultCost.Dev.P26
open Finset

section Comb
variable {d : ℕ}

def Pn (P : Finset (Fin d)) : Finset ℕ := P.image Fin.val

lemma mem_Pn {P : Finset (Fin d)} {i : ℕ} : i ∈ Pn P ↔ ∃ h : i < d, (⟨i, h⟩ : Fin d) ∈ P := by
  simp only [Pn, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
  · rintro ⟨h, h2⟩; exact ⟨_, h2, rfl⟩

open Classical in
noncomputable def pc (P : Finset (Fin d)) (t : ℕ) : ℕ := ∑ i ∈ range t, if i ∈ Pn P then 1 else 0

noncomputable def qc (P : Finset (Fin d)) (t : ℕ) : ℕ := t - pc P t

open Classical in
lemma pc_succ (P : Finset (Fin d)) (t : ℕ) : pc P (t + 1) = pc P t + if t ∈ Pn P then 1 else 0 := by
  unfold pc; rw [sum_range_succ]

lemma pc_le (P : Finset (Fin d)) (t : ℕ) : pc P t ≤ t := by
  induction t with
  | zero => simp [pc]
  | succ t ih => rw [pc_succ]; split_ifs <;> omega

lemma pc_mono (P : Finset (Fin d)) {s t : ℕ} (h : s ≤ t) : pc P s ≤ pc P t := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => rw [pc_succ]; split_ifs <;> omega

lemma qc_succ_of_mem (P : Finset (Fin d)) {t : ℕ} (h : t ∈ Pn P) : qc P (t + 1) = qc P t := by
  have := pc_le P t
  simp only [qc, pc_succ, if_pos h]; omega

lemma qc_succ_of_not_mem (P : Finset (Fin d)) {t : ℕ} (h : t ∉ Pn P) : qc P (t + 1) = qc P t + 1 := by
  have := pc_le P t
  simp only [qc, pc_succ, if_neg h]; omega

lemma pc_succ_of_mem (P : Finset (Fin d)) {t : ℕ} (h : t ∈ Pn P) : pc P (t + 1) = pc P t + 1 := by
  simp [pc_succ, h]

lemma pc_succ_of_not_mem (P : Finset (Fin d)) {t : ℕ} (h : t ∉ Pn P) : pc P (t + 1) = pc P t := by
  simp [pc_succ, h]

lemma qc_mono (P : Finset (Fin d)) {s t : ℕ} (h : s ≤ t) : qc P s ≤ qc P t := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    by_cases hm : t ∈ Pn P
    · rw [qc_succ_of_mem P hm]; exact ih
    · rw [qc_succ_of_not_mem P hm]; omega

open Classical in
lemma card_P_filter (P : Finset (Fin d)) (t : ℕ) :
    (P.filter fun i => i.1 < t).card = pc P t := by
  have : (P.filter fun i => i.1 < t).image Fin.val = (range t).filter (· ∈ Pn P) := by
    ext i
    simp only [mem_image, mem_filter, mem_range, mem_Pn, Fin.exists_iff]
    constructor
    · rintro ⟨a, h, ⟨ha, hat⟩, rfl⟩; exact ⟨hat, h, ha⟩
    · rintro ⟨hit, h, hP⟩; exact ⟨i, h, ⟨hP, hit⟩, rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective, this, card_filter]
  rfl

open Classical in
lemma card_N_filter (P : Finset (Fin d)) (t : ℕ) (ht : t ≤ d) :
    (Pᶜ.filter fun i => i.1 < t).card = qc P t := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun i : Fin d => i.1 < t) (fun i : Fin d => i ∈ P)
  have hall : (univ.filter fun i : Fin d => i.1 < t).card = t := by
    rw [Fin.card_filter_val_lt]; omega
  have e1 : (univ.filter fun i : Fin d => i.1 < t).filter (fun i => i ∈ P)
      = P.filter fun i => i.1 < t := by ext i; simp [and_comm]
  have e2 : (univ.filter fun i : Fin d => i.1 < t).filter (fun i => ¬ i ∈ P)
      = Pᶜ.filter fun i => i.1 < t := by ext i; simp [and_comm]
  rw [e1, e2, card_P_filter, hall] at hsum
  simp only [qc]; omega

lemma balanced_pc {k ℓ : ℕ} {P : Finset (Fin d)} (hP : IsBalanced k ℓ P) {t : ℕ} (ht : t ≤ d) :
    |(ℓ : ℤ) * pc P t - k * qc P t| ≤ k := by
  have := hP t ht
  rwa [card_P_filter, card_N_filter P t ht] at this

end Comb

section Num
variable {d : ℕ} (k ℓ : ℕ) (P : Finset (Fin d))
open Classical

noncomputable def UP (lab : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ range t, if i ∈ Pn P then lab i * 2 ^ (ℓ * pc P i) else 0

noncomputable def VN (lab : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ range t, if i ∈ Pn P then 0 else lab i * 2 ^ (k * qc P i)

noncomputable def EE (lab : ℕ → ℕ) (t : ℕ) : ℤ := (UP ℓ P lab t : ℤ) - (VN k P lab t : ℤ)

noncomputable def mm (t : ℕ) : ℕ := min (ℓ * pc P t) (k * qc P t)

noncomputable def Lc (t : ℕ) (a : ℕ) : ℤ :=
  (if k * qc P t ≤ ℓ * pc P t then (a : ℤ) else -(a : ℤ)) * 2 ^ (mm k ℓ P t)

noncomputable def Dl (i : ℕ) (c : ℕ) : ℤ :=
  if i ∈ Pn P then (c : ℤ) * 2 ^ (ℓ * pc P i) else -((c : ℤ) * 2 ^ (k * qc P i))

noncomputable def aa (lab : ℕ → ℕ) (t : ℕ) : ℕ :=
  if k * qc P t ≤ ℓ * pc P t then (EE k ℓ P lab t / 2 ^ (mm k ℓ P t)).toNat
  else ((-EE k ℓ P lab t) / 2 ^ (mm k ℓ P t)).toNat

lemma EE_succ (lab : ℕ → ℕ) (t : ℕ) :
    EE k ℓ P lab (t + 1) = EE k ℓ P lab t + Dl k ℓ P t (lab t) := by
  unfold EE UP VN Dl
  rw [sum_range_succ, sum_range_succ]
  by_cases h : t ∈ Pn P <;> simp [h] <;> ring

lemma EE_zero (lab : ℕ → ℕ) : EE k ℓ P lab 0 = 0 := by simp [EE, UP, VN]

lemma UP_lt (lab : ℕ → ℕ) (t : ℕ) (hlab : ∀ i < t, i ∈ Pn P → lab i < 2 ^ ℓ) :
    UP ℓ P lab t < 2 ^ (ℓ * pc P t) := by
  induction t with
  | zero => simp [UP, pc]
  | succ t ih =>
    have ih := ih (fun i hi => hlab i (by omega))
    unfold UP at ih ⊢
    rw [sum_range_succ]
    by_cases h : t ∈ Pn P
    · have hl := hlab t (by omega) h
      rw [if_pos h, pc_succ_of_mem P h, mul_add, mul_one, pow_add]
      have := Nat.mul_le_mul_right (2 ^ (ℓ * pc P t)) (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at this
      linarith
    · rw [if_neg h, pc_succ_of_not_mem P h]; simpa using ih

lemma VN_lt (lab : ℕ → ℕ) (t : ℕ) (hlab : ∀ i < t, i ∉ Pn P → lab i < 2 ^ k) :
    VN k P lab t < 2 ^ (k * qc P t) := by
  induction t with
  | zero => simp [VN, qc, pc]
  | succ t ih =>
    have ih := ih (fun i hi => hlab i (by omega))
    unfold VN at ih ⊢
    rw [sum_range_succ]
    by_cases h : t ∈ Pn P
    · rw [if_pos h, qc_succ_of_mem P h]; simpa using ih
    · have hl := hlab t (by omega) h
      rw [if_neg h, qc_succ_of_not_mem P h, mul_add, mul_one, pow_add]
      have := Nat.mul_le_mul_right (2 ^ (k * qc P t)) (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at this
      linarith

lemma UP_dvd (lab : ℕ → ℕ) {s t : ℕ} (hst : s ≤ t) :
    ((2 : ℤ) ^ (ℓ * pc P s)) ∣ (UP ℓ P lab t : ℤ) - UP ℓ P lab s := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    have : (UP ℓ P lab (t + 1) : ℤ) - UP ℓ P lab s =
        ((UP ℓ P lab t : ℤ) - UP ℓ P lab s) +
          (if t ∈ Pn P then (lab t : ℤ) * 2 ^ (ℓ * pc P t) else 0) := by
      unfold UP; rw [sum_range_succ]; by_cases h : t ∈ Pn P <;> simp [h] <;> ring
    rw [this]
    refine dvd_add ih ?_
    split_ifs
    · exact Dvd.dvd.mul_left (pow_dvd_pow _ (Nat.mul_le_mul_left _ (pc_mono P hst))) _
    · exact dvd_zero _

lemma VN_dvd (lab : ℕ → ℕ) {s t : ℕ} (hst : s ≤ t) :
    ((2 : ℤ) ^ (k * qc P s)) ∣ (VN k P lab t : ℤ) - VN k P lab s := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    have : (VN k P lab (t + 1) : ℤ) - VN k P lab s =
        ((VN k P lab t : ℤ) - VN k P lab s) +
          (if t ∈ Pn P then 0 else (lab t : ℤ) * 2 ^ (k * qc P t)) := by
      unfold VN; rw [sum_range_succ]; by_cases h : t ∈ Pn P <;> simp [h] <;> ring
    rw [this]
    refine dvd_add ih ?_
    split_ifs
    · exact dvd_zero _
    · exact Dvd.dvd.mul_left (pow_dvd_pow _ (Nat.mul_le_mul_left _ (qc_mono P hst))) _

lemma pow_split (a b : ℕ) (h : a ≤ b) : (2 : ℤ) ^ b = 2 ^ a * 2 ^ (b - a) := by
  rw [← pow_add]; congr 1; omega

lemma state_ok (lab : ℕ → ℕ) (hlab : ∀ i < d, lab i < if i ∈ Pn P then 2 ^ ℓ else 2 ^ k)
    (hv : UP ℓ P lab d = VN k P lab d) {t : ℕ} (ht : t ≤ d)
    (hb : |(ℓ : ℤ) * pc P t - k * qc P t| ≤ k) :
    Lc k ℓ P t (aa k ℓ P lab t) = EE k ℓ P lab t ∧ aa k ℓ P lab t < 2 ^ k := by
  have hU := UP_lt ℓ P lab t (fun i hi h => by
    have := hlab i (by omega); simpa [h] using this)
  have hV := VN_lt k P lab t (fun i hi h => by
    have := hlab i (by omega); simpa [h] using this)
  have hU' : (UP ℓ P lab t : ℤ) < 2 ^ (ℓ * pc P t) := by exact_mod_cast hU
  have hV' : (VN k P lab t : ℤ) < 2 ^ (k * qc P t) := by exact_mod_cast hV
  have hd1 := UP_dvd ℓ P lab ht
  have hd2 := VN_dvd k P lab ht
  rw [hv] at hd1
  have hEE : EE k ℓ P lab t = ((VN k P lab d : ℤ) - VN k P lab t) - ((VN k P lab d : ℤ) - UP ℓ P lab t) := by
    unfold EE; ring
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hb2' : ℓ * pc P t ≤ k * qc P t + k := by zify; linarith
  have hb1' : k * qc P t ≤ ℓ * pc P t + k := by zify; linarith
  have hUnn : (0 : ℤ) ≤ UP ℓ P lab t := Int.natCast_nonneg _
  have hVnn : (0 : ℤ) ≤ VN k P lab t := Int.natCast_nonneg _
  by_cases hc : k * qc P t ≤ ℓ * pc P t
  · have hm : mm k ℓ P t = k * qc P t := min_eq_right hc
    have hMpos : (0 : ℤ) < 2 ^ (k * qc P t) := by positivity
    have hM1 : (2 : ℤ) ^ (k * qc P t) ∣ (VN k P lab d : ℤ) - UP ℓ P lab t :=
      dvd_trans (pow_dvd_pow 2 hc) hd1
    have hdv : (2 : ℤ) ^ (k * qc P t) ∣ EE k ℓ P lab t := by
      rw [hEE]; exact dvd_sub hd2 hM1
    obtain ⟨e, he⟩ := hdv
    have hEEdef : EE k ℓ P lab t = (UP ℓ P lab t : ℤ) - VN k P lab t := rfl
    have he0 : 0 ≤ e := by
      by_contra hneg
      have : e ≤ -1 := by omega
      nlinarith
    have hsp := pow_split (k * qc P t) (ℓ * pc P t) hc
    have he1 : e < 2 ^ (ℓ * pc P t - k * qc P t) := by
      have : (2 : ℤ) ^ (k * qc P t) * e < 2 ^ (k * qc P t) * 2 ^ (ℓ * pc P t - k * qc P t) := by
        rw [← hsp, ← he]; linarith
      exact lt_of_mul_lt_mul_left this hMpos.le
    have he2 : e < 2 ^ k := by
      refine lt_of_lt_of_le he1 ?_
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hae : aa k ℓ P lab t = e.toNat := by
      unfold aa; rw [if_pos hc, hm, he, Int.mul_ediv_cancel_left _ hMpos.ne']
    have hcast : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg he0
    refine ⟨?_, ?_⟩
    · rw [hae]; unfold Lc; rw [if_pos hc, hm, hcast, he]; ring
    · rw [hae]; zify; rw [hcast]; exact he2
  · have hc' : ℓ * pc P t ≤ k * qc P t := by omega
    have hm : mm k ℓ P t = ℓ * pc P t := min_eq_left hc'
    have hMpos : (0 : ℤ) < 2 ^ (ℓ * pc P t) := by positivity
    have hM1 : (2 : ℤ) ^ (ℓ * pc P t) ∣ (VN k P lab d : ℤ) - VN k P lab t := by
      have := dvd_trans (pow_dvd_pow 2 hc') hd2
      exact this
    have hdv : (2 : ℤ) ^ (ℓ * pc P t) ∣ EE k ℓ P lab t := by
      rw [hEE]; exact dvd_sub hM1 hd1
    obtain ⟨e, he⟩ := hdv
    have hEEdef : EE k ℓ P lab t = (UP ℓ P lab t : ℤ) - VN k P lab t := rfl
    have he0 : e ≤ 0 := by
      by_contra hneg
      have : 1 ≤ e := by omega
      nlinarith
    have hsp := pow_split (ℓ * pc P t) (k * qc P t) hc'
    have he1 : -e < 2 ^ (k * qc P t - ℓ * pc P t) := by
      have : (2 : ℤ) ^ (ℓ * pc P t) * (-e) < 2 ^ (ℓ * pc P t) * 2 ^ (k * qc P t - ℓ * pc P t) := by
        rw [← hsp]; nlinarith
      exact lt_of_mul_lt_mul_left this hMpos.le
    have he2 : -e < 2 ^ k := by
      refine lt_of_lt_of_le he1 ?_
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hae : aa k ℓ P lab t = (-e).toNat := by
      unfold aa; rw [if_neg hc, hm, he]
      have : -((2 : ℤ) ^ (ℓ * pc P t) * e) = 2 ^ (ℓ * pc P t) * (-e) := by ring
      rw [this, Int.mul_ediv_cancel_left _ hMpos.ne']
    have hcast : (((-e).toNat : ℕ) : ℤ) = -e := Int.toNat_of_nonneg (by omega)
    refine ⟨?_, ?_⟩
    · rw [hae]; unfold Lc; rw [if_neg hc, hm, hcast, he]; ring
    · rw [hae]; zify; rw [hcast]; exact he2

end Num

section Poly

lemma ofFn_prod_apply {R : Type*} [CommSemiring R] {n : ℕ} :
    ∀ (d : ℕ) (M : Fin d → Matrix (Fin n) (Fin n) R) (a b : Fin n),
    (List.ofFn M).prod a b = ∑ f : Fin (d + 1) → Fin n,
      if f 0 = a ∧ f (Fin.last d) = b then ∏ i : Fin d, M i (f i.castSucc) (f i.succ) else 0 := by
  classical
  intro d
  induction d with
  | zero =>
    intro M a b
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      have : (Finset.univ.filter fun x : Fin 1 → Fin n => x 0 = a) = {fun _ => a} := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro h; funext i; rw [Subsingleton.elim i 0]; exact h
        · rintro rfl; rfl
      simp [this]
    · simp only [hab, if_false]
      symm; apply Finset.sum_eq_zero; intro f _
      rw [if_neg]; rintro ⟨h1, h2⟩
      exact hab (h1.symm.trans h2)
  | succ d ih =>
    intro M a b
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (d + 2) => Fin n) (fun p => _) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_eq_single (g 0)]
      · simp [Fin.consEquiv, Fin.prod_univ_succ, Fin.cons_succ]
      · intro j _ hj; rw [if_neg]; simp; intro h; first | exact hj h.1.symm | exact hj h.2.symm
      · simp
    · intro x _ hx
      apply Finset.sum_eq_zero; intro g _
      simp [Fin.consEquiv, hx]
    · simp

open Classical in
noncomputable def oe {τ : Type*} (o : Option τ) : τ →₀ ℕ :=
  match o with | some y => Finsupp.single y 1 | none => 0

noncomputable def ow {τ : Type*} (F : Type*) [CommRing F] (o : Option τ) : MvPolynomial τ F :=
  match o with | some y => MvPolynomial.X y | none => 0

open Classical in
lemma prod_ow {τ ι : Type*} (F : Type*) [CommRing F] (s : Finset ι) (v : ι → Option τ) :
    ∏ i ∈ s, ow F (v i) =
      if ∀ i ∈ s, (v i).isSome then MvPolynomial.monomial (∑ i ∈ s, oe (v i)) (1 : F) else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty, if_pos (fun i hi => absurd hi (notMem_empty i)), MvPolynomial.one_def]
  | insert j s hj ih =>
    rw [prod_insert hj, ih, sum_insert hj]
    cases hv : v j with
    | none => simp [ow, hv]
    | some y =>
      by_cases hs : ∀ i ∈ s, (v i).isSome
      · have : ∀ i ∈ insert j s, (v i).isSome := by
          intro i hi; rcases mem_insert.1 hi with rfl | hi
          · simp [hv]
          · exact hs i hi
        rw [if_pos hs, if_pos this]
        simp only [ow, oe, hv, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      · have : ¬ ∀ i ∈ insert j s, (v i).isSome := by
          intro h; exact hs fun i hi => h i (mem_insert_of_mem hi)
        rw [if_neg hs, if_neg this]; simp

open Classical in
lemma coeff_proj_imm (F : Type*) [CommRing F] (n d : ℕ) (hn : 0 < n)
    {τ : Type*} (ρ : IMMVar n d → Option τ) (m : τ →₀ ℕ) :
    MvPolynomial.coeff m (projection F ρ (imm F n d)) =
      ∑ f : Fin (d + 1) → Fin n,
        if f 0 = (⟨0, hn⟩ : Fin n) ∧ f (Fin.last d) = (⟨0, hn⟩ : Fin n) ∧
          (∀ i : Fin d, (ρ (i, f i.castSucc, f i.succ)).isSome) ∧
          ∑ i : Fin d, oe (ρ (i, f i.castSucc, f i.succ)) = m then (1 : F) else 0 := by
  have h1 : imm F n d = ∑ f : Fin (d + 1) → Fin n,
      if f 0 = (⟨0, hn⟩ : Fin n) ∧ f (Fin.last d) = (⟨0, hn⟩ : Fin n) then
        ∏ i : Fin d, (MvPolynomial.X (i, f i.castSucc, f i.succ) : MvPolynomial (IMMVar n d) F)
      else 0 := by
    unfold imm; rw [dif_pos hn, ofFn_prod_apply]; rfl
  rw [h1, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : f 0 = (⟨0, hn⟩ : Fin n) ∧ f (Fin.last d) = (⟨0, hn⟩ : Fin n)
  · rw [if_pos hf, map_prod]
    have : ∀ i : Fin d, projection F ρ (MvPolynomial.X (i, f i.castSucc, f i.succ)) =
        ow F (ρ (i, f i.castSucc, f i.succ)) := by
      intro i; simp only [projection, MvPolynomial.aeval_X, ow]
      cases ρ (i, f i.castSucc, f i.succ) <;> rfl
    simp_rw [this]
    rw [prod_ow]
    by_cases hs : ∀ i : Fin d, (ρ (i, f i.castSucc, f i.succ)).isSome
    · rw [if_pos (fun i _ => hs i), MvPolynomial.coeff_monomial]
      simp [hf, hs]
    · rw [if_neg (fun h => hs fun i => h i (mem_univ i))]; simp [hs]
  · rw [if_neg hf, if_neg (fun h => hf ⟨h.1, h.2.1⟩)]; simp


end Poly

section Rho
variable {d : ℕ} (k ℓ : ℕ) (P : Finset (Fin d))
open Classical

def TR (i a b c : ℕ) : Prop := Lc k ℓ P (i + 1) b = Lc k ℓ P i a + Dl k ℓ P i c

lemma Dl_inj {i c c' : ℕ} (h : Dl k ℓ P i c = Dl k ℓ P i c') : c = c' := by
  unfold Dl at h
  split_ifs at h
  · have := mul_right_cancel₀ (by positivity) h; exact_mod_cast this
  · have := mul_right_cancel₀ (by positivity) (neg_inj.1 h); exact_mod_cast this

lemma TR_unique {i a b c c' : ℕ} (h : TR k ℓ P i a b c) (h' : TR k ℓ P i a b c') : c = c' :=
  Dl_inj k ℓ P (by unfold TR at h h'; linarith)

lemma Lc_inj (t : ℕ) {a a' : ℕ} (h : Lc k ℓ P t a = Lc k ℓ P t a') : a = a' := by
  unfold Lc at h
  have hp : (0 : ℤ) < 2 ^ mm k ℓ P t := by positivity
  have := mul_right_cancel₀ hp.ne' h
  split_ifs at this <;> omega

noncomputable def rho : IMMVar (2 ^ k) d → Option (Var d (sizeFn P (2 ^ ℓ) (2 ^ k))) := fun x =>
  if h : ∃ c : Fin (sizeFn P (2 ^ ℓ) (2 ^ k) x.1), TR k ℓ P x.1 x.2.1 x.2.2 c
  then some ⟨x.1, Classical.choose h⟩ else none

lemma rho_some {i : Fin d} {a b : Fin (2 ^ k)} {c : Fin (sizeFn P (2 ^ ℓ) (2 ^ k) i)}
    (h : TR k ℓ P i a b c) : rho k ℓ P (i, a, b) = some ⟨i, c⟩ := by
  have hex : ∃ c : Fin (sizeFn P (2 ^ ℓ) (2 ^ k) i), TR k ℓ P i a b c := ⟨c, h⟩
  unfold rho
  rw [dif_pos hex]
  have := TR_unique k ℓ P (Classical.choose_spec hex) h
  simp [Fin.ext this]

lemma rho_TR {x : IMMVar (2 ^ k) d} {y : Var d (sizeFn P (2 ^ ℓ) (2 ^ k))}
    (h : rho k ℓ P x = some y) : y.1 = x.1 ∧ TR k ℓ P x.1 x.2.1 x.2.2 y.2 := by
  unfold rho at h
  split_ifs at h with hex
  obtain rfl := Option.some.inj h
  exact ⟨rfl, Classical.choose_spec hex⟩

lemma rho_part : IsPartPreserving Prod.fst Sigma.fst (rho k ℓ P) := by
  intro x y h; exact (rho_TR k ℓ P h).1

end Rho

section Count
variable {d : ℕ} (k ℓ : ℕ) (P : Finset (Fin d))
open Classical

abbrev VarT := Var d (sizeFn P (2 ^ ℓ) (2 ^ k))
abbrev LabT := (i : Fin d) → Fin (sizeFn P (2 ^ ℓ) (2 ^ k) i)

noncomputable def labOf (L : LabT k ℓ P) : ℕ → ℕ :=
  fun j => if h : j < d then (L ⟨j, h⟩).val else 0

noncomputable def monoOf (L : LabT k ℓ P) : VarT k ℓ P →₀ ℕ :=
  ∑ i : Fin d, Finsupp.single (⟨i, L i⟩ : VarT k ℓ P) 1

def Valid (L : LabT k ℓ P) : Prop := UP ℓ P (labOf k ℓ P L) d = VN k P (labOf k ℓ P L) d

lemma labOf_lt (L : LabT k ℓ P) : ∀ i < d,
    labOf k ℓ P L i < if i ∈ Pn P then 2 ^ ℓ else 2 ^ k := by
  intro i hi
  have h1 := (L ⟨i, hi⟩).isLt
  simp only [labOf, dif_pos hi]
  by_cases hm : i ∈ Pn P
  · have : (⟨i, hi⟩ : Fin d) ∈ P := by obtain ⟨h, h2⟩ := mem_Pn.1 hm; exact h2
    simpa [sizeFn, this, hm] using h1
  · have : (⟨i, hi⟩ : Fin d) ∉ P := fun h => hm (mem_Pn.2 ⟨hi, h⟩)
    simpa [sizeFn, this, hm] using h1

lemma oe_apply {τ : Type*} (o : Option τ) (z : τ) : oe o z = if o = some z then 1 else 0 := by
  cases o with
  | none => simp [oe]
  | some y => simp [oe, Finsupp.single_apply]

lemma rho_label (L : LabT k ℓ P) (g : Fin d → Option (VarT k ℓ P))
    (hg : ∀ i : Fin d, ∀ y, g i = some y → y.1 = i)
    (h : ∑ i : Fin d, oe (g i) = monoOf k ℓ P L) (j : Fin d) : g j = some ⟨j, L j⟩ := by
  have h1 := congrArg (fun m => m (⟨j, L j⟩ : VarT k ℓ P)) h
  simp only [Finsupp.finset_sum_apply, monoOf, oe_apply] at h1
  have h2 : ∑ i : Fin d, (Finsupp.single (⟨i, L i⟩ : VarT k ℓ P) 1) ⟨j, L j⟩ = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp only [Finsupp.single_apply]
      rw [if_neg]; intro hh; exact hi (by simpa using congrArg Sigma.fst hh)
    · simp
  rw [h2] at h1
  by_contra hne
  have : ∑ i : Fin d, (if g i = some (⟨j, L j⟩ : VarT k ℓ P) then 1 else 0) = 1 := by convert h1
  obtain ⟨i, _, hi⟩ : ∃ i ∈ (univ : Finset (Fin d)), (if g i = some (⟨j, L j⟩ : VarT k ℓ P) then 1 else 0) ≠ 0 := by
    by_contra hh; push Not at hh
    rw [Finset.sum_eq_zero (fun i hi => hh i hi)] at this; exact absurd this (by norm_num)
  have hgi : g i = some ⟨j, L j⟩ := by by_contra hc; simp [hc] at hi
  have := hg i _ hgi
  have hij : j = i := this
  subst hij
  exact hne hgi

end Count

section Count2
variable {d : ℕ} (k ℓ : ℕ) (P : Finset (Fin d))
open Classical

lemma sound (hP : IsBalanced k ℓ P) (hn : 0 < 2 ^ k) (L : LabT k ℓ P)
    (f : Fin (d + 1) → Fin (2 ^ k))
    (h0 : f 0 = (⟨0, hn⟩ : Fin (2 ^ k))) (hl : f (Fin.last d) = (⟨0, hn⟩ : Fin (2 ^ k)))
    (hs : ∀ i : Fin d, (rho k ℓ P (i, f i.castSucc, f i.succ)).isSome)
    (hm : ∑ i : Fin d, oe (rho k ℓ P (i, f i.castSucc, f i.succ)) = monoOf k ℓ P L) :
    Valid k ℓ P L ∧ ∀ t : Fin (d + 1), (f t).val = aa k ℓ P (labOf k ℓ P L) t.val := by
  have hr : ∀ i : Fin d, rho k ℓ P (i, f i.castSucc, f i.succ) = some ⟨i, L i⟩ := by
    refine rho_label k ℓ P L (fun i => rho k ℓ P (i, f i.castSucc, f i.succ)) ?_ hm
    intro i y hy; exact (rho_TR k ℓ P hy).1
  have hTR : ∀ i : Fin d, TR k ℓ P i (f i.castSucc).val (f i.succ).val (L i).val :=
    fun i => (rho_TR k ℓ P (hr i)).2
  set lab := labOf k ℓ P L with hlab
  set g : ℕ → ℕ := fun t => if h : t < d + 1 then (f ⟨t, h⟩).val else 0 with hg
  have hgc : ∀ i : Fin d, (f i.castSucc).val = g i.val := by
    intro i; simp [hg, Nat.lt_succ_of_lt i.2]; rfl
  have hgs : ∀ i : Fin d, (f i.succ).val = g (i.val + 1) := by
    intro i; simp [hg, Nat.succ_lt_succ i.2]; rfl
  have hlabi : ∀ i : Fin d, (L i).val = lab i.val := by
    intro i; simp [hlab, labOf, i.2]
  have hg0 : g 0 = 0 := by
    have := congrArg Fin.val h0; simpa [hg] using this
  have hgd : g d = 0 := by
    have := congrArg Fin.val hl
    simp only [hg]; rw [dif_pos (Nat.lt_succ_self d)]; exact this
  have key : ∀ t, t ≤ d → Lc k ℓ P t (g t) = EE k ℓ P lab t := by
    intro t
    induction t with
    | zero => intro _; rw [hg0, EE_zero]; simp [Lc]
    | succ t ih =>
      intro ht
      have ht' : t < d := ht
      have := hTR ⟨t, ht'⟩
      rw [hgc, hgs, hlabi] at this
      simp only [TR] at this
      rw [EE_succ, ← ih (by omega)]
      simpa using this
  have hvalid : Valid k ℓ P L := by
    have := key d le_rfl
    rw [hgd] at this
    have h2 : EE k ℓ P lab d = 0 := by rw [← this]; simp [Lc]
    unfold EE at h2
    unfold Valid
    have : (UP ℓ P lab d : ℤ) = VN k P lab d := by linarith
    exact_mod_cast this
  refine ⟨hvalid, fun t => ?_⟩
  have htd : t.val ≤ d := Nat.lt_succ_iff.1 t.2
  have := (state_ok k ℓ P lab (labOf_lt k ℓ P L) hvalid htd (balanced_pc hP htd)).1
  have h3 : Lc k ℓ P t.val (g t.val) = Lc k ℓ P t.val (aa k ℓ P lab t.val) := by
    rw [this, key t.val htd]
  have h4 := Lc_inj k ℓ P t.val h3
  have e : g t.val = (f t).val := by simp only [hg]; rw [dif_pos t.2]
  rw [e] at h4; exact h4

lemma complete (hP : IsBalanced k ℓ P) (hn : 0 < 2 ^ k) (L : LabT k ℓ P) (hv : Valid k ℓ P L) :
    ∃ f : Fin (d + 1) → Fin (2 ^ k),
      f 0 = (⟨0, hn⟩ : Fin (2 ^ k)) ∧ f (Fin.last d) = (⟨0, hn⟩ : Fin (2 ^ k)) ∧
      (∀ i : Fin d, (rho k ℓ P (i, f i.castSucc, f i.succ)).isSome) ∧
      ∑ i : Fin d, oe (rho k ℓ P (i, f i.castSucc, f i.succ)) = monoOf k ℓ P L := by
  set lab := labOf k ℓ P L with hlab
  have hok : ∀ t : ℕ, t ≤ d → Lc k ℓ P t (aa k ℓ P lab t) = EE k ℓ P lab t ∧ aa k ℓ P lab t < 2 ^ k :=
    fun t ht => state_ok k ℓ P lab (labOf_lt k ℓ P L) hv ht (balanced_pc hP ht)
  let f : Fin (d + 1) → Fin (2 ^ k) :=
    fun t => ⟨aa k ℓ P lab t.val, (hok t.val (Nat.lt_succ_iff.1 t.2)).2⟩
  have hlabi : ∀ i : Fin d, (L i).val = lab i.val := by
    intro i; simp [hlab, labOf, i.2]
  have hz : ∀ t : ℕ, t ≤ d → EE k ℓ P lab t = 0 → aa k ℓ P lab t = 0 := by
    intro t ht h
    apply Lc_inj k ℓ P t
    rw [(hok t ht).1, h]; simp [Lc]
  have hr : ∀ i : Fin d, rho k ℓ P (i, f i.castSucc, f i.succ) = some ⟨i, L i⟩ := by
    intro i
    apply rho_some
    have h1 := (hok i.val (by omega)).1
    have h2 := (hok (i.val + 1) (by omega)).1
    rw [EE_succ, ← h1, ← hlabi] at h2
    exact h2
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · apply Fin.ext; exact hz 0 (by omega) (EE_zero k ℓ P lab)
  · apply Fin.ext
    apply hz d le_rfl
    have : (UP ℓ P lab d : ℤ) = VN k P lab d := by exact_mod_cast hv
    unfold EE; linarith
  · intro i; rw [hr i]; rfl
  · unfold monoOf
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hr i]; rfl

end Count2

section Count3
variable {d : ℕ} (k ℓ : ℕ) (P : Finset (Fin d))
open Classical

lemma coeff_mono (F : Type*) [CommRing F] (hP : IsBalanced k ℓ P) (L : LabT k ℓ P) :
    MvPolynomial.coeff (monoOf k ℓ P L)
      (projection F (rho k ℓ P) (imm F (2 ^ k) d)) = if Valid k ℓ P L then 1 else 0 := by
  have hn : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [coeff_proj_imm F (2 ^ k) d hn]
  by_cases hv : Valid k ℓ P L
  · obtain ⟨f₀, h0, hl, hs, hm⟩ := complete k ℓ P hP hn L hv
    rw [Finset.sum_eq_single f₀]
    · rw [if_pos ⟨h0, hl, hs, hm⟩, if_pos hv]
    · intro f _ hf
      rw [if_neg]
      rintro ⟨h0', hl', hs', hm'⟩
      apply hf
      have hA := (sound k ℓ P hP hn L f h0' hl' hs' hm').2
      have hB := (sound k ℓ P hP hn L f₀ h0 hl hs hm).2
      funext t; exact Fin.ext ((hA t).trans (hB t).symm)
    · simp
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro f _
    rw [if_neg]
    rintro ⟨h0', hl', hs', hm'⟩
    exact hv (sound k ℓ P hP hn L f h0' hl' hs' hm').1

end Count3

section Rank
variable {d : ℕ} (k ℓ : ℕ) (P : Finset (Fin d))
open Classical

noncomputable def Lxy (x y : ℕ) : LabT k ℓ P := fun i =>
  ⟨if i ∈ P then (x / 2 ^ (ℓ * pc P i)) % 2 ^ ℓ else (y / 2 ^ (k * qc P i)) % 2 ^ k, by
    unfold sizeFn; split_ifs <;> exact Nat.mod_lt _ (by positivity)⟩

noncomputable def rowsOf (L : LabT k ℓ P) :
    (i : ↥((Finset.univ : Finset (Fin d)) ∩ P)) → Fin (sizeFn P (2 ^ ℓ) (2 ^ k) i.1) := fun i => L i.1

noncomputable def colsOf (L : LabT k ℓ P) :
    (i : ↥((Finset.univ : Finset (Fin d)) \ P)) → Fin (sizeFn P (2 ^ ℓ) (2 ^ k) i.1) := fun i => L i.1

lemma pm_eq (L : LabT k ℓ P) :
    partialMonomial _ (rowsOf k ℓ P L) + partialMonomial _ (colsOf k ℓ P L) = monoOf k ℓ P L := by
  unfold partialMonomial monoOf
  have e1 : ∑ i : ↥((Finset.univ : Finset (Fin d)) ∩ P),
      Finsupp.single (⟨i.1, rowsOf k ℓ P L i⟩ : VarT k ℓ P) 1 =
      ∑ i ∈ (Finset.univ : Finset (Fin d)) ∩ P, Finsupp.single (⟨i, L i⟩ : VarT k ℓ P) 1 :=
    Finset.sum_coe_sort ((Finset.univ : Finset (Fin d)) ∩ P) (fun i => Finsupp.single (⟨i, L i⟩ : VarT k ℓ P) 1)
  have e2 : ∑ i : ↥((Finset.univ : Finset (Fin d)) \ P),
      Finsupp.single (⟨i.1, colsOf k ℓ P L i⟩ : VarT k ℓ P) 1 =
      ∑ i ∈ (Finset.univ : Finset (Fin d)) \ P, Finsupp.single (⟨i, L i⟩ : VarT k ℓ P) 1 :=
    Finset.sum_coe_sort ((Finset.univ : Finset (Fin d)) \ P) (fun i => Finsupp.single (⟨i, L i⟩ : VarT k ℓ P) 1)
  rw [e1, e2]
  exact Finset.sum_inter_add_sum_sdiff _ _ _

lemma entry_eq (F : Type*) [CommRing F] (Q : MvPolynomial (VarT k ℓ P) F) (L : LabT k ℓ P) :
    coeffMatrix P Finset.univ Q (rowsOf k ℓ P L) (colsOf k ℓ P L) = MvPolynomial.coeff (monoOf k ℓ P L) Q := by
  unfold coeffMatrix
  simp only [Matrix.of_apply]
  rw [pm_eq]

lemma UP_Lxy (x y : ℕ) (t : ℕ) : UP ℓ P (labOf k ℓ P (Lxy k ℓ P x y)) t = x % 2 ^ (ℓ * pc P t) := by
  induction t with
  | zero => simp [UP, pc, Nat.mod_one]
  | succ t ih =>
    have hu : UP ℓ P (labOf k ℓ P (Lxy k ℓ P x y)) (t + 1) = UP ℓ P (labOf k ℓ P (Lxy k ℓ P x y)) t +
        (if t ∈ Pn P then labOf k ℓ P (Lxy k ℓ P x y) t * 2 ^ (ℓ * pc P t) else 0) := by
      unfold UP; rw [sum_range_succ]
    rw [hu, ih]
    by_cases h : t ∈ Pn P
    · obtain ⟨h1, h2⟩ := mem_Pn.1 h
      have : labOf k ℓ P (Lxy k ℓ P x y) t = (x / 2 ^ (ℓ * pc P t)) % 2 ^ ℓ := by
        simp [labOf, Lxy, h1, h2]
      rw [if_pos h, this, pc_succ_of_mem P h, mul_add, mul_one, pow_add, Nat.mod_mul]
      ring
    · rw [if_neg h, pc_succ_of_not_mem P h]; simp

lemma VN_Lxy (x y : ℕ) (t : ℕ) (ht : t ≤ d) :
    VN k P (labOf k ℓ P (Lxy k ℓ P x y)) t = y % 2 ^ (k * qc P t) := by
  induction t with
  | zero => simp [VN, qc, pc, Nat.mod_one]
  | succ t ih =>
    have ih := ih (by omega)
    have hu : VN k P (labOf k ℓ P (Lxy k ℓ P x y)) (t + 1) = VN k P (labOf k ℓ P (Lxy k ℓ P x y)) t +
        (if t ∈ Pn P then 0 else labOf k ℓ P (Lxy k ℓ P x y) t * 2 ^ (k * qc P t)) := by
      unfold VN; rw [sum_range_succ]
    rw [hu, ih]
    by_cases h : t ∈ Pn P
    · rw [if_pos h, qc_succ_of_mem P h]; simp
    · have h1 : t < d := by omega
      have hP : (⟨t, h1⟩ : Fin d) ∉ P := fun hh => h (mem_Pn.2 ⟨h1, hh⟩)
      have : labOf k ℓ P (Lxy k ℓ P x y) t = (y / 2 ^ (k * qc P t)) % 2 ^ k := by
        simp [labOf, Lxy, h1, hP]
      rw [if_neg h, this, qc_succ_of_not_mem P h, mul_add, mul_one, pow_add, Nat.mod_mul]
      ring

lemma valid_Lxy (x y : ℕ) :
    Valid k ℓ P (Lxy k ℓ P x y) ↔ x % 2 ^ (ℓ * pc P d) = y % 2 ^ (k * qc P d) := by
  unfold Valid
  rw [UP_Lxy, VN_Lxy k ℓ P x y d le_rfl]

end Rank

section Rank2
open Classical

lemma rank_submatrix_le' {m n o p : Type*} [Fintype m] [Fintype n] [Fintype o] [Fintype p]
    {F : Type*} [Field F] (A : Matrix m n F) (r : o → m) (c : p → n) :
    (A.submatrix r c).rank ≤ A.rank := by
  have h : A.submatrix r c =
      (Matrix.of fun (o' : o) (m' : m) => if m' = r o' then (1 : F) else 0) * A *
        (Matrix.of fun (n' : n) (p' : p) => if n' = c p' then (1 : F) else 0) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.submatrix_apply]
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

variable {d : ℕ} (k ℓ : ℕ) (P : Finset (Fin d))

lemma rows_eq (x y y' : ℕ) : rowsOf k ℓ P (Lxy k ℓ P x y) = rowsOf k ℓ P (Lxy k ℓ P x y') := by
  funext i
  have hi : i.1 ∈ P := (mem_inter.1 i.2).2
  apply Fin.ext
  simp [rowsOf, Lxy, hi]

lemma cols_eq (x x' y : ℕ) : colsOf k ℓ P (Lxy k ℓ P x y) = colsOf k ℓ P (Lxy k ℓ P x' y) := by
  funext i
  have hi : i.1 ∉ P := (mem_sdiff.1 i.2).2
  apply Fin.ext
  simp [colsOf, Lxy, hi]

lemma rank_lb (F : Type*) [Field F] (hP : IsBalanced k ℓ P) :
    2 ^ (min (ℓ * pc P d) (k * qc P d)) ≤
      (coeffMatrix P Finset.univ (projection F (rho k ℓ P) (imm F (2 ^ k) d))).rank := by
  set Lm := min (ℓ * pc P d) (k * qc P d) with hLm
  set M := coeffMatrix P Finset.univ (projection F (rho k ℓ P) (imm F (2 ^ k) d)) with hM
  let r : Fin (2 ^ Lm) → _ := fun x => rowsOf k ℓ P (Lxy k ℓ P x.val 0)
  let c : Fin (2 ^ Lm) → _ := fun y => colsOf k ℓ P (Lxy k ℓ P 0 y.val)
  have hsub : M.submatrix r c = (1 : Matrix (Fin (2 ^ Lm)) (Fin (2 ^ Lm)) F) := by
    ext x y
    simp only [Matrix.submatrix_apply, r, c]
    have e1 : rowsOf k ℓ P (Lxy k ℓ P x.val 0) = rowsOf k ℓ P (Lxy k ℓ P x.val y.val) :=
      rows_eq k ℓ P _ _ _
    have e2 : colsOf k ℓ P (Lxy k ℓ P 0 y.val) = colsOf k ℓ P (Lxy k ℓ P x.val y.val) :=
      cols_eq k ℓ P _ _ _
    rw [e1, e2, hM, entry_eq, coeff_mono k ℓ P F hP]
    have hx : x.val % 2 ^ (ℓ * pc P d) = x.val := by
      apply Nat.mod_eq_of_lt
      calc x.val < 2 ^ Lm := x.2
        _ ≤ 2 ^ (ℓ * pc P d) := Nat.pow_le_pow_right (by norm_num) (min_le_left _ _)
    have hy : y.val % 2 ^ (k * qc P d) = y.val := by
      apply Nat.mod_eq_of_lt
      calc y.val < 2 ^ Lm := y.2
        _ ≤ 2 ^ (k * qc P d) := Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
    have hv := valid_Lxy k ℓ P x.val y.val
    rw [hx, hy] at hv
    rw [Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; rw [if_pos (hv.2 rfl), if_pos rfl]
    · rw [if_neg (fun h => hxy (Fin.ext (hv.1 h))), if_neg hxy]
  have h1 := rank_submatrix_le' M r c
  rw [hsub, Matrix.rank_one] at h1
  simpa using h1

end Rank2

section Final
open Classical

theorem exists_balanced (k ℓ d : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    ∃ P : Finset (Fin d), IsBalanced k ℓ P := by
  have hk : 1 ≤ k := le_trans hℓ hℓk
  set p : ℕ → ℕ := fun t => (k * t + k) / (k + ℓ) with hp
  have hp0 : p 0 = 0 := by
    simp only [hp, mul_zero, zero_add]; exact Nat.div_eq_of_lt (by omega)
  have hmono : ∀ t, p t ≤ p (t + 1) ∧ p (t + 1) ≤ p t + 1 := by
    intro t
    constructor
    · exact Nat.div_le_div_right (by nlinarith)
    · have : (k * (t + 1) + k) / (k + ℓ) ≤ (k * t + k + (k + ℓ)) / (k + ℓ) :=
        Nat.div_le_div_right (by nlinarith)
      rw [Nat.add_div_right _ (by omega)] at this
      exact this
  refine ⟨univ.filter fun i : Fin d => p (i.1 + 1) ≠ p i.1, ?_⟩
  -- counting lemma
  have hcount : ∀ t, t ≤ d →
      ((univ.filter fun i : Fin d => p (i.1 + 1) ≠ p i.1).filter fun i : Fin d => i.1 < t).card = p t := by
    intro t ht
    induction t with
    | zero => simp [hp0]
    | succ t ih =>
      have ih := ih (by omega)
      have hsplit : ((univ.filter fun i : Fin d => p (i.1 + 1) ≠ p i.1).filter fun i : Fin d => i.1 < t + 1)
          = ((univ.filter fun i : Fin d => p (i.1 + 1) ≠ p i.1).filter fun i : Fin d => i.1 < t) ∪
            (if p (t + 1) ≠ p t then {(⟨t, by omega⟩ : Fin d)} else ∅) := by
        ext ⟨i, hi⟩
        by_cases h : p (t + 1) ≠ p t
        · rw [if_pos h]
          simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton, Fin.mk.injEq]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hit : i = t
            · right; exact hit
            · left; exact ⟨h1, by omega⟩
          · rintro (⟨h1, h2⟩ | h1)
            · exact ⟨h1, by omega⟩
            · subst h1; exact ⟨h, by omega⟩
        · rw [if_neg h]
          simp only [mem_filter, mem_univ, true_and, mem_union, notMem_empty, or_false]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            by_cases hit : i = t
            · subst hit; exact absurd h1 h
            · omega
          · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      rw [hsplit]
      by_cases h : p (t + 1) ≠ p t
      · rw [if_pos h, card_union_of_disjoint, ih]
        · have := hmono t; simp; omega
        · rw [disjoint_left]; intro a ha hb
          simp only [mem_filter, mem_univ, true_and, mem_singleton] at ha hb
          subst hb; simp at ha
      · rw [if_neg h]; simp [ih]; have := hmono t; omega
  intro t ht
  have hP := hcount t ht
  have hsum := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun i : Fin d => i.1 < t) (fun i : Fin d => p (i.1 + 1) ≠ p i.1)
  have hall : (univ.filter fun i : Fin d => i.1 < t).card = t := by
    have := Fin.card_filter_val_lt (n := d) (m := t)
    rw [this]; omega
  have e1 : ((univ.filter fun i : Fin d => p (i.1 + 1) ≠ p i.1).filter fun i : Fin d => i.1 < t)
      = (univ.filter fun i : Fin d => i.1 < t).filter (fun i : Fin d => p (i.1 + 1) ≠ p i.1) := by
    ext i; simp [and_comm]
  have e2 : ((univ.filter fun i : Fin d => p (i.1 + 1) ≠ p i.1)ᶜ.filter fun i : Fin d => i.1 < t)
      = (univ.filter fun i : Fin d => i.1 < t).filter (fun i : Fin d => ¬ (p (i.1 + 1) ≠ p i.1)) := by
    ext i; simp [and_comm]
  rw [e1] at hP ⊢
  rw [e2]
  have hq : ((univ.filter fun i : Fin d => i.1 < t).filter (fun i : Fin d => ¬ (p (i.1 + 1) ≠ p i.1))).card
      = t - p t := by omega
  have hle : p t ≤ t := by
    have := Finset.card_filter_le (univ.filter fun i : Fin d => i.1 < t) (fun i : Fin d => p (i.1 + 1) ≠ p i.1)
    omega
  rw [hP, hq]
  have hx : (k * t + k) = (k + ℓ) * p t + (k * t + k) % (k + ℓ) := by
    simp only [hp]; exact (Nat.div_add_mod _ _).symm
  have hm : (k * t + k) % (k + ℓ) < k + ℓ := Nat.mod_lt _ (by omega)
  rw [Nat.cast_sub hle]
  set r := (k * t + k) % (k + ℓ)
  rw [abs_le]
  have hx' : ((k : ℤ) * t + k) = (k + ℓ) * p t + r := by exact_mod_cast hx
  have hm' : (r : ℤ) < k + ℓ := by exact_mod_cast hm
  constructor <;> nlinarith [Int.natCast_nonneg r]


/-- S6: real-number bookkeeping.  `r` is the rank, `dP + dN = d`. -/
theorem bookkeeping (k ℓ dP dN r : ℕ) (hk : 1 ≤ k) (hr : 2 ^ (min (ℓ * dP) (k * dN)) ≤ r) :
    1 / ((2 : ℝ) ^ k) ^ (|((ℓ : ℝ) / k) * (dP : ℝ) - (dN : ℝ)| / 2) ≤
      (r : ℝ) / √(((2 : ℝ) ^ ℓ) ^ dP * ((2 : ℝ) ^ k) ^ dN) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set X : ℝ := ℓ * dP
  set Y : ℝ := k * dN
  have hexp : |((ℓ : ℝ) / k) * (dP : ℝ) - (dN : ℝ)| = |X - Y| / k := by
    have : ((ℓ : ℝ) / k) * (dP : ℝ) - (dN : ℝ) = (X - Y) / k := by
      simp only [X, Y]; field_simp
    rw [this, abs_div, abs_of_pos hk']
  have hL : (min X Y) = ((min (ℓ * dP) (k * dN) : ℕ) : ℝ) := by
    simp [X, Y]
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hlhs : ((2 : ℝ) ^ k) ^ (|((ℓ : ℝ) / k) * (dP : ℝ) - (dN : ℝ)| / 2) = (2 : ℝ) ^ (|X - Y| / 2) := by
    rw [hexp, ← Real.rpow_natCast, ← Real.rpow_mul h2.le]
    congr 1; field_simp
  have hden : √(((2 : ℝ) ^ ℓ) ^ dP * ((2 : ℝ) ^ k) ^ dN) = (2 : ℝ) ^ ((X + Y) / 2) := by
    have : ((2 : ℝ) ^ ℓ) ^ dP * ((2 : ℝ) ^ k) ^ dN = (2 : ℝ) ^ (X + Y) := by
      rw [Real.rpow_add h2]
      simp only [X, Y]
      rw [← pow_mul, ← pow_mul]
      rw [show ((ℓ : ℝ) * dP) = ((ℓ * dP : ℕ) : ℝ) by push_cast; ring,
        show ((k : ℝ) * dN) = ((k * dN : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, Real.rpow_natCast]
    rw [this, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hlhs, hden]
  have hr' : (2 : ℝ) ^ (min X Y) ≤ r := by
    rw [hL, Real.rpow_natCast]; exact_mod_cast hr
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((X + Y) / 2) := by positivity
  rw [div_le_div_iff₀ (by positivity) hpos, one_mul]
  have : (2 : ℝ) ^ ((X + Y) / 2) ≤ (2 : ℝ) ^ (|X - Y| / 2) * (2 : ℝ) ^ (min X Y) := by
    rw [← Real.rpow_add h2]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rcases le_total X Y with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; linarith
  calc (2 : ℝ) ^ ((X + Y) / 2) ≤ (2 : ℝ) ^ (|X - Y| / 2) * (2 : ℝ) ^ (min X Y) := this
    _ ≤ (2 : ℝ) ^ (|X - Y| / 2) * r := by gcongr
    _ = r * (2 : ℝ) ^ (|X - Y| / 2) := mul_comm _ _


lemma pc_d {d : ℕ} (P : Finset (Fin d)) : pc P d = P.card := by
  rw [← card_P_filter]; congr 1; apply Finset.filter_true_of_mem; intro i _; exact i.2

lemma qc_d {d : ℕ} (P : Finset (Fin d)) : qc P d = Pᶜ.card := by
  rw [← card_N_filter P d le_rfl]; congr 1; apply Finset.filter_true_of_mem; intro i _; exact i.2

end Final

end SetMultCost.Dev.P26

namespace SetMultCost

theorem chk_proposition_2_6 (F : Type*) [Field F] (k ℓ d : ℕ) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hd : 1 ≤ d) :
    (∃ P : Finset (Fin d), IsBalanced k ℓ P) ∧
    ∀ P : Finset (Fin d), IsBalanced k ℓ P →
      ∃ ρ : IMMVar (2 ^ k) d → Option (Var d (sizeFn P (2 ^ ℓ) (2 ^ k))),
        IsPartPreserving Prod.fst Sigma.fst ρ ∧
        1 / ((2 : ℝ) ^ k) ^ (|((ℓ : ℝ) / k) * (P.card : ℝ) - (Pᶜ.card : ℝ)| / 2) ≤
          relrkAB (2 ^ ℓ) (2 ^ k) P Finset.univ (projection F ρ (imm F (2 ^ k) d)) := by
  refine ⟨Dev.P26.exists_balanced k ℓ d hℓ hℓk, fun P hP => ⟨Dev.P26.rho k ℓ P, Dev.P26.rho_part k ℓ P, ?_⟩⟩
  have hk : 1 ≤ k := le_trans hℓ hℓk
  have hr := Dev.P26.rank_lb k ℓ P F hP
  rw [Dev.P26.pc_d, Dev.P26.qc_d] at hr
  have hb := Dev.P26.bookkeeping k ℓ P.card Pᶜ.card _ hk hr
  unfold relrkAB
  have e1 : (Finset.univ ∩ P : Finset (Fin d)) = P := by simp
  have e2 : (Finset.univ \ P : Finset (Fin d)) = Pᶜ := by simp [Finset.compl_eq_univ_sdiff]
  simp only [e1, e2]
  push_cast
  exact hb

end SetMultCost
end

theorem solution : type_of% @SetMultCost.chk_proposition_2_6 := @SetMultCost.chk_proposition_2_6
