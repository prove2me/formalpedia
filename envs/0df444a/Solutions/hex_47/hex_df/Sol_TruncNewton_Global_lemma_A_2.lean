-- Prove2me | solution 1 for TruncNewton.Global.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T12:43:54.977827+00:00
-- url     : https://prove2.me/submissions/038f5f75-9a15-453b-8fbd-c14121cada5d

import Mathlib
import Definitions.hex_49.hex_f8.Def_TruncNewton_Global_Setting
set_option autoImplicit false
namespace TruncNewton.Global

section
variable {n : ℕ} (H : E n →L[ℝ] E n) (g : E n)

lemma cg_zero_r : (cg H g 0).r = -g := rfl
lemma cg_zero_d : (cg H g 0).d = -g := rfl
lemma cg_zero_p : (cg H g 0).p = 0 := rfl
lemma cg_zero_δ : (cg H g 0).δ = inner ℝ (-g) (-g) := rfl

lemma cg_succ_p (k : ℕ) : (cg H g (k+1)).p = (cg H g k).p +
    (inner ℝ (cg H g k).r (cg H g k).r / inner ℝ (cg H g k).d (H (cg H g k).d)) • (cg H g k).d := rfl
lemma cg_succ_r (k : ℕ) : (cg H g (k+1)).r = (cg H g k).r -
    (inner ℝ (cg H g k).r (cg H g k).r / inner ℝ (cg H g k).d (H (cg H g k).d)) • H (cg H g k).d := rfl
lemma cg_succ_d (k : ℕ) : (cg H g (k+1)).d = (cg H g (k+1)).r +
    (inner ℝ (cg H g (k+1)).r (cg H g (k+1)).r / inner ℝ (cg H g k).r (cg H g k).r) • (cg H g k).d := rfl
lemma cg_succ_δ (k : ℕ) : (cg H g (k+1)).δ = inner ℝ (cg H g (k+1)).r (cg H g (k+1)).r +
    (inner ℝ (cg H g (k+1)).r (cg H g (k+1)).r / inner ℝ (cg H g k).r (cg H g k).r)^2 * (cg H g k).δ := rfl

def Inv (k : ℕ) : Prop :=
  (∀ j < k, inner ℝ (cg H g k).r (cg H g j).d = 0) ∧
  (∀ j < k, inner ℝ (cg H g k).d (H (cg H g j).d) = 0) ∧
  (cg H g k).δ = ‖(cg H g k).d‖^2 ∧
  inner ℝ g (cg H g k).d = -‖(cg H g k).r‖^2 ∧
  (cg H g k).r = -g - H (cg H g k).p ∧
  (∀ j < k, inner ℝ (cg H g j).r (cg H g j).r / inner ℝ (cg H g j).d (H (cg H g j).d) ≠ 0)

lemma orth_r (x : E n) (j : ℕ) (h1 : inner ℝ x (cg H g j).d = 0)
    (h2 : ∀ i, j = i + 1 → inner ℝ x (cg H g i).d = 0) : inner ℝ x (cg H g j).r = 0 := by
  cases j with
  | zero => exact h1
  | succ i =>
    have h := h2 i rfl
    have e : (cg H g (i+1)).r = (cg H g (i+1)).d -
        (inner ℝ (cg H g (i+1)).r (cg H g (i+1)).r / inner ℝ (cg H g i).r (cg H g i).r) • (cg H g i).d :=
      eq_sub_of_add_eq (cg_succ_d H g i).symm
    rw [e, inner_sub_right, real_inner_smul_right, h1, h]; simp

lemma rr_orth (k j : ℕ) (hjk : j < k)
    (h1 : ∀ i < k, inner ℝ (cg H g k).r (cg H g i).d = 0) :
    inner ℝ (cg H g k).r (cg H g j).r = 0 :=
  orth_r H g _ j (h1 j hjk) (fun i hi => h1 i (by omega))

lemma rd_eq (k : ℕ) (h1 : ∀ j < k, inner ℝ (cg H g k).r (cg H g j).d = 0) :
    inner ℝ (cg H g k).r (cg H g k).d = inner ℝ (cg H g k).r (cg H g k).r := by
  cases k with
  | zero => rfl
  | succ i =>
    rw [cg_succ_d H g i, inner_add_right, real_inner_smul_right, h1 i (Nat.lt_succ_self i)]
    simp

lemma delta_ge : ∀ k : ℕ, inner ℝ (cg H g k).r (cg H g k).r ≤ (cg H g k).δ
  | 0 => le_rfl
  | i+1 => by
    rw [cg_succ_δ]
    have h2 : 0 ≤ (cg H g i).δ := le_trans real_inner_self_nonneg (delta_ge i)
    nlinarith [mul_nonneg (sq_nonneg (inner ℝ (cg H g (i+1)).r (cg H g (i+1)).r /
      inner ℝ (cg H g i).r (cg H g i).r)) h2]

lemma pos_facts (hg : g ≠ 0) (ε : ℝ) (hε : 0 < ε) (k : ℕ) (hk : Inv H g k)
    (hck : ε * (cg H g k).δ < inner ℝ (cg H g k).d (H (cg H g k).d)) :
    0 < inner ℝ (cg H g k).d (H (cg H g k).d) ∧ (cg H g k).r ≠ 0 := by
  have hδ := hk.2.2.1
  have hpos : 0 < inner ℝ (cg H g k).d (H (cg H g k).d) := by
    have : 0 ≤ ε * (cg H g k).δ := by rw [hδ]; positivity
    linarith
  refine ⟨hpos, fun hr => ?_⟩
  cases k with
  | zero =>
    apply hg
    have : (cg H g 0).r = -g := rfl
    rw [this] at hr
    exact neg_eq_zero.1 hr
  | succ i =>
    have hd : (cg H g (i+1)).d = 0 := by rw [cg_succ_d, hr]; simp
    rw [hd] at hδ hck
    simp at hδ hck
    rw [hδ] at hck
    simp at hck

lemma orth_Hd (x : E n) (j : ℕ) (haj : inner ℝ (cg H g j).r (cg H g j).r / inner ℝ (cg H g j).d (H (cg H g j).d) ≠ 0)
    (h1 : inner ℝ x (cg H g j).r = 0) (h2 : inner ℝ x (cg H g (j+1)).r = 0) :
    inner ℝ x (H (cg H g j).d) = 0 := by
  have e : (inner ℝ (cg H g j).r (cg H g j).r / inner ℝ (cg H g j).d (H (cg H g j).d)) • H (cg H g j).d
      = (cg H g j).r - (cg H g (j+1)).r := by
    rw [cg_succ_r]; abel
  have : (inner ℝ (cg H g j).r (cg H g j).r / inner ℝ (cg H g j).d (H (cg H g j).d)) *
      inner ℝ x (H (cg H g j).d) = 0 := by
    rw [← real_inner_smul_right, e, inner_sub_right, h1, h2]; simp
  exact (mul_eq_zero.1 this).resolve_left haj

lemma inv_step (hsym : ∀ x y : E n, inner ℝ (H x) y = inner ℝ x (H y)) (hg : g ≠ 0)
    (ε : ℝ) (hε : 0 < ε) (k : ℕ) (hk : Inv H g k)
    (hck : ε * (cg H g k).δ < inner ℝ (cg H g k).d (H (cg H g k).d)) : Inv H g (k+1) := by
  obtain ⟨hcpos, hr0⟩ := pos_facts H g hg ε hε k hk hck
  obtain ⟨hI1, hI2, hI3, hI5, hI4, hI6⟩ := hk
  have hrd := rd_eq H g k hI1
  have e_r := cg_succ_r H g k
  have e_d := cg_succ_d H g k
  have e_p := cg_succ_p H g k
  have e_δ := cg_succ_δ H g k
  have hrr : 0 < inner ℝ (cg H g k).r (cg H g k).r := by
    rw [real_inner_self_eq_norm_sq]; have := norm_pos_iff.2 hr0; positivity
  have ha0 : inner ℝ (cg H g k).r (cg H g k).r / inner ℝ (cg H g k).d (H (cg H g k).d) ≠ 0 :=
    div_ne_zero hrr.ne' hcpos.ne'
  have hac : (inner ℝ (cg H g k).r (cg H g k).r / inner ℝ (cg H g k).d (H (cg H g k).d)) *
      inner ℝ (cg H g k).d (H (cg H g k).d) = inner ℝ (cg H g k).r (cg H g k).r := by
    field_simp
  have G1 : ∀ j < k+1, inner ℝ (cg H g (k+1)).r (cg H g j).d = 0 := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjk | hjk
    · rw [e_r, inner_sub_left, real_inner_smul_left, hI1 j hjk, hsym, hI2 j hjk]; simp
    · subst hjk
      rw [e_r, inner_sub_left, real_inner_smul_left, hsym, hrd, hac]; simp
  have hrr' : ∀ i ≤ k, inner ℝ (cg H g (k+1)).r (cg H g i).r = 0 :=
    fun i hi => rr_orth H g (k+1) i (by omega) G1
  have hb : (inner ℝ (cg H g (k+1)).r (cg H g (k+1)).r / inner ℝ (cg H g k).r (cg H g k).r) *
      inner ℝ (cg H g k).r (cg H g k).r = inner ℝ (cg H g (k+1)).r (cg H g (k+1)).r := by
    field_simp
  refine ⟨G1, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [e_d, inner_add_left, real_inner_smul_left]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjk | hjk
    · rw [hI2 j hjk, orth_Hd H g _ j (hI6 j hjk) (hrr' j hjk.le) (hrr' (j+1) (by omega))]; simp
    · subst hjk
      have h3 : (inner ℝ (cg H g j).r (cg H g j).r / inner ℝ (cg H g j).d (H (cg H g j).d)) *
          inner ℝ (cg H g (j+1)).r (H (cg H g j).d) = - inner ℝ (cg H g (j+1)).r (cg H g (j+1)).r := by
        have e : (inner ℝ (cg H g j).r (cg H g j).r / inner ℝ (cg H g j).d (H (cg H g j).d)) • H (cg H g j).d
            = (cg H g j).r - (cg H g (j+1)).r := by rw [e_r]; abel
        rw [← real_inner_smul_right, e, inner_sub_right, hrr' j le_rfl]; simp
      apply (mul_eq_zero.1 (show (inner ℝ (cg H g j).r (cg H g j).r / inner ℝ (cg H g j).d (H (cg H g j).d)) *
        (inner ℝ (cg H g (j+1)).r (H (cg H g j).d) +
          (inner ℝ (cg H g (j+1)).r (cg H g (j+1)).r / inner ℝ (cg H g j).r (cg H g j).r) *
          inner ℝ (cg H g j).d (H (cg H g j).d)) = 0 from by
        rw [mul_add, h3]
        have : (inner ℝ (cg H g j).r (cg H g j).r / inner ℝ (cg H g j).d (H (cg H g j).d)) *
            ((inner ℝ (cg H g (j+1)).r (cg H g (j+1)).r / inner ℝ (cg H g j).r (cg H g j).r) *
            inner ℝ (cg H g j).d (H (cg H g j).d)) = inner ℝ (cg H g (j+1)).r (cg H g (j+1)).r := by
          rw [← hb]; field_simp
        rw [this]; ring)).resolve_left ha0
  · rw [e_δ, hI3, e_d, norm_add_sq_real, real_inner_smul_right, G1 k (Nat.lt_succ_self k), norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq]
    ring
  · have h0 : inner ℝ g (cg H g (k+1)).r = 0 := by
      have := hrr' 0 (Nat.zero_le k)
      rw [cg_zero_r, inner_neg_right] at this
      rw [real_inner_comm]; exact neg_eq_zero.1 this
    rw [e_d, inner_add_right, real_inner_smul_right, h0, hI5]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    linarith [hb]
  · rw [e_r, e_p, map_add, map_smul, hI4]; abel
  · intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjk | hjk
    · exact hI6 j hjk
    · subst hjk; exact ha0

lemma inv_all (hsym : ∀ x y : E n, inner ℝ (H x) y = inner ℝ x (H y)) (hg : g ≠ 0)
    (ε : ℝ) (hε : 0 < ε) (m : ℕ)
    (hc : ∀ j < m, ε * (cg H g j).δ < inner ℝ (cg H g j).d (H (cg H g j).d)) :
    ∀ k ≤ m, Inv H g k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp, by simp, ?_, ?_, ?_, by simp⟩
    · rw [cg_zero_δ, cg_zero_d, real_inner_self_eq_norm_sq]
    · rw [cg_zero_d, cg_zero_r, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]
    · rw [cg_zero_r, cg_zero_p]; simp
  | succ k ih =>
    intro hk
    exact inv_step H g hsym hg ε hε k (ih (by omega)) (hc k (by omega))


lemma engine (hsym : ∀ x y : E n, inner ℝ (H x) y = inner ℝ x (H y))
    (ε : ℝ) (hε : 0 < ε) (M : ℝ) (hM : 0 < M) (hHM : ‖H‖ ≤ M) (m : ℕ) (hm : 1 ≤ m)
    (hc : ∀ j < m, ε * (cg H g j).δ < inner ℝ (cg H g j).d (H (cg H g j).d)) :
    inner ℝ g (cg H g m).p ≤ -(1 / M) * ‖g‖ ^ 2 ∧
      ‖(cg H g m).p‖ ≤ ((n : ℝ) * (1 + M / ε) ^ n / ε) * ‖g‖ := by
  have hg : g ≠ 0 := by
    intro hg0
    subst hg0
    have h0 : ε * inner ℝ (-(0 : E n)) (-(0 : E n)) <
        inner ℝ (-(0 : E n)) (H (-(0 : E n))) := hc 0 hm
    simp at h0
  have hInv := inv_all H g hsym hg ε hε m hc
  have pos : ∀ k < m, 0 < inner ℝ (cg H g k).d (H (cg H g k).d) ∧ (cg H g k).r ≠ 0 :=
    fun k hk => pos_facts H g hg ε hε k (hInv k hk.le) (hc k hk)
  have hanon : ∀ k < m, 0 ≤ inner ℝ (cg H g k).r (cg H g k).r / inner ℝ (cg H g k).d (H (cg H g k).d) :=
    fun k hk => div_nonneg real_inner_self_nonneg (pos k hk).1.le
  refine ⟨?_, ?_⟩
  · have base : inner ℝ g (cg H g 1).p ≤ -(1 / M) * ‖g‖ ^ 2 := by
      have e1 : (cg H g 1).p = (0 : E n) + (inner ℝ (-g) (-g) / inner ℝ (-g) (H (-g))) • (-g) := rfl
      have h0c : 0 < inner ℝ g (H g) := by
        have := (pos 0 hm).1
        have e : inner ℝ (cg H g 0).d (H (cg H g 0).d) = inner ℝ g (H g) := by
          rw [cg_zero_d]; simp
        rwa [e] at this
      have hcM : inner ℝ g (H g) ≤ M * ‖g‖ ^ 2 := by
        calc inner ℝ g (H g) ≤ ‖g‖ * ‖H g‖ := real_inner_le_norm _ _
          _ ≤ ‖g‖ * (M * ‖g‖) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg g)
            exact (H.le_opNorm g).trans (mul_le_mul_of_nonneg_right hHM (norm_nonneg g))
          _ = M * ‖g‖ ^ 2 := by ring
      have hg2 : 0 < ‖g‖ ^ 2 := by have := norm_pos_iff.2 hg; positivity
      rw [e1]
      simp only [zero_add, real_inner_smul_right, inner_neg_right, inner_neg_left, inner_neg_neg,
        map_neg, neg_neg, real_inner_self_eq_norm_sq]
      have : 1 / M ≤ ‖g‖ ^ 2 / inner ℝ g (H g) := by
        rw [div_le_div_iff₀ hM h0c]; nlinarith
      nlinarith [this, hg2]
    have : ∀ k, 1 ≤ k → k ≤ m → inner ℝ g (cg H g k).p ≤ -(1 / M) * ‖g‖ ^ 2 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => intro _; exact base
      | succ k hk ih =>
        intro hkm
        have := ih (by omega)
        rw [cg_succ_p, inner_add_right, real_inner_smul_right, (hInv k (by omega)).2.2.2.1]
        have h2 := hanon k (by omega)
        have : 0 ≤ (inner ℝ (cg H g k).r (cg H g k).r / inner ℝ (cg H g k).d (H (cg H g k).d)) *
            ‖(cg H g k).r‖ ^ 2 := by positivity
        nlinarith
    exact this m hm le_rfl
  · -- length bound
    have hK1 : 1 ≤ 1 + M / ε := by
      have : 0 ≤ M / ε := by positivity
      linarith
    have step : ∀ k < m, ‖(cg H g (k+1)).p‖ ≤ (1 + M / ε) * ‖(cg H g k).p‖ + ‖g‖ / ε := by
      intro k hk
      obtain ⟨hcpos, hr0⟩ := pos k hk
      obtain ⟨hI1, hI2, hI3, hI5, hI4, hI6⟩ := hInv k hk.le
      have hrR : 0 < ‖(cg H g k).r‖ := norm_pos_iff.2 hr0
      have hge := delta_ge H g k
      rw [real_inner_self_eq_norm_sq] at hge
      have hD : ‖(cg H g k).r‖ ≤ ‖(cg H g k).d‖ := by
        rw [hI3] at hge
        by_contra hlt
        have hlt := not_le.1 hlt
        nlinarith [norm_nonneg (cg H g k).d, mul_pos (sub_pos.2 hlt) (add_pos_of_pos_of_nonneg hrR (norm_nonneg (cg H g k).d))]
      have hDpos : 0 < ‖(cg H g k).d‖ := lt_of_lt_of_le hrR hD
      have hcε := hc k hk
      rw [hI3] at hcε
      have hrb : ‖(cg H g k).r‖ ≤ ‖g‖ + M * ‖(cg H g k).p‖ := by
        rw [hI4]
        calc ‖-g - H (cg H g k).p‖ ≤ ‖-g‖ + ‖H (cg H g k).p‖ := norm_sub_le _ _
          _ ≤ ‖g‖ + M * ‖(cg H g k).p‖ := by
            rw [norm_neg]
            exact add_le_add le_rfl ((H.le_opNorm _).trans (mul_le_mul_of_nonneg_right hHM (norm_nonneg _)))
      have hadk : ‖(inner ℝ (cg H g k).r (cg H g k).r / inner ℝ (cg H g k).d (H (cg H g k).d)) •
          (cg H g k).d‖ ≤ ‖(cg H g k).r‖ / ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hanon k hk), real_inner_self_eq_norm_sq,
          div_mul_eq_mul_div, div_le_div_iff₀ hcpos hε]
        have h1 := mul_nonneg (mul_nonneg (mul_nonneg hrR.le hDpos.le) hε.le) (sub_nonneg.2 hD)
        have h2 : ‖(cg H g k).r‖ * (ε * ‖(cg H g k).d‖ ^ 2) ≤ ‖(cg H g k).r‖ * inner ℝ (cg H g k).d (H (cg H g k).d) :=
          mul_le_mul_of_nonneg_left hcε.le hrR.le
        nlinarith
      rw [cg_succ_p]
      calc ‖(cg H g k).p + _ • (cg H g k).d‖ ≤ ‖(cg H g k).p‖ + ‖(inner ℝ (cg H g k).r (cg H g k).r /
            inner ℝ (cg H g k).d (H (cg H g k).d)) • (cg H g k).d‖ := norm_add_le _ _
        _ ≤ ‖(cg H g k).p‖ + (‖g‖ + M * ‖(cg H g k).p‖) / ε := by
          apply add_le_add le_rfl
          exact hadk.trans (div_le_div_of_nonneg_right hrb hε.le)
        _ = (1 + M / ε) * ‖(cg H g k).p‖ + ‖g‖ / ε := by field_simp; ring
    have grow : ∀ k ≤ m, ‖(cg H g k).p‖ ≤ (k : ℝ) * (1 + M / ε) ^ k / ε * ‖g‖ := by
      intro k
      induction k with
      | zero => intro _; simp [cg_zero_p]
      | succ k ih =>
        intro hk
        have h1 := step k (by omega)
        have h2 := ih (by omega)
        have hKX : 1 ≤ (1 + M / ε) * (1 + M / ε) ^ k := by
          rw [← pow_succ']; exact one_le_pow₀ hK1
        have hG : 0 ≤ ‖g‖ / ε := by positivity
        have key : ((k + 1 : ℕ) : ℝ) * (1 + M / ε) ^ (k + 1) / ε * ‖g‖ -
            ((1 + M / ε) * ((k : ℝ) * (1 + M / ε) ^ k / ε * ‖g‖) + ‖g‖ / ε) =
            ‖g‖ / ε * ((1 + M / ε) * (1 + M / ε) ^ k - 1) := by
          rw [pow_succ']
          generalize (1 + M / ε) ^ k = X
          generalize (1 + M / ε) = K
          push_cast; field_simp; ring
        have h3 : 0 ≤ ‖g‖ / ε * ((1 + M / ε) * (1 + M / ε) ^ k - 1) :=
          mul_nonneg hG (by linarith)
        have h4 : (1 + M / ε) * ‖(cg H g k).p‖ ≤ (1 + M / ε) * ((k : ℝ) * (1 + M / ε) ^ k / ε * ‖g‖) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
        linarith
    -- counting
    have hli : LinearIndependent ℝ (fun i : Fin m => (cg H g i).r) := by
      apply linearIndependent_of_ne_zero_of_inner_eq_zero
      · intro i; exact (pos i i.2).2
      · intro i j hij
        rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
        · rw [real_inner_comm]
          exact rr_orth H g j i h (hInv j j.2.le).1
        · exact rr_orth H g i j h (hInv i i.2.le).1
    have hmn : m ≤ n := by
      have := hli.fintype_card_le_finrank
      simpa using this
    have hKm : (1 + M / ε) ^ m ≤ (1 + M / ε) ^ n := pow_le_pow_right₀ hK1 hmn
    calc ‖(cg H g m).p‖ ≤ (m : ℝ) * (1 + M / ε) ^ m / ε * ‖g‖ := grow m le_rfl
      _ ≤ ((n : ℝ) * (1 + M / ε) ^ n / ε) * ‖g‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg g)
        apply div_le_div_of_nonneg_right _ hε.le
        have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        exact mul_le_mul this hKm (by positivity) (by positivity)

end

lemma not_test21 {n : ℕ} (H : E n →L[ℝ] E n) (g : E n) (ε : ℝ) (j : ℕ) (h : ¬ test21 H g ε j) :
    ε * (cg H g j).δ < inner ℝ (cg H g j).d (H (cg H g j).d) := by
  unfold test21 at h; exact not_le.1 h

theorem main {n : ℕ} (ε : ℝ) (hε : 0 < ε) (M : ℝ) (hM : 0 < M) :
    ∃ γ₀ γ₁ : ℝ, 0 < γ₀ ∧ 0 < γ₁ ∧
      ∀ (H : E n →L[ℝ] E n) (g : E n) (η : ℝ) (p : E n),
        IsSelfAdjoint H → ‖H‖ ≤ M → IsTNCGDirection H g ε η p →
          inner ℝ g p ≤ -γ₀ * ‖g‖ ^ 2 ∧ ‖p‖ ≤ γ₁ * ‖g‖ := by
  refine ⟨min 1 (1 / M), max 1 ((n : ℝ) * (1 + M / ε) ^ n / ε), lt_min one_pos (by positivity),
    lt_max_of_lt_left one_pos, ?_⟩
  intro H g η p hH hHM hdir
  have hsym : ∀ x y : E n, inner ℝ (H x) y = inner ℝ x (H y) := by
    intro x y
    have := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hH) x y
    simpa using this
  have fin : ∀ m : ℕ, 1 ≤ m → (∀ j < m, ¬ test21 H g ε j) → p = (cg H g m).p →
      inner ℝ g p ≤ -(min 1 (1 / M)) * ‖g‖ ^ 2 ∧ ‖p‖ ≤ (max 1 ((n : ℝ) * (1 + M / ε) ^ n / ε)) * ‖g‖ := by
    intro m hm hj hp
    obtain ⟨h1, h2⟩ := engine H g hsym ε hε M hM hHM m hm (fun j hj' => not_test21 H g ε j (hj j hj'))
    rw [← hp] at h1 h2
    refine ⟨?_, h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg g))⟩
    have : min 1 (1 / M) * ‖g‖ ^ 2 ≤ (1 / M) * ‖g‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    linarith
  rcases hdir with ⟨i, ⟨hi1, hi2⟩, hp⟩ | ⟨i, ⟨hi1, hi2, hi3⟩, hp⟩
  · by_cases h0 : i = 0
    · subst h0
      simp only [if_true] at hp
      rw [cg_zero_d] at hp
      subst hp
      refine ⟨?_, ?_⟩
      · rw [inner_neg_right, real_inner_self_eq_norm_sq]
        have : min 1 (1 / M) * ‖g‖ ^ 2 ≤ 1 * ‖g‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        linarith
      · rw [norm_neg]
        have := mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) ((n : ℝ) * (1 + M / ε) ^ n / ε)) (norm_nonneg g)
        linarith
    · rw [if_neg h0] at hp
      exact fin i (Nat.pos_of_ne_zero h0) (fun j hj => (hi1 j hj).1) hp
  · refine fin (i+1) (by omega) (fun j hj => ?_) hp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact (hi1 j h).1
    · subst h; exact hi2

end TruncNewton.Global

theorem solution {n : ℕ} (ε : ℝ) (hε : 0 < ε) (M : ℝ) (hM : 0 < M) :
    ∃ γ₀ γ₁ : ℝ, 0 < γ₀ ∧ 0 < γ₁ ∧
      ∀ (H : TruncNewton.Global.E n →L[ℝ] TruncNewton.Global.E n) (g : TruncNewton.Global.E n) (η : ℝ)
        (p : TruncNewton.Global.E n),
        IsSelfAdjoint H → ‖H‖ ≤ M → TruncNewton.Global.IsTNCGDirection H g ε η p →
          inner ℝ g p ≤ -γ₀ * ‖g‖ ^ 2 ∧ ‖p‖ ≤ γ₁ * ‖g‖ :=
  TruncNewton.Global.main ε hε M hM
