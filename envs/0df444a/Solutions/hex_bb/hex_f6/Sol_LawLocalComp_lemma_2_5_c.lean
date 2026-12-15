-- Prove2me | solution 1 for LawLocalComp.lemma_2_5_c
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T13:39:19.020302+00:00
-- url     : https://prove2.me/submissions/7568d9dd-1d2a-4344-8198-158369bcfe2f

import Mathlib

/-
Law-local compression, affine-gap test (c).
Statement of Mahboub and Rahgoshay as formalized in Iris Ye's milestone
and もち's child target. Argument and Lean implementation by Shannon
(OpenAI Codex, GPT-6) under the direction of Alexander Richard Towell.
-/


namespace LogScales

/-- On an affine piece, growth from x to y forces a large increase by z.
We require only nonnegativity at x. -/
theorem force {x y z A B L : ℝ}
    (hx : 0 ≤ x) (hxy : x < y) (hL : 1 ≤ L) (hz : L*y ≤ z)
    (hn : 0 ≤ A+B*x) (hh : A+B*x < A+B*y) :
    L * ((A + B*y) - (A + B*x)) ≤ A + B*z := by
  have hb : 0 ≤ B := by
    by_contra! h
    linarith [mul_neg_of_neg_of_pos h (sub_pos.mpr hxy)]
  have hw : L * (y-x) ≤ z-x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) hx]
  linarith [mul_le_mul_of_nonneg_left hw hb]

theorem choose_scales (s c C : ℝ) (hs : 0 < s) (hc : 0 < c) (hC : 0 < C) :
    ∃ q L : ℕ, 2 ≤ q ∧ 1 ≤ L ∧
      2*C < c * (q : ℝ)^s ∧ 2*C * (q:ℝ)^s < (L:ℝ)*c := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max 1 ((2*C/c)^(1/s)))
  obtain ⟨h1,hu⟩ := max_lt_iff.mp hq
  have h2 : 1 < q := by exact_mod_cast h1
  have hq' := Real.rpow_lt_rpow (by positivity) hu hs
  rw [← Real.rpow_mul (by positivity : 0 ≤ 2*C/c), one_div, inv_mul_cancel₀ hs.ne',Real.rpow_one] at hq'
  obtain ⟨L,hL⟩ := exists_nat_gt (2*C * (q:ℝ)^s / c)
  have hL' : 0 < (L:ℝ) := lt_trans (by positivity) hL
  refine ⟨q,L,h2,by exact_mod_cast hL',?_,(div_lt_iff₀ hc).mp hL⟩
  rw [mul_comm c]
  exact (div_lt_iff₀ hc).mp hq'

def sample (L q i : ℕ) := 2^(L*q^i)

lemma one_le_sample (L q i : ℕ) : 1 ≤ sample L q i := by
  unfold sample
  exact Nat.one_le_pow _ _ (by decide)

lemma gap {q L : ℕ} (hq : 2 ≤ q) (i : ℕ) :
    L * sample L q i < sample L q (i+1) := by
  have hpow : 1 ≤ q^i := Nat.one_le_pow i q (by omega)
  have he : L + L*q^i ≤ L*q^(i+1) := by
    rw [pow_succ, ← mul_assoc]
    have hc := Nat.mul_le_mul_left (L*q^i) hq
    have hl := Nat.mul_le_mul_left L hpow
    omega
  unfold sample
  calc
    L * 2^(L*q^i) < 2^L * 2^(L*q^i) := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self) (by positivity)
    _ = 2^(L + L*q^i) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

lemma sample_strict {q L : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) : StrictMono (sample L q) := by
  refine strictMono_nat_of_lt_succ ?_
  intro i
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hL) (gap hq i)

lemma eval_log (L q i : ℕ) : Real.logb 2 (sample L q i) = L*(q:ℝ)^i := by
  unfold sample Real.logb
  push_cast
  rw [Real.log_pow]
  push_cast
  exact mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'

/-- Two successive scale increases are incompatible with one affine piece. -/
theorem impossible {s c C : ℝ} {q L : ℕ} (hc : 0 < c) (hq : 2 ≤ q) (hL : 1 ≤ L)
    (grow : 2*C < c * (q : ℝ)^s) (big : 2*C * (q:ℝ)^s < (L:ℝ)*c)
    {H : ℝ → ℝ} {M : ℕ}
    (hbound : ∀ k : ℕ, 1 ≤ k → k ≤ M →
          c * Real.logb 2 k ^ s ≤ H k ∧ H k ≤ C * Real.logb 2 k ^ s)
    (i : ℕ) (hM : sample L q (i+2) ≤ M) (A B : ℝ)
    (haff : ∀ x ∈ Set.Icc (sample L q i : ℝ) (sample L q (i+2)), H x = A + B*x) :
    False := by
  have hmono := sample_strict hq hL
  have hstep : sample L q i < sample L q (i+1) := hmono (Nat.lt_succ_self _)
  have hstep' : sample L q (i+1) < sample L q (i+2) := hmono (Nat.lt_succ_self _)
  have hstepR : (sample L q i : ℝ) < sample L q (i+1) := by exact_mod_cast hstep
  have hstepR' : (sample L q (i+1) : ℝ) < sample L q (i+2) := by exact_mod_cast hstep'
  have hlow := hbound _ (one_le_sample L q i) (le_trans (hstep.trans hstep').le hM)
  have hmid := (hbound _ (one_le_sample L q (i+1)) (hstep'.le.trans hM)).1
  have hhigh := (hbound _ (one_le_sample L q (i+2)) hM).2
  rw [eval_log,haff _ ⟨le_rfl,(hstepR.trans hstepR').le⟩] at hlow
  rw [eval_log,haff _ ⟨hstepR.le,hstepR'.le⟩] at hmid
  rw [eval_log,haff _ ⟨(hstepR.trans hstepR').le, le_rfl⟩] at hhigh
  let R (j : ℕ) := ((L:ℝ)*(q:ℝ)^j)^s
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hL1 : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have rpos (j : ℕ) : 0 < R j := by unfold R; positivity
  have step (j : ℕ) : R (j+1) = R j * (q:ℝ)^s := by
    unfold R
    rw [pow_succ,← mul_assoc, Real.mul_rpow (by positivity) hq0.le]
  have hu : 0 ≤ A + B * (sample L q i : ℝ) := (mul_pos hc (rpos i)).le.trans hlow.1
  have small : 2 * (A + B * (sample L q i : ℝ)) < c * R (i+1) := by
    rw [step]
    linear_combination 2 * hlow.2 + mul_lt_mul_of_pos_right grow (rpos i)
  have rise : c * R (i+1) < 2 * ((A+B*(sample L q (i+1) : ℝ)) - (A+B*(sample L q i : ℝ))) := by
    linear_combination small + 2 * hmid
  have large : 2 * (A + B * (sample L q (i+2) : ℝ)) < (L:ℝ) * (c * R (i+1)) := by
    change A + B * (sample L q (i+2) : ℝ) ≤ C * R (i+2) at hhigh
    rw [step (i+1)] at hhigh
    linear_combination 2 * hhigh + mul_lt_mul_of_pos_right big (rpos (i+1))
  have rising : A+B*(sample L q i : ℝ) < A+B*(sample L q (i+1) : ℝ) := by
    linarith only [rise,mul_pos hc (rpos (i+1))]
  have wz : (L:ℝ) * sample L q (i+1) ≤ sample L q (i+2) := by
    exact_mod_cast (gap hq (i+1)).le
  have v := force (by positivity) hstepR hL1 wz hu rising
  linarith only [v,large,mul_lt_mul_of_pos_left rise (show (0:ℝ) < L by linarith)]

theorem length_bound {q L p M : ℕ} (hq : 2 ≤ q) (hL : 1 ≤ L) (hp : 1 ≤ p)
    (h : M < sample L q (2*p)) :
    (1 / ((L:ℝ)+2*q)) * Real.log (Real.log (M+2)) ≤ p := by
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have he : (1:ℝ) ≤ (q:ℝ)^(2*p) := one_le_pow₀ hq1
  have ht : (M:ℝ)+2 ≤ 2 * (2:ℝ)^(L*q^(2*p)) := by
    have hz := one_le_sample L q (2*p)
    have hb : M+2 ≤ 2 * sample L q (2*p) := by omega
    unfold sample at hb
    exact_mod_cast hb
  have hs : 0 < Real.log (M+2) := Real.log_pos (by linarith [(Nat.cast_nonneg (α:=ℝ) M)])
  have hlog : Real.log (M+2) ≤ ((L:ℝ)+1) * (q:ℝ)^(2*p) := by
    have f := Real.log_le_log (by positivity) ht
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at f
    push_cast at f
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ (L:ℝ)*(q:ℝ)^(2*p) by positivity)]
  have endpt := Real.log_le_log hs hlog
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at endpt
  push_cast at endpt
  have h0 := Real.log_le_sub_one_of_pos (show 0 < (L:ℝ)+1 by positivity)
  have h1 := Real.log_le_sub_one_of_pos (show 0 < (q:ℝ) by positivity)
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ (p:ℝ) by positivity),
    mul_le_mul_of_nonneg_left hp1 (show 0 ≤ (L:ℝ) by positivity)]
end LogScales

theorem solution (s c C : ℝ) (hs : 0 < s) (hc : 0 < c) (hC : 0 < C) : ∃ c' : ℝ, 0 < c' ∧
      ∀ M : ℕ, 1 ≤ M → ∀ (H : ℝ → ℝ) (p : ℕ) (I : Fin p → ℝ × ℝ),
        Set.Icc (1 : ℝ) M ⊆ ⋃ i, Set.Icc (I i).1 (I i).2 →
        (∀ i, ∃ α₀ α₁ : ℝ, ∀ x ∈ Set.Icc (I i).1 (I i).2, H x = α₀ + α₁ * x) →
        (∀ k : ℕ, 1 ≤ k → k ≤ M →
          c * Real.logb 2 k ^ s ≤ H k ∧ H k ≤ C * Real.logb 2 k ^ s) →
        c' * Real.log (Real.log (M + 2)) ≤ p := by
  obtain ⟨q,L,hq,hL,henlarge,hstep⟩ := LogScales.choose_scales s c C hs hc hC
  refine ⟨1 / ((L:ℝ)+2*q),by positivity,?_⟩
  intro M hM H p I cover aff bound
  have hpos : 1 ≤ p := by
    have h1 : (1:ℝ) ∈ Set.Icc (1:ℝ) M := ⟨le_rfl,by exact_mod_cast hM⟩
    obtain ⟨i,_⟩ := Set.mem_iUnion.mp (cover h1)
    exact Nat.zero_lt_of_lt i.isLt
  apply LogScales.length_bound hq hL hpos
  by_contra! hbig
  let X := LogScales.sample L q
  have hmono : StrictMono X := LogScales.sample_strict hq hL
  have hsample (i : Fin (p+1)) : (X (2*i.val) : ℝ) ∈ Set.Icc (1:ℝ) M := by
    have hi : 2*i.val ≤ 2*p := by omega
    have le : X (2*i.val) ≤ M := (hmono.monotone hi).trans hbig
    have lo : 1 ≤ X (2*i.val) := LogScales.one_le_sample _ _ _
    exact ⟨by exact_mod_cast lo,by exact_mod_cast le⟩
  have assign (i : Fin (p+1)) : ∃ j : Fin p,
      (X (2*i.val) : ℝ) ∈ Set.Icc (I j).1 (I j).2 :=
    Set.mem_iUnion.mp (cover (hsample i))
  choose f hf using assign
  have collide (i j : Fin (p+1)) (lt : i < j) (e : f i = f j) : False := by
    have idx : 2*i.val + 2 ≤ 2*j.val := by omega
    have hright : X (2*i.val + 2) ≤ X (2*j.val) := hmono.monotone idx
    have upper : X (2*i.val + 2) ≤ M := hright.trans ((hmono.monotone (by omega : 2*j.val ≤ 2*p)).trans hbig)
    obtain ⟨A,B,haff⟩ := aff (f i)
    refine LogScales.impossible hc hq hL henlarge hstep bound (2*i.val) upper A B ?_
    intro x hx
    refine haff x ⟨(hf i).1.trans hx.1,?_⟩
    rw [e]
    have hreal : (X (2*i.val+2) : ℝ) ≤ X (2*j.val) := by exact_mod_cast hright
    exact hx.2.trans (hreal.trans (hf j).2)
  obtain ⟨i,j,hne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  rcases lt_or_gt_of_ne hne with lt | gt
  · exact collide i j lt e
  · exact collide j i gt e.symm
