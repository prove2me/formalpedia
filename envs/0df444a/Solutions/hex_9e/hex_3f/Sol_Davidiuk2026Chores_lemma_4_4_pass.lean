-- Prove2me | solution 1 for Davidiuk2026Chores.lemma_4_4_pass
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:19:46.710893+00:00
-- url     : https://prove2.me/submissions/951b0bd7-c0df-4776-a22d-21ef9efb29aa

import Mathlib
import Definitions.hex_eb.hex_91.Def_Davidiuk2026Chores_Defs

set_option autoImplicit false

namespace Davidiuk2026Chores

open Finset

/-! Water-filling lemmas (3) and Lemma 4.1 (our earlier accepted proofs, inlined). -/

theorem wfStep_spec {n : ℕ} (ρ : ℝ) (b : Fin n → ℕ) (a : Fin n → ℕ) (h : (univ : Finset (Fin n)).Nonempty) :
    ∃ k, (∀ j, (a k : ℝ) + ρ * b k ≤ a j + ρ * b j) ∧
      wfStep ρ b a = Function.update a k (a k + 1) := by
  unfold wfStep
  rw [dif_pos h]
  refine ⟨_, fun j => ?_, rfl⟩
  have hmem := max'_mem (univ.filter fun i => (a i : ℝ) + ρ * b i =
      univ.inf' h (fun j => (a j : ℝ) + ρ * b j)) (by
        obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' h (fun j => (a j : ℝ) + ρ * b j)
        exact ⟨i, by simp [hi]⟩)
  rw [mem_filter] at hmem
  rw [hmem.2]
  exact inf'_le _ (mem_univ j)

theorem wf_eq3 (n : ℕ) (ρ : ℝ) (b : Fin n → ℕ) (s : ℕ) (i : Fin n) (hi : 0 < wf ρ b s i)
    (j : Fin n) : (wf ρ b s i : ℝ) - 1 + ρ * b i ≤ wf ρ b s j + ρ * b j := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ i⟩
  induction s generalizing i j with
  | zero => simp [wf] at hi
  | succ s ih =>
    obtain ⟨k, hk, hstep⟩ := wfStep_spec ρ b (wf ρ b s) hne
    have hw : wf ρ b (s + 1) = Function.update (wf ρ b s) k (wf ρ b s k + 1) := hstep
    have hge : ∀ l, (wf ρ b s l : ℝ) ≤ wf ρ b (s + 1) l := by
      intro l
      rw [hw]
      by_cases hl : l = k
      · subst hl; rw [Function.update_self]; push_cast; linarith
      · rw [Function.update_of_ne hl]
    by_cases hik : i = k
    · subst hik
      have e1 := hge j
      have e2 := hk j
      rw [hw] at e1 ⊢
      rw [Function.update_self]
      push_cast
      linarith
    · have hi' : 0 < wf ρ b s i := by
        rw [hw, Function.update_of_ne hik] at hi; exact hi
      have h1 := ih i hi' j
      have h2 := hge j
      rw [hw, Function.update_of_ne hik]
      rw [hw] at h2
      linarith

/-! ### Lemma 4.1: agents holding type `A` satisfy EFX -/

theorem lemma_4_1 (n mA : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (b : Fin n → ℕ) (t : Fin n) (ht : 1 ≤ r t) (hbt : ∀ j, t < j → b j = 0)
    (hp : IsThresholdProper r (wf (r t) b mA) b t) (i : Fin n) (hi : 1 ≤ wf (r t) b mA i)
    (j : Fin n) :
    (cost (fun _ => 1) r i (wf (r t) b mA i) (b i) - 1 ≤
        cost (fun _ => 1) r i (wf (r t) b mA j) (b j)) ∧
    (1 ≤ b i → cost (fun _ => 1) r i (wf (r t) b mA i) (b i) - r i ≤
        cost (fun _ => 1) r i (wf (r t) b mA j) (b j)) := by
  have hri0 : 0 < r i := hr i
  set a := wf (r t) b mA with ha
  set ρ := r t with hρ
  have h3 := wf_eq3 n ρ b mA i hi j
  rw [← ha] at h3
  have hai : (1 : ℝ) ≤ a i := by exact_mod_cast hi
  have hbj : (0 : ℝ) ≤ b j := by positivity
  have haj : (0 : ℝ) ≤ a j := by positivity
  simp only [cost, one_mul]
  rcases lt_trichotomy i t with hit | hit | hit
  · have hri : r i ≤ ρ := hmono hit.le
    have hpi := hp.1 i hit
    have g1 : (a i : ℝ) + r i * b i - 1 ≤ a j + r i * b j := by
      rcases le_or_gt (b j) (b i) with hb | hb
      · have hb' : (b j : ℝ) ≤ b i := by exact_mod_cast hb
        nlinarith [mul_nonneg (sub_nonneg.mpr hri) (sub_nonneg.mpr hb')]
      · have hb' : (b i : ℝ) + 1 ≤ b j := by
          have : b i + 1 ≤ b j := hb
          exact_mod_cast this
        nlinarith [hri0]
    exact ⟨g1, fun _ => by linarith⟩
  · subst hit
    exact ⟨by linarith, fun _ => by linarith⟩
  · have hri : ρ ≤ r i := hmono hit.le
    have hbi : b i = 0 := hbt i hit
    refine ⟨?_, fun h => by rw [hbi] at h; exact absurd h (by norm_num)⟩
    rw [hbi]
    rw [hbi] at h3
    push_cast at h3 ⊢
    nlinarith [mul_le_mul_of_nonneg_right hri hbj]

/-! ### New shared lemmas -/

theorem wfStep_strict {n : ℕ} (ρ : ℝ) (b : Fin n → ℕ) (a : Fin n → ℕ)
    (h : (univ : Finset (Fin n)).Nonempty) :
    ∃ k, (∀ j, (a k : ℝ) + ρ * b k ≤ a j + ρ * b j) ∧
      (∀ j, k < j → (a k : ℝ) + ρ * b k < a j + ρ * b j) ∧
      wfStep ρ b a = Function.update a k (a k + 1) := by
  unfold wfStep
  rw [dif_pos h]
  have hne : (univ.filter fun i => (a i : ℝ) + ρ * b i =
      univ.inf' h (fun j => (a j : ℝ) + ρ * b j)).Nonempty := by
    obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' h (fun j => (a j : ℝ) + ρ * b j)
    exact ⟨i, by simp [hi]⟩
  have hmem := max'_mem _ hne
  rw [mem_filter] at hmem
  refine ⟨_, fun j => ?_, fun j hj => ?_, rfl⟩
  · rw [hmem.2]
    exact inf'_le _ (mem_univ j)
  · rw [hmem.2]
    refine lt_of_le_of_ne (inf'_le _ (mem_univ j)) fun he => ?_
    exact absurd (le_max' _ j (mem_filter.mpr ⟨mem_univ j, he.symm⟩)) (not_le.mpr hj)

theorem wf_sum (n : ℕ) (ρ : ℝ) (b : Fin n → ℕ) (h : (univ : Finset (Fin n)).Nonempty) (s : ℕ) :
    ∑ i, wf ρ b s i = s := by
  induction s with
  | zero => simp [wf]
  | succ s ih =>
    obtain ⟨k, _, hstep⟩ := wfStep_spec ρ b (wf ρ b s) h
    have hw : wf ρ b (s + 1) = Function.update (wf ρ b s) k (wf ρ b s k + 1) := hstep
    rw [hw, sum_update_of_mem (mem_univ k)]
    rw [← add_sum_erase _ _ (mem_univ k), ← sdiff_singleton_eq_erase] at ih
    omega

theorem wf_strict (n : ℕ) (ρ : ℝ) (b : Fin n → ℕ) (s : ℕ) (i : Fin n) (hi : 0 < wf ρ b s i)
    (j : Fin n) (hij : i < j) :
    (wf ρ b s i : ℝ) - 1 + ρ * b i < wf ρ b s j + ρ * b j := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ i⟩
  induction s with
  | zero => simp [wf] at hi
  | succ s ih =>
    obtain ⟨k, _, hk, hstep⟩ := wfStep_strict ρ b (wf ρ b s) hne
    have hw : wf ρ b (s + 1) = Function.update (wf ρ b s) k (wf ρ b s k + 1) := hstep
    have hge : (wf ρ b s j : ℝ) ≤ wf ρ b (s + 1) j := by
      rw [hw]
      by_cases hl : j = k
      · subst hl; rw [Function.update_self]; push_cast; linarith
      · rw [Function.update_of_ne hl]
    by_cases hik : i = k
    · subst hik
      have e2 := hk j hij
      have e3 : (wf ρ b (s + 1) i : ℝ) = wf ρ b s i + 1 := by
        rw [hw, Function.update_self]; push_cast; rfl
      linarith
    · have e3 : wf ρ b (s + 1) i = wf ρ b s i := by rw [hw, Function.update_of_ne hik]
      rw [e3] at hi ⊢
      linarith [ih hi]

theorem bvec_gt {n : ℕ} (mB : ℕ) (t : Fin n) (k : ℕ) (j : Fin n) (h : t < j) :
    bvec mB t k j = 0 := by
  unfold bvec
  rw [if_neg (not_lt.mpr h.le), if_neg (ne_of_gt h)]

theorem bvec_self {n : ℕ} (mB : ℕ) (t : Fin n) (k : ℕ) : bvec mB t k t = k := by
  simp [bvec]

/-- At the last stage for pivot `t` the agents up to `t` share `mB` evenly. -/
theorem bvec_end {n : ℕ} (mB : ℕ) (t i : Fin n) (h : i ≤ t) :
    bvec mB t (mB / (t.val + 1)) i =
      mB / (t.val + 1) + if i.val < mB % (t.val + 1) then 1 else 0 := by
  have hdm := Nat.div_add_mod mB (t.val + 1)
  have hml : mB % (t.val + 1) < t.val + 1 := Nat.mod_lt mB (Nat.succ_pos t.val)
  rcases h.lt_or_eq with hlt | heq
  · unfold bvec
    rw [if_pos hlt]
    have hv : i.val < t.val := hlt
    generalize mB / (t.val + 1) = q at *
    generalize mB % (t.val + 1) = s at *
    have e : mB - q = t.val * q + s := by
      have : (t.val + 1) * q = t.val * q + q := by ring
      omega
    rw [e, Nat.mul_add_div (by omega), Nat.mul_add_mod]
    rcases (Nat.lt_succ_iff.mp hml).lt_or_eq with hs | hs
    · rw [Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs]; rfl
    · subst hs
      rw [Nat.div_self (by omega), Nat.mod_self]
      simp [hv]
  · subst heq
    rw [bvec_self, if_neg (by omega)]
    rfl

/-- Only agents holding no `A` chore need checking. -/
theorem efx_reduce (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (t : Fin n) (hρ : 1 ≤ r t) (k : ℕ) (hX : WProper r mA mB t k)
    (H : ∀ i j, i ≤ t → avec r mA mB t k i = 0 → 1 ≤ bvec mB t k i →
      r i * bvec mB t k i - r i ≤ avec r mA mB t k j + r i * bvec mB t k j) :
    IsEFX (fun _ => 1) r (avec r mA mB t k) (bvec mB t k) := by
  have hp : IsThresholdProper r (wf (r t) (bvec mB t k) mA) (bvec mB t k) t :=
    ⟨hX, fun j hj => by rw [bvec_gt mB t k j hj]; simp⟩
  intro i j
  rcases Nat.eq_zero_or_pos (avec r mA mB t k i) with h0 | h0
  · refine ⟨fun h => by omega, fun h => ?_⟩
    have hit : i ≤ t := by
      by_contra hc
      rw [bvec_gt mB t k i (not_le.mp hc)] at h
      omega
    have := H i j hit h0 h
    simp only [cost, h0, Nat.cast_zero, one_mul, zero_add]
    exact this
  · have := lemma_4_1 n mA r hr hmono (bvec mB t k) t hρ (fun j hj => bvec_gt mB t k j hj) hp i h0 j
    exact ⟨fun _ => this.1, this.2⟩


end Davidiuk2026Chores

open Finset Davidiuk2026Chores

theorem solution (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (t : Fin n) (hρ : 1 ≤ r t) (hX : WProper r mA mB t (mB / (t.val + 1)))
    (hat : (avec r mA mB t (mB / (t.val + 1)) t : ℝ) < r t) (t' : Fin n)
    (ht' : t'.val = t.val + 1) :
    WProper r mA mB t' 0 := by
  have _ := hr
  have hbb : bvec mB t' 0 = bvec mB t (mB / (t.val + 1)) := by
    funext i
    rcases le_or_gt i t with hi | hi
    · rw [bvec_end mB t i hi]
      have hit : i < t' := by
        have : i.val ≤ t.val := hi
        exact Fin.lt_def.mpr (by omega)
      unfold bvec
      rw [if_pos hit, ht', Nat.sub_zero]
    · rw [bvec_gt mB t _ i hi]
      have hit : t' ≤ i := by
        have : t.val < i.val := hi
        exact Fin.le_def.mpr (by omega)
      rcases hit.lt_or_eq with h | h
      · exact bvec_gt mB t' 0 i h
      · rw [← h, bvec_self]
  have htt : t ≤ t' := Fin.le_def.mpr (by omega)
  have hσ : r t ≤ r t' := hmono htt
  intro p hp
  by_contra hcon
  rw [not_lt] at hcon
  unfold avec at hcon hat
  unfold WProper avec at hX
  rw [hbb] at hcon
  have hpt : p ≤ t := by
    have : p.val < t'.val := hp
    exact Fin.le_def.mpr (by omega)
  have hap : (wf (r t) (bvec mB t (mB / (t.val + 1))) mA p : ℝ) < r p := by
    rcases hpt.lt_or_eq with h | h
    · exact hX p h
    · rw [h]; exact hat
  have hrp : r p ≤ r t := hmono hpt
  generalize bvec mB t (mB / (t.val + 1)) = b at *
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨p, mem_univ p⟩
  have s1 := wf_sum n (r t) b hne mA
  have s2 := wf_sum n (r t') b hne mA
  have hlt : wf (r t) b mA p < wf (r t') b mA p := by exact_mod_cast hap.trans_le hcon
  have hex : ∃ i, wf (r t') b mA i < wf (r t) b mA i := by
    by_contra hno
    push Not at hno
    have := sum_lt_sum (fun i _ => hno i) ⟨p, mem_univ p, hlt⟩
    omega
  obtain ⟨i, hi⟩ := hex
  have e1 := wf_eq3 n (r t) b mA i (by omega) p
  have e2 := wf_eq3 n (r t') b mA p (by omega) i
  have c1 : (wf (r t) b mA p : ℝ) + 1 ≤ wf (r t') b mA p := by exact_mod_cast hlt
  have c2 : (wf (r t') b mA i : ℝ) + 1 ≤ wf (r t) b mA i := by exact_mod_cast hi
  have c3 : (0 : ℝ) ≤ wf (r t') b mA i := Nat.cast_nonneg _
  rcases lt_trichotomy (b i) (b p) with h | h | h
  · have h' : (b i : ℝ) < b p := by exact_mod_cast h
    have hrr : r t' = r t := by
      refine le_antisymm ?_ hσ
      by_contra hc
      rw [not_le] at hc
      nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr h')]
    rw [hrr] at hlt
    exact lt_irrefl _ hlt
  · rw [h] at e1 e2
    rcases lt_trichotomy i p with hip | hip | hip
    · have := wf_strict n (r t) b mA i (by omega) p hip
      rw [h] at this
      linarith
    · subst hip; omega
    · have := wf_strict n (r t') b mA p (by omega) i hip
      rw [h] at this
      linarith
  · have h' : (b p : ℝ) + 1 ≤ b i := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left h' (zero_le_one.trans hρ)]
