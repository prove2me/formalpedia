-- Prove2me | solution 1 for Davidiuk2026Chores.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:24:35.99653+00:00
-- url     : https://prove2.me/submissions/59eb46ed-fcce-4d25-9484-fe67d5396196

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

/-- Moving one `B` chore from the earlier agents to the pivot: a donor `δ` loses it. -/
theorem bvec_donor {n : ℕ} (mB : ℕ) (t : Fin n) (ht : 1 ≤ t.val) (k : ℕ)
    (hk : k < mB / (t.val + 1)) :
    ∃ (δ : Fin n) (e : ℕ), δ < t ∧ k ≤ e ∧
      (∀ i, i < t → bvec mB t k i = e + if i ≤ δ then 1 else 0) ∧
      (∀ i, i < t → bvec mB t (k + 1) i = e + if i < δ then 1 else 0) := by
  have hm : (k + 1) * (t.val + 1) ≤ mB := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp hk
  have hm' : t.val * (k + 1) + (k + 1) ≤ mB := by
    calc t.val * (k + 1) + (k + 1) = (k + 1) * (t.val + 1) := by ring
      _ ≤ mB := hm
  have hdm := Nat.div_add_mod (mB - k) t.val
  have hml : (mB - k) % t.val < t.val := Nat.mod_lt _ ht
  have hq : k + 1 ≤ (mB - k) / t.val := by
    rw [Nat.le_div_iff_mul_le ht, mul_comm]
    omega
  have hsub : mB - (k + 1) = (mB - k) - 1 := by omega
  have htn := t.isLt
  generalize hqq : (mB - k) / t.val = q at *
  generalize hss : (mB - k) % t.val = s at *
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    obtain ⟨e, rfl⟩ : ∃ e, q = e + 1 := ⟨q - 1, by omega⟩
    have e1 : mB - (k + 1) = t.val * e + (t.val - 1) := by
      have : t.val * (e + 1) = t.val * e + t.val := by ring
      omega
    refine ⟨⟨t.val - 1, by omega⟩, e, Fin.lt_def.mpr (by simp only; omega), by omega,
      fun i hi => ?_, fun i hi => ?_⟩
    · have hi' : i.val < t.val := hi
      unfold bvec
      rw [if_pos hi, hqq, hss, if_neg (by omega),
        if_pos (Fin.le_def.mpr (by simp only; omega))]
    · have hi' : i.val < t.val := hi
      unfold bvec
      rw [if_pos hi, e1, Nat.mul_add_div ht, Nat.mul_add_mod, Nat.div_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      rfl
  · have e1 : mB - (k + 1) = t.val * q + (s - 1) := by omega
    refine ⟨⟨s - 1, by omega⟩, q, Fin.lt_def.mpr (by simp only; omega), by omega,
      fun i hi => ?_, fun i hi => ?_⟩
    · unfold bvec
      rw [if_pos hi, hqq, hss]
      congr 1
      refine if_congr ?_ rfl rfl
      rw [Fin.le_def]
      simp only
      omega
    · unfold bvec
      rw [if_pos hi, e1, Nat.mul_add_div ht, Nat.mul_add_mod, Nat.div_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      rfl

/-- The load bound (9): if agent `p` violates properness after the move, then before the move
every agent has load at least `ρ b⁺_p + κ - ρ + r_p`, where `κ < r_p`. -/
theorem load_bound (n mA : ℕ) (ρ rp : ℝ) (b b' : Fin n → ℕ) (t δ p : Fin n) (e κ : ℕ)
    (hδ : δ < t) (hp : p < t) (hρp : rp ≤ ρ) (hκ1 : (κ : ℝ) < rp)
    (hb : ∀ i, i < t → b i = e + if i ≤ δ then 1 else 0)
    (hb' : ∀ i, i < t → b' i = e + if i < δ then 1 else 0)
    (hbt : b' t = b t + 1) (hbg : ∀ i, t < i → b' i = b i)
    (hv : rp ≤ wf ρ b' mA p) (j : Fin n) :
    ρ * b' p + κ - ρ + rp ≤ wf ρ b mA j + ρ * b j := by
  by_contra hcon
  rw [not_le] at hcon
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨p, mem_univ p⟩
  have s1 := wf_sum n ρ b hne mA
  have s2 := wf_sum n ρ b' hne mA
  have h1 := fun i hi => wf_eq3 n ρ b mA i hi j
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have hcp : κ + 1 ≤ wf ρ b' mA p := by
    have : (κ : ℝ) < wf ρ b' mA p := hκ1.trans_le hv
    exact_mod_cast this
  have hcp' : (κ : ℝ) + 1 ≤ wf ρ b' mA p := by exact_mod_cast hcp
  have h2 := wf_eq3 n ρ b' mA p (by omega)
  generalize wf ρ b mA = a at *
  generalize wf ρ b' mA = a' at *
  -- `N i` is `a i`, plus one for the agent `j` of small load
  have hN : ∀ i, a i + (if i = j then 1 else 0) = 0 ∨
      ((a i + (if i = j then 1 else 0) : ℕ) : ℝ) - 1 + ρ * b i < ρ * b' p + κ - ρ + rp := by
    intro i
    by_cases hij : i = j
    · subst hij
      right
      rw [if_pos rfl]
      push_cast
      linarith
    · rw [if_neg hij, Nat.add_zero]
      rcases Nat.eq_zero_or_pos (a i) with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (by linarith [h1 i h0])
  -- gains: `X` at the donor and `Y` at `p`, with `X + Y = κ + 1`
  obtain ⟨X, Y, hXY, hG⟩ : ∃ X Y : ℕ, X + Y = κ + 1 ∧ ∀ i,
      a i + (if i = j then 1 else 0) + (if i = δ then X else 0) + (if i = p then Y else 0) ≤
        a' i + (if i = t then κ + 1 else 0) := by
    have hpt : p ≠ t := hp.ne
    have hδt : δ ≠ t := hδ.ne
    -- the pivot, and every agent outside `{t, δ}`
    have hT : a t + (if t = j then 1 else 0) ≤ a' t + (κ + 1) := by
      rcases hN t with h | h
      · omega
      · have h3 := h2 t
        rw [hbt] at h3
        generalize a t + (if t = j then 1 else 0) = N at *
        push_cast at h3
        have : (N : ℝ) < ((a' t + (κ + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hO : ∀ i, i ≠ t → i ≠ δ → a i + (if i = j then 1 else 0) ≤ a' i := by
      intro i hit hid
      have hbe : b' i = b i := by
        rcases lt_or_gt_of_ne hit with h | h
        · rw [hb i h, hb' i h]
          congr 1
          exact if_congr ⟨le_of_lt, fun h' => lt_of_le_of_ne h' hid⟩ rfl rfl
        · exact hbg i h
      rcases hN i with h | h
      · omega
      · have h3 := h2 i
        rw [hbe] at h3
        generalize a i + (if i = j then 1 else 0) = N at *
        have : (N : ℝ) < ((a' i + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hbδ : b δ = e + 1 := by rw [hb δ hδ, if_pos le_rfl]
    have hb'δ : b' δ = e := by rw [hb' δ hδ, if_neg (lt_irrefl _)]; rfl
    have hNδ := hN δ
    have h2δ := h2 δ
    rw [hbδ] at hNδ
    rw [hb'δ] at h2δ
    rcases lt_or_ge p δ with hpd | hpd
    · have hb'p : b' p = e + 1 := by rw [hb' p hp, if_pos hpd]
      rw [hb'p] at hNδ h2δ
      refine ⟨κ + 1, 0, rfl, fun i => ?_⟩
      rw [ite_self, Nat.add_zero]
      by_cases hit : i = t
      · subst hit; rw [if_neg hδt.symm, if_pos rfl]; exact hT
      rw [if_neg hit]
      by_cases hid : i = δ
      · subst hid
        rw [if_pos rfl]
        have g1 : 2 * κ + 1 ≤ a' i := by
          have : ((2 * κ : ℕ) : ℝ) < a' i := by push_cast at h2δ ⊢; linarith
          exact_mod_cast this
        have g2 : a i + (if i = j then 1 else 0) ≤ κ := by
          rcases hNδ with h | h
          · omega
          · generalize a i + (if i = j then 1 else 0) = N at *
            have : (N : ℝ) < ((κ + 1 : ℕ) : ℝ) := by push_cast at h ⊢; linarith
            exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
        omega
      · rw [if_neg hid]; exact hO i hit hid
    · have hb'p : b' p = e := by rw [hb' p hp, if_neg (not_lt.mpr hpd)]; rfl
      rw [hb'p] at hNδ h2δ
      have g0 : a δ + (if δ = j then 1 else 0) = 0 := by
        rcases hNδ with h | h
        · exact h
        · generalize a δ + (if δ = j then 1 else 0) = N at *
          have : (N : ℝ) < ((1 : ℕ) : ℝ) := by push_cast at h ⊢; linarith
          exact Nat.lt_one_iff.mp (by exact_mod_cast this)
      rcases hpd.eq_or_lt with hpe | hpl
      · refine ⟨κ + 1, 0, rfl, fun i => ?_⟩
        rw [ite_self, Nat.add_zero]
        by_cases hit : i = t
        · subst hit; rw [if_neg hδt.symm, if_pos rfl]; exact hT
        rw [if_neg hit]
        by_cases hid : i = δ
        · subst hid
          rw [if_pos rfl, g0, hpe]
          omega
        · rw [if_neg hid]; exact hO i hit hid
      · refine ⟨κ, 1, rfl, fun i => ?_⟩
        by_cases hit : i = t
        · subst hit; rw [if_neg hδt.symm, if_neg hpt.symm, if_pos rfl]; exact hT
        rw [if_neg hit]
        by_cases hid : i = δ
        · subst hid
          rw [if_pos rfl, if_neg hpl.ne, g0]
          have : (κ : ℝ) ≤ a' i := by linarith
          have : κ ≤ a' i := by exact_mod_cast this
          omega
        · rw [if_neg hid]
          by_cases hip : i = p
          · subst hip
            rw [if_pos rfl]
            have hbp : b i = e := by rw [hb i hp, if_neg (not_le.mpr hpl)]; rfl
            have g2 : a i + (if i = j then 1 else 0) ≤ κ := by
              rcases hN i with h | h
              · omega
              · rw [hbp, hb'p] at h
                generalize a i + (if i = j then 1 else 0) = N at *
                have : (N : ℝ) < ((κ + 1 : ℕ) : ℝ) := by push_cast at h ⊢; linarith
                exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
            omega
          · rw [if_neg hip]; exact hO i hit hid
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hG i
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, s1, s2] at hsum
  omega


end Davidiuk2026Chores

open Finset Davidiuk2026Chores

theorem solution (n mA mB : ℕ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hmono : Monotone r)
    (t : Fin n) (ht : 1 ≤ t.val) (hρ : 1 ≤ r t) (k : ℕ) (hk : k < mB / (t.val + 1))
    (hX : WProper r mA mB t k) (hX' : ¬ WProper r mA mB t (k + 1)) :
    IsEFX (fun _ => 1) r (avec r mA mB t k) (bvec mB t k) := by
  obtain ⟨δ, e, hδ, hke, hb, hb'⟩ := bvec_donor mB t ht k hk
  unfold WProper at hX'
  push Not at hX'
  obtain ⟨p, hp, hv⟩ := hX'
  obtain ⟨κ, hκ1, hκ2⟩ : ∃ κ : ℕ, (κ : ℝ) < r p ∧ r p ≤ κ + 1 := by
    have hc : 0 < ⌈r p⌉₊ := Nat.ceil_pos.mpr (hr p)
    refine ⟨⌈r p⌉₊ - 1, Nat.lt_ceil.mp (by omega), (Nat.le_ceil _).trans ?_⟩
    have : ⌈r p⌉₊ ≤ (⌈r p⌉₊ - 1) + 1 := by omega
    exact_mod_cast this
  have h9 := load_bound n mA (r t) (r p) (bvec mB t k) (bvec mB t (k + 1)) t δ p e κ hδ hp
    (hmono hp.le) hκ1 hb hb' (by rw [bvec_self, bvec_self])
    (fun i hi => by rw [bvec_gt mB t _ i hi, bvec_gt mB t _ i hi]) hv
  refine efx_reduce n mA mB r hr hmono t hρ k hX fun i j hi _ _ => ?_
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have h9j := h9 j
  change _ ≤ (avec r mA mB t k j : ℝ) + _ at h9j
  have hri := hr i
  have hrp := hr p
  have hrt : r i ≤ r t := hmono hi
  have ha : (0 : ℝ) ≤ avec r mA mB t k j := Nat.cast_nonneg _
  have hbi : bvec mB t k i ≤ e + 1 := by
    rcases hi.lt_or_eq with h | h
    · rw [hb i h]; split_ifs <;> omega
    · rw [h, bvec_self]; omega
  have hbp : e ≤ bvec mB t (k + 1) p := by rw [hb' p hp]; omega
  rcases le_or_gt (bvec mB t k i) (bvec mB t k j + 1) with hc | hc
  · have hc' : (bvec mB t k i : ℝ) ≤ bvec mB t k j + 1 := by exact_mod_cast hc
    have := mul_le_mul_of_nonneg_left hc' hri.le
    linarith
  · have hc' : (bvec mB t k j : ℝ) + 2 ≤ bvec mB t k i := by
      have : bvec mB t k j + 2 ≤ bvec mB t k i := hc
      exact_mod_cast this
    rcases le_or_gt i p with hip | hip
    · have hrip : r i ≤ r p := hmono hip
      have h11 : (bvec mB t k i : ℝ) ≤ bvec mB t (k + 1) p + 1 := by
        have : bvec mB t k i ≤ bvec mB t (k + 1) p + 1 := by omega
        exact_mod_cast this
      nlinarith [mul_le_mul_of_nonneg_left h11 (hri.le.trans hrt),
        mul_nonneg (sub_nonneg.mpr hrt) (sub_nonneg.mpr hc')]
    · have h11 : (bvec mB t k i : ℝ) ≤ bvec mB t (k + 1) p := by
        have : bvec mB t k i ≤ bvec mB t (k + 1) p := by
          rcases hi.lt_or_eq with h | h
          · rw [hb i h, hb' p hp]
            by_cases hd : i ≤ δ
            · rw [if_pos hd, if_pos (hip.trans_le hd)]
            · rw [if_neg hd]; omega
          · rw [h, bvec_self]; omega
        exact_mod_cast this
      nlinarith [mul_le_mul_of_nonneg_left h11 (hri.le.trans hrt),
        mul_nonneg (sub_nonneg.mpr hrt) (sub_nonneg.mpr hc')]
