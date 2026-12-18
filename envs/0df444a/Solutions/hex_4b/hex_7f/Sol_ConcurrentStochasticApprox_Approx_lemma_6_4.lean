-- Prove2me | solution 1 for ConcurrentStochasticApprox.Approx.lemma_6_4
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T00:46:26.778085+00:00
-- url     : https://prove2.me/submissions/18c0663f-6d83-437d-a271-09c4cee2ee24

import Mathlib
import Definitions.hex_32.hex_fd.Def_ConcurrentStochasticApprox_Approx_Game
import Definitions.hex_5c.hex_c7.Def_ConcurrentStochasticApprox_Approx_PowerSeries
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Finset
namespace CSA64

variable {k : ℕ}

lemma mat_pow_nonneg {P : Matrix (Fin k) (Fin k) ℝ} (h : ∀ i j, 0 ≤ P i j) (t : ℕ) (i j : Fin k) :
    0 ≤ (P ^ t) i j := by
  induction t generalizing j with
  | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih l) (h l j)

/-- maximum principle -/
lemma max_principle (P : Matrix (Fin k) (Fin k) ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (hs : ∀ i, ∑ j, P i j = 1) (Bd : Fin k → Prop) (w : Fin k → ℝ) (M : ℝ)
    (hb : ∀ s, Bd s → w s ≤ M)
    (hh : ∀ s, ¬ Bd s → w s = ∑ j, P s j * w j)
    (hr : ∀ s, ¬ Bd s → ∃ n b, Bd b ∧ 0 < (P ^ n) s b) : ∀ s, w s ≤ M := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨s1, hs1⟩ := hcon
  obtain ⟨s0, -, hmax⟩ := Finset.exists_max_image Finset.univ w ⟨s1, Finset.mem_univ _⟩
  have hm : M < w s0 := lt_of_lt_of_le hs1 (hmax s1 (Finset.mem_univ _))
  have key : ∀ n s, 0 < (P ^ n) s0 s → w s = w s0 := by
    intro n
    induction n with
    | zero =>
      intro s hs'
      simp [Matrix.one_apply] at hs'
      by_cases h : s0 = s
      · rw [h]
      · simp [h] at hs'
    | succ n ih =>
      intro s hs'
      rw [pow_succ, Matrix.mul_apply] at hs'
      obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, 0 < (P ^ n) s0 j * P j s := by
        by_contra hne
        push_neg at hne
        have := Finset.sum_nonpos (fun j hj => hne j hj)
        linarith
      have hpj : 0 < (P ^ n) s0 j := by
        by_contra h0
        push_neg at h0
        have : (P ^ n) s0 j * P j s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (hP j s)
        linarith
      have hps : 0 < P j s := by
        by_contra h0
        push_neg at h0
        have : (P ^ n) s0 j * P j s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mat_pow_nonneg hP n s0 j) h0
        linarith
      have hwj := ih j hpj
      have hnb : ¬ Bd j := fun hb' => by have := hb j hb'; linarith
      have hharm := hh j hnb
      have hz : ∑ l, P j l * (w s0 - w l) = 0 := by
        have : ∑ l, P j l * (w s0 - w l) = w s0 * ∑ l, P j l - ∑ l, P j l * w l := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [this, hs j, ← hharm, hwj]; ring
      have hnn : ∀ l ∈ Finset.univ, 0 ≤ P j l * (w s0 - w l) :=
        fun l _ => mul_nonneg (hP j l) (by linarith [hmax l (Finset.mem_univ _)])
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz s (Finset.mem_univ _)
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
  have hnb0 : ¬ Bd s0 := fun hb' => by have := hb s0 hb'; linarith
  obtain ⟨n, b, hbb, hpos⟩ := hr s0 hnb0
  have := key n b hpos
  have := hb b hbb
  linarith


lemma id_lemma (i : Fin k) (ρ r A B : Fin k → ℝ) (hρ : ∑ j, ρ j = 1)
    (hr : ∀ j, r j = A j + B j * r i) (hri : r i = ∑ j, ρ j * r j) :
    r i * ∑ j ∈ Finset.univ.erase i, ρ j * (1 - B j) = ∑ j ∈ Finset.univ.erase i, ρ j * A j := by
  have h1 : ∑ j, ρ j * r j = ρ i * r i + ∑ j ∈ Finset.univ.erase i, ρ j * r j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have h2 : ∑ j, ρ j = ρ i + ∑ j ∈ Finset.univ.erase i, ρ j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have h3 : ∑ j ∈ Finset.univ.erase i, ρ j * r j =
      ∑ j ∈ Finset.univ.erase i, ρ j * A j + r i * ∑ j ∈ Finset.univ.erase i, ρ j * B j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hr j]; ring
  have h4 : ∑ j ∈ Finset.univ.erase i, ρ j * (1 - B j) =
      ∑ j ∈ Finset.univ.erase i, ρ j - ∑ j ∈ Finset.univ.erase i, ρ j * B j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h4]
  have : r i = ρ i * r i + (∑ j ∈ Finset.univ.erase i, ρ j * A j +
      r i * ∑ j ∈ Finset.univ.erase i, ρ j * B j) := by
    rw [← h3, ← h1, ← hri]
  have hsum : ∑ j ∈ Finset.univ.erase i, ρ j = 1 - ρ i := by linarith
  rw [hsum]
  nlinarith [this]

lemma row_lemma (P Q : Matrix (Fin k) (Fin k) ℝ) (p q : Fin k → ℝ) (i : Fin k) (lam : ℝ)
    (hlam : 1 ≤ lam)
    (hP0 : ∀ a b, 0 ≤ P a b) (hP1 : ∀ a, ∑ b, P a b = 1)
    (hQ0 : ∀ a b, 0 ≤ Q a b) (hQ1 : ∀ a, ∑ b, Q a b = 1)
    (hrow : ∀ s, s ≠ i → ∀ j, Q s j = P s j)
    (hup : ∀ j, j ≠ i → Q i j ≤ lam * P i j) (hdn : ∀ j, j ≠ i → P i j ≤ lam * Q i j)
    (hp : ∀ s, p s = ∑ j, P s j * p j) (hq : ∀ s, q s = ∑ j, Q s j * q j)
    (hp0 : ∀ s, 0 ≤ p s) (hq0 : ∀ s, 0 ≤ q s)
    (hbd : ∀ a, P a a = 1 → p a = q a)
    (habs : ∀ s, ∃ n a, P a a = 1 ∧ 0 < (P ^ n) s a) :
    (∀ s, q s ≤ lam ^ 2 * p s) ∧ (∀ s, p s ≤ lam ^ 2 * q s) := by
  have hl0 : 0 < lam := by linarith
  have hl2 : 1 ≤ lam ^ 2 := by nlinarith
  -- max principle packaged
  have mp : ∀ (v : Fin k → ℝ) (M : ℝ), (∀ s, (s = i ∨ P s s = 1) → v s ≤ M) →
      (∀ s, s ≠ i → v s = ∑ j, P s j * v j) → ∀ s, v s ≤ M := by
    intro v M hb hh
    refine max_principle P hP0 hP1 (fun s => s = i ∨ P s s = 1) v M hb ?_ ?_
    · intro s hs
      exact hh s (fun h => hs (Or.inl h))
    · intro s _
      obtain ⟨n, a, ha, hpos⟩ := habs s
      exact ⟨n, a, Or.inr ha, hpos⟩
  set w : Fin k → ℝ := fun s => q s - p s with hw
  set d := q i - p i with hd
  have hwh : ∀ s, s ≠ i → w s = ∑ j, P s j * w j := by
    intro s hsi
    have h1 := hq s
    have h2 := hp s
    simp_rw [hrow s hsi] at h1
    have : w s = ∑ j, P s j * q j - ∑ j, P s j * p j := by
      simp only [hw]; linarith
    rw [this, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [hw]; ring
  have hwabs : ∀ a, P a a = 1 → w a = 0 := fun a ha => by simp only [hw]; linarith [hbd a ha]
  by_cases hd0 : d = 0
  · have hwi : w i = 0 := by simp only [hw]; exact hd0
    have h1 : ∀ s, w s ≤ 0 := mp w 0 (fun s hs => by
      rcases hs with h | h
      · rw [h, hwi]
      · rw [hwabs s h]) hwh
    have h2 : ∀ s, -w s ≤ 0 := mp (fun s => -w s) 0 (fun s hs => by
      rcases hs with h | h
      · rw [h, hwi]; simp
      · rw [hwabs s h]; simp) (fun s hs => by
        rw [hwh s hs, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring)
    have heq : ∀ s, q s = p s := fun s => by
      have := h1 s; have := h2 s; simp only [hw] at *; linarith
    constructor
    · intro s; rw [heq s]; nlinarith [hp0 s]
    · intro s; rw [heq s]; nlinarith [hp0 s]
  · have hiabs : ¬ P i i = 1 := fun h => hd0 (by have := hbd i h; simp only [hd]; linarith)
    set B : Fin k → ℝ := fun s => w s / d with hB
    have hBi : B i = 1 := by simp only [hB, hw]; exact div_self hd0
    have hBabs : ∀ a, P a a = 1 → B a = 0 := fun a ha => by simp only [hB]; rw [hwabs a ha]; simp
    have hBh : ∀ s, s ≠ i → B s = ∑ j, P s j * B j := by
      intro s hs
      simp only [hB]
      rw [hwh s hs, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hB1 : ∀ s, B s ≤ 1 := mp B 1 (fun s hs => by
      rcases hs with h | h
      · rw [h, hBi]
      · rw [hBabs s h]; norm_num) hBh
    have hB0 : ∀ s, 0 ≤ B s := fun s => by
      have := mp (fun s => - B s) 0 (fun s hs => by
        rcases hs with h | h
        · rw [h, hBi]; norm_num
        · rw [hBabs s h]; simp) (fun s hs => by
        rw [hBh s hs, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring) s
      linarith
    set A : Fin k → ℝ := fun s => p s - p i * B s with hA
    have hAh : ∀ s, s ≠ i → A s = ∑ j, P s j * A j := by
      intro s hs
      simp only [hA]
      have : ∑ j, P s j * (p j - p i * B j) = ∑ j, P s j * p j - p i * ∑ j, P s j * B j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, ← hp s, ← hBh s hs]
    have hA0 : ∀ s, 0 ≤ A s := fun s => by
      have := mp (fun s => - A s) 0 (fun s hs => by
        rcases hs with h | h
        · rw [h]; simp only [hA, hBi]; norm_num
        · simp only [hA]; rw [hBabs s h]; linarith [hp0 s]) (fun s hs => by
        rw [hAh s hs, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring) s
      linarith
    have hpj : ∀ j, p j = A j + B j * p i := fun j => by simp only [hA]; ring
    have hqj : ∀ j, q j = A j + B j * q i := fun j => by
      have : w j = B j * d := by simp only [hB]; field_simp
      simp only [hw, hd, hA] at this ⊢
      linarith
    set Dn := ∑ j ∈ Finset.univ.erase i, P i j * (1 - B j) with hDn
    set Dn' := ∑ j ∈ Finset.univ.erase i, Q i j * (1 - B j) with hDn'
    set Nm := ∑ j ∈ Finset.univ.erase i, P i j * A j with hNm
    set Nm' := ∑ j ∈ Finset.univ.erase i, Q i j * A j with hNm'
    have eP : p i * Dn = Nm := id_lemma i (P i) p A B (hP1 i) hpj (hp i)
    have eQ : q i * Dn' = Nm' := id_lemma i (Q i) q A B (hQ1 i) hqj (hq i)
    have hDn0 : 0 ≤ Dn := Finset.sum_nonneg fun j _ => mul_nonneg (hP0 i j) (by linarith [hB1 j])
    have hDnpos : 0 < Dn := by
      rcases hDn0.lt_or_eq with h | h
      · exact h
      · exfalso
        have hharm : B i = ∑ j, P i j * B j := by
          have h1 : ∑ j, P i j * B j = P i i * B i + ∑ j ∈ Finset.univ.erase i, P i j * B j :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
          have h2 : ∑ j, P i j = P i i + ∑ j ∈ Finset.univ.erase i, P i j :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
          have h4 : ∑ j ∈ Finset.univ.erase i, P i j * (1 - B j) =
              ∑ j ∈ Finset.univ.erase i, P i j - ∑ j ∈ Finset.univ.erase i, P i j * B j := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          have := hP1 i
          rw [h1, hBi]
          have h5 : Dn = 0 := h.symm
          rw [hDn] at h5
          linarith
        have := max_principle P hP0 hP1 (fun s => P s s = 1) B 0 (fun s hs => by rw [hBabs s hs])
          (fun s hs => by
            by_cases hsi : s = i
            · rw [hsi]; exact hharm
            · exact hBh s hsi)
          (fun s _ => habs s) i
        rw [hBi] at this
        linarith
    have hD1 : Dn ≤ lam * Dn' := by
      rw [hDn', Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have h1b : 0 ≤ 1 - B j := by linarith [hB1 j]
        calc P i j * (1 - B j) ≤ (lam * Q i j) * (1 - B j) := mul_le_mul_of_nonneg_right (hdn j hji) h1b
          _ = lam * (Q i j * (1 - B j)) := by ring
    have hD2 : Dn' ≤ lam * Dn := by
      rw [hDn, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have h1b : 0 ≤ 1 - B j := by linarith [hB1 j]
        calc Q i j * (1 - B j) ≤ (lam * P i j) * (1 - B j) := mul_le_mul_of_nonneg_right (hup j hji) h1b
          _ = lam * (P i j * (1 - B j)) := by ring
    have hN1 : Nm' ≤ lam * Nm := by
      rw [hNm, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        calc Q i j * A j ≤ (lam * P i j) * A j := mul_le_mul_of_nonneg_right (hup j hji) (hA0 j)
          _ = lam * (P i j * A j) := by ring
    have hN2 : Nm ≤ lam * Nm' := by
      rw [hNm', Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        calc P i j * A j ≤ (lam * Q i j) * A j := mul_le_mul_of_nonneg_right (hdn j hji) (hA0 j)
          _ = lam * (Q i j * A j) := by ring
    have hDn'pos : 0 < Dn' := by
      by_contra h
      push_neg at h
      have : lam * Dn' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl0.le h
      linarith
    have hqi : q i ≤ lam ^ 2 * p i := by
      have e1 : q i * Dn' ≤ lam ^ 2 * p i * Dn' := by
        calc q i * Dn' = Nm' := eQ
          _ ≤ lam * Nm := hN1
          _ = lam * (p i * Dn) := by rw [eP]
          _ ≤ lam * (p i * (lam * Dn')) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD1 (hp0 i)) hl0.le
          _ = lam ^ 2 * p i * Dn' := by ring
      exact le_of_mul_le_mul_right e1 hDn'pos
    have hpi : p i ≤ lam ^ 2 * q i := by
      have e1 : p i * Dn ≤ lam ^ 2 * q i * Dn := by
        calc p i * Dn = Nm := eP
          _ ≤ lam * Nm' := hN2
          _ = lam * (q i * Dn') := by rw [eQ]
          _ ≤ lam * (q i * (lam * Dn)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD2 (hq0 i)) hl0.le
          _ = lam ^ 2 * q i * Dn := by ring
      exact le_of_mul_le_mul_right e1 hDnpos
    constructor
    · intro s
      have hBp : B s * p i ≤ p s := by simp only [hA] at hA0; linarith [hA0 s]
      have := hqj s
      have h2 : B s * q i ≤ B s * (lam ^ 2 * p i) := mul_le_mul_of_nonneg_left hqi (hB0 s)
      have h3 : 0 ≤ (lam ^ 2 - 1) * (p s - B s * p i) := mul_nonneg (by linarith) (by linarith)
      simp only [hA] at this
      nlinarith
    · intro s
      have hBq : B s * q i ≤ q s := by
        have := hA0 s
        have h := hqj s
        linarith
      have := hpj s
      have h2 : B s * p i ≤ B s * (lam ^ 2 * q i) := mul_le_mul_of_nonneg_left hpi (hB0 s)
      have h3 : 0 ≤ (lam ^ 2 - 1) * (q s - B s * q i) := mul_nonneg (by linarith) (by linarith)
      have hAs := hA0 s
      have h := hqj s
      nlinarith


section pvsec
variable (H : Matrix (Fin k) (Fin k) ℝ) (top : Fin k)

/-- absorption value as sup of the top column of powers -/
noncomputable def pv (s : Fin k) : ℝ := ⨆ t : ℕ, (H ^ t) s top

variable {H top}

lemma pow_row_sum (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i, ∑ j, H i j = 1) (t : ℕ) (s : Fin k) :
    ∑ j, (H ^ t) s j = 1 := by
  induction t with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    have : ∑ j, (H ^ (t + 1)) s j = ∑ l, (H ^ t) s l * ∑ j, H l j := by
      simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [this]
    simp_rw [hH1, mul_one]
    exact ih

lemma pow_le_one' (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i, ∑ j, H i j = 1) (t : ℕ) (s j : Fin k) :
    (H ^ t) s j ≤ 1 := by
  have := pow_row_sum hH0 hH1 t s
  calc (H ^ t) s j ≤ ∑ l, (H ^ t) s l :=
        Finset.single_le_sum (f := fun l => (H ^ t) s l) (fun l _ => mat_pow_nonneg hH0 t s l)
          (Finset.mem_univ j)
    _ = 1 := this

lemma pow_top_mono (hH0 : ∀ i j, 0 ≤ H i j) (hT : H top top = 1) (t : ℕ) (s : Fin k) :
    (H ^ t) s top ≤ (H ^ (t + 1)) s top := by
  rw [pow_succ, Matrix.mul_apply]
  calc (H ^ t) s top = (H ^ t) s top * H top top := by rw [hT, mul_one]
    _ ≤ ∑ l, (H ^ t) s l * H l top :=
        Finset.single_le_sum (f := fun l => (H ^ t) s l * H l top)
          (fun l _ => mul_nonneg (mat_pow_nonneg hH0 t s l) (hH0 l top)) (Finset.mem_univ top)

lemma pv_tendsto (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i, ∑ j, H i j = 1) (hT : H top top = 1)
    (s : Fin k) :
    Filter.Tendsto (fun t : ℕ => (H ^ t) s top) Filter.atTop (nhds (pv H top s)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun t => pow_top_mono hH0 hT t s)
    ⟨1, by rintro _ ⟨t, rfl⟩; exact pow_le_one' hH0 hH1 t s top⟩

lemma pv_nonneg (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i, ∑ j, H i j = 1) (s : Fin k) :
    0 ≤ pv H top s :=
  le_ciSup_of_le ⟨1, by rintro _ ⟨t, rfl⟩; exact pow_le_one' hH0 hH1 t s top⟩ 0
    (mat_pow_nonneg hH0 0 s top)

lemma pv_le_one (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i, ∑ j, H i j = 1) (s : Fin k) :
    pv H top s ≤ 1 :=
  ciSup_le fun t => pow_le_one' hH0 hH1 t s top

lemma pv_harm (hH0 : ∀ i j, 0 ≤ H i j) (hH1 : ∀ i, ∑ j, H i j = 1) (hT : H top top = 1)
    (s : Fin k) : pv H top s = ∑ j, H s j * pv H top j := by
  have h1 := (pv_tendsto hH0 hH1 hT s).comp (Filter.tendsto_add_atTop_nat 1)
  have h2 : Filter.Tendsto (fun t : ℕ => ∑ j, H s j * (H ^ t) j top) Filter.atTop
      (nhds (∑ j, H s j * pv H top j)) :=
    tendsto_finset_sum _ fun j _ => (pv_tendsto hH0 hH1 hT j).const_mul _
  have h3 : ((fun t : ℕ => (H ^ t) s top) ∘ fun n : ℕ => n + 1) =
      fun t : ℕ => ∑ j, H s j * (H ^ t) j top := by
    funext t; simp only [Function.comp, pow_succ', Matrix.mul_apply]
  rw [h3] at h1
  exact tendsto_nhds_unique h1 h2

end pvsec


lemma row_one_off {H : Matrix (Fin k) (Fin k) ℝ} (hH0 : ∀ i j, 0 ≤ H i j)
    (hH1 : ∀ i, ∑ j, H i j = 1) {a : Fin k} (ha : H a a = 1) (l : Fin k) (hl : l ≠ a) : H a l = 0 := by
  have h1 : ∑ j, H a j = H a a + ∑ j ∈ Finset.univ.erase a, H a j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
  have h2 := hH1 a
  have h3 : ∑ j ∈ Finset.univ.erase a, H a j = 0 := by linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hH0 a j)).1 h3 l
    (Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩)
  exact this

lemma pow_abs {H : Matrix (Fin k) (Fin k) ℝ} (hH0 : ∀ i j, 0 ≤ H i j)
    (hH1 : ∀ i, ∑ j, H i j = 1) {a : Fin k} (ha : H a a = 1) (t : ℕ) (j : Fin k) :
    (H ^ t) a j = (1 : Matrix (Fin k) (Fin k) ℝ) a j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_eq_single a]
    · rw [ha, one_mul, ih]
    · intro l _ hl
      rw [row_one_off hH0 hH1 ha l hl, zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h

lemma pv_abs {H : Matrix (Fin k) (Fin k) ℝ} {top : Fin k} (hH0 : ∀ i j, 0 ≤ H i j)
    (hH1 : ∀ i, ∑ j, H i j = 1) {a : Fin k} (ha : H a a = 1) :
    pv H top a = if a = top then 1 else 0 := by
  unfold pv
  simp_rw [pow_abs hH0 hH1 ha]
  rw [ciSup_const]
  simp [Matrix.one_apply]

lemma supp_pow {P Q : Matrix (Fin k) (Fin k) ℝ} (hP0 : ∀ i j, 0 ≤ P i j) (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hs : ∀ s j, 0 < P s j ↔ 0 < Q s j) (n : ℕ) (s j : Fin k) :
    0 < (P ^ n) s j ↔ 0 < (Q ^ n) s j := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_pos_iff_of_nonneg (fun l _ => mul_nonneg (mat_pow_nonneg hP0 n s l) (hP0 l j)),
      Finset.sum_pos_iff_of_nonneg (fun l _ => mul_nonneg (mat_pow_nonneg hQ0 n s l) (hQ0 l j))]
    constructor
    · rintro ⟨l, hl, hpos⟩
      refine ⟨l, hl, ?_⟩
      have h1 : 0 < (P ^ n) s l := by
        by_contra h0; push_neg at h0
        have := mul_nonpos_of_nonpos_of_nonneg h0 (hP0 l j); linarith
      have h2 : 0 < P l j := by
        by_contra h0; push_neg at h0
        have := mul_nonpos_of_nonneg_of_nonpos (mat_pow_nonneg hP0 n s l) h0; linarith
      exact mul_pos ((ih l).1 h1) ((hs l j).1 h2)
    · rintro ⟨l, hl, hpos⟩
      refine ⟨l, hl, ?_⟩
      have h1 : 0 < (Q ^ n) s l := by
        by_contra h0; push_neg at h0
        have := mul_nonpos_of_nonpos_of_nonneg h0 (hQ0 l j); linarith
      have h2 : 0 < Q l j := by
        by_contra h0; push_neg at h0
        have := mul_nonpos_of_nonneg_of_nonpos (mat_pow_nonneg hQ0 n s l) h0; linarith
      exact mul_pos ((ih l).2 h1) ((hs l j).2 h2)

lemma abs_transfer {P Q : Matrix (Fin k) (Fin k) ℝ} (hP0 : ∀ i j, 0 ≤ P i j)
    (hP1 : ∀ i, ∑ j, P i j = 1) (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hQ1 : ∀ i, ∑ j, Q i j = 1) (hs : ∀ s j, 0 < P s j ↔ 0 < Q s j) {a : Fin k}
    (ha : P a a = 1) : Q a a = 1 := by
  have h1 : ∑ j, Q a j = Q a a + ∑ j ∈ Finset.univ.erase a, Q a j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
  have h3 : ∑ j ∈ Finset.univ.erase a, Q a j = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    have hla : l ≠ a := Finset.ne_of_mem_erase hl
    have h0 : P a l = 0 := row_one_off hP0 hP1 ha l hla
    by_contra hne
    have : 0 < Q a l := lt_of_le_of_ne (hQ0 a l) (Ne.symm hne)
    have := (hs a l).2 this
    linarith
  have := hQ1 a
  linarith

/-- hybrid chain: first `m` rows from `Q`, the rest from `P` -/
def hyb (P Q : Matrix (Fin k) (Fin k) ℝ) (m : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun s j => if s.val < m then Q s j else P s j

lemma hyb_chain (P Q : Matrix (Fin k) (Fin k) ℝ) (top : Fin k) (lam : ℝ) (hlam : 1 ≤ lam)
    (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1)
    (hQ0 : ∀ i j, 0 ≤ Q i j) (hQ1 : ∀ i, ∑ j, Q i j = 1)
    (hPt : P top top = 1) (hQt : Q top top = 1)
    (hs : ∀ s j, 0 < P s j ↔ 0 < Q s j)
    (hrat : ∀ s j, Q s j ≤ lam * P s j ∧ P s j ≤ lam * Q s j)
    (habs : ∀ s, ∃ n a, P a a = 1 ∧ 0 < (P ^ n) s a) :
    ∀ s, pv Q top s ≤ lam ^ (2 * k) * pv P top s ∧ pv P top s ≤ lam ^ (2 * k) * pv Q top s := by
  have H0 : ∀ m i j, 0 ≤ hyb P Q m i j := fun m i j => by
    unfold hyb; simp only [Matrix.of_apply]; split_ifs
    · exact hQ0 i j
    · exact hP0 i j
  have H1 : ∀ m i, ∑ j, hyb P Q m i j = 1 := fun m i => by
    unfold hyb; simp only [Matrix.of_apply]; split_ifs
    · exact hQ1 i
    · exact hP1 i
  have Ht : ∀ m, hyb P Q m top top = 1 := fun m => by
    unfold hyb; simp only [Matrix.of_apply]; split_ifs
    · exact hQt
    · exact hPt
  have Hs : ∀ m s j, 0 < hyb P Q m s j ↔ 0 < P s j := fun m s j => by
    unfold hyb; simp only [Matrix.of_apply]; split_ifs
    · exact (hs s j).symm
    · exact Iff.rfl
  have Hs' : ∀ m m' s j, 0 < hyb P Q m s j ↔ 0 < hyb P Q m' s j :=
    fun m m' s j => (Hs m s j).trans (Hs m' s j).symm
  have Habs : ∀ m s, ∃ n a, hyb P Q m a a = 1 ∧ 0 < (hyb P Q m ^ n) s a := by
    intro m s
    obtain ⟨n, a, ha, hpos⟩ := habs s
    refine ⟨n, a, abs_transfer hP0 hP1 (H0 m) (H1 m) (fun s j => (Hs m s j).symm) ha, ?_⟩
    exact (supp_pow hP0 (H0 m) (fun s j => (Hs m s j).symm) n s a).1 hpos
  have hl0 : 0 < lam := by linarith
  have key : ∀ m, m ≤ k → ∀ s, pv (hyb P Q m) top s ≤ lam ^ (2 * m) * pv P top s ∧
      pv P top s ≤ lam ^ (2 * m) * pv (hyb P Q m) top s := by
    intro m
    induction m with
    | zero =>
      intro _ s
      have : hyb P Q 0 = P := by
        funext s j; simp [hyb]
      rw [this]
      simp
    | succ m ih =>
      intro hm s
      have ih' := ih (by omega)
      let i : Fin k := ⟨m, by omega⟩
      have hrow := row_lemma (hyb P Q m) (hyb P Q (m + 1)) (pv (hyb P Q m) top)
        (pv (hyb P Q (m + 1)) top) i lam hlam (H0 m) (H1 m) (H0 (m + 1)) (H1 (m + 1))
        (by
          intro s' hs' j
          have : ¬ s'.val = m := fun h => hs' (Fin.ext h)
          simp only [hyb, Matrix.of_apply]
          have h2 : (s'.val < m + 1) ↔ (s'.val < m) := by omega
          simp only [h2])
        (by
          intro j _
          simp only [hyb, Matrix.of_apply, i]
          simp
          exact (hrat i j).1)
        (by
          intro j _
          simp only [hyb, Matrix.of_apply, i]
          simp
          exact (hrat i j).2)
        (fun s' => pv_harm (H0 m) (H1 m) (Ht m) s')
        (fun s' => pv_harm (H0 (m + 1)) (H1 (m + 1)) (Ht (m + 1)) s')
        (fun s' => pv_nonneg (H0 m) (H1 m) s')
        (fun s' => pv_nonneg (H0 (m + 1)) (H1 (m + 1)) s')
        (by
          intro a ha
          have ha' : hyb P Q (m + 1) a a = 1 :=
            abs_transfer (H0 m) (H1 m) (H0 (m + 1)) (H1 (m + 1)) (Hs' m (m + 1)) ha
          rw [pv_abs (H0 m) (H1 m) ha, pv_abs (H0 (m + 1)) (H1 (m + 1)) ha'])
        (Habs m)
      obtain ⟨h1, h2⟩ := hrow
      obtain ⟨ih1, ih2⟩ := ih' s
      have hpow : lam ^ (2 * (m + 1)) = lam ^ 2 * lam ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 + 2 * m by ring, pow_add]
      have hp0 := pv_nonneg (top := top) (H0 m) (H1 m) s
      have hl2 : 0 ≤ lam ^ 2 := by positivity
      rw [hpow]
      constructor
      · calc pv (hyb P Q (m + 1)) top s ≤ lam ^ 2 * pv (hyb P Q m) top s := h1 s
          _ ≤ lam ^ 2 * (lam ^ (2 * m) * pv P top s) := mul_le_mul_of_nonneg_left ih1 hl2
          _ = lam ^ 2 * lam ^ (2 * m) * pv P top s := by ring
      · calc pv P top s ≤ lam ^ (2 * m) * pv (hyb P Q m) top s := ih2
          _ ≤ lam ^ (2 * m) * (lam ^ 2 * pv (hyb P Q (m + 1)) top s) :=
              mul_le_mul_of_nonneg_left (h2 s) (by positivity)
          _ = lam ^ 2 * lam ^ (2 * m) * pv (hyb P Q (m + 1)) top s := by ring
  have hk : hyb P Q k = Q := by
    funext s j; simp [hyb, s.isLt]
  have := key k le_rfl
  rw [hk] at this
  exact this

lemma numeric (e : ℝ) (he : 0 ≤ e) (h : 4 * (k : ℝ) * e < 1) :
    (1 + e) ^ (2 * k) - 1 ≤ 4 * k * e := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he4 : e < 1 / 4 := by nlinarith
  set n := 2 * k with hn
  have hnr : (n : ℝ) = 2 * k := by simp [hn]
  have hb : 1 + (n : ℝ) * (-e) ≤ (1 + -e) ^ n := one_add_mul_le_pow (by linarith) n
  have hmul : (1 + e) ^ n * (1 + -e) ^ n ≤ 1 := by
    rw [← mul_pow]
    have : (1 + e) * (1 + -e) ≤ 1 := by nlinarith
    exact pow_le_one₀ (by nlinarith) this
  set X := (1 + e) ^ n with hX
  have hX0 : 0 ≤ X := by positivity
  set x := (n : ℝ) * e with hx
  have hx2 : x < 1 / 2 := by rw [hx, hnr]; nlinarith
  have hxn : 0 ≤ x := by positivity
  have h1 : X * (1 - x) ≤ 1 := by
    calc X * (1 - x) = X * (1 + (n : ℝ) * (-e)) := by rw [hx]; ring
      _ ≤ X * (1 + -e) ^ n := mul_le_mul_of_nonneg_left hb hX0
      _ ≤ 1 := hmul
  have hX2 : X ≤ 2 := by nlinarith
  have : X - 1 ≤ x * X := by nlinarith
  have : x * X ≤ 2 * x := by nlinarith
  rw [hx, hnr] at *
  nlinarith

end CSA64

noncomputable section
namespace ConcurrentStochasticApprox.Approx

/-- transition matrix -/
def mcMat {n : ℕ} (C : CSG n 1 1) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => (C.δ a 0 0).1 b

lemma mcMat_pow_nonneg {n : ℕ} (C : CSG n 1 1) (t : ℕ) (i j : Fin n) : 0 ≤ (mcMat C ^ t) i j := by
  induction t generalizing j with
  | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih k) ((C.δ k 0 0).2.1 j)

lemma toPMF_dirac0 : (Dist.dirac (0 : Fin 1)).toPMF = PMF.pure 0 := by
  ext i
  have : i = 0 := Subsingleton.elim _ _
  subst this
  simp [Dist.toPMF, Dist.dirac]

lemma stepPMF_triv {n : ℕ} (C : CSG n 1 1) (h : List (Stage n 1 1)) (cur : Stage n 1 1) :
    stepPMF C (trivial₁ n 1) (trivial₂ n 1) h cur =
      (C.δ cur.1 cur.2.1 cur.2.2).toPMF.map (fun s' => (s', (0 : Fin 1), (0 : Fin 1))) := by
  simp only [stepPMF, trivial₁, trivial₂, toPMF_dirac0, PMF.pure_bind, PMF.pure_map]
  rw [← PMF.bind_pure_comp]; rfl

lemma step_triv {n : ℕ} (C : CSG n 1 1) (t : ℕ)
    (y : (i : Finset.Iic t) → Stage n 1 1) (s' : Fin n) :
    stepKernel C (trivial₁ n 1) (trivial₂ n 1) t y {z | z.1 = s'} =
      ENNReal.ofReal ((C.δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 0 0).1 s') := by
  have h1 : stepKernel C (trivial₁ n 1) (trivial₂ n 1) t y =
      (stepPMF C (trivial₁ n 1) (trivial₂ n 1) (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure := rfl
  rw [h1, stepPMF_triv]
  have hm : MeasurableSet {z : Stage n 1 1 | z.1 = s'} := by
    exact measurableSet_eq_fun measurable_fst measurable_const
  rw [PMF.toMeasure_map_apply _ _ _ (by fun_prop) hm]
  have : (fun s'' : Fin n => ((s'', (0 : Fin 1), (0 : Fin 1)) : Stage n 1 1)) ⁻¹' {z | z.1 = s'} = {s'} := by
    ext x; simp
  rw [this, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have e1 : (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1 = 0 := Subsingleton.elim _ _
  have e2 : (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2 = 0 := Subsingleton.elim _ _
  simp [Dist.toPMF, e1, e2]

lemma initPMF_triv {n : ℕ} (s : Fin n) :
    initPMF (trivial₁ n 1) (trivial₂ n 1) s = PMF.pure (s, (0 : Fin 1), (0 : Fin 1)) := by
  simp [initPMF, trivial₁, trivial₂, toPMF_dirac0, PMF.pure_map, PMF.pure_bind]

lemma marg_zero {n : ℕ} (C : CSG n 1 1) (s s' : Fin n) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω 0).1 = s'} =
      ENNReal.ofReal ((mcMat C ^ 0) s s') := by
  unfold playMeasure Kernel.trajMeasure
  have hm : MeasurableSet {ω : Play n 1 1 | (ω 0).1 = s'} :=
    measurableSet_eq_fun ((measurable_fst).comp (measurable_pi_apply 0)) measurable_const
  have e : {ω : Play n 1 1 | (ω 0).1 = s'} =
      (Preorder.frestrictLe 0) ⁻¹' {y | (y ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 = s'} := by
    ext ω; simp [Preorder.frestrictLe]
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) 0) := by fun_prop
  have hm2 : MeasurableSet {y : (i : Finset.Iic 0) → Stage n 1 1 | (y ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 = s'} :=
    measurableSet_eq_fun ((measurable_fst).comp (measurable_pi_apply _)) measurable_const
  rw [e, ← Measure.map_apply hf hm2, Measure.map_comp _ _ hf, Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
    Measure.id_comp, Measure.map_apply (by fun_prop) hm2, initPMF_triv, PMF.toMeasure_pure]
  rw [Measure.dirac_apply' _ (hm2.preimage (MeasurableEquiv.measurable _))]
  by_cases h : s = s'
  · subst h; simp [Set.indicator, MeasurableEquiv.piUnique]
  · simp [Set.indicator, MeasurableEquiv.piUnique, h]

lemma joint_succ {n : ℕ} (C : CSG n 1 1) (s s' : Fin n) (t : ℕ) (U : Finset (Fin n)) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω t).1 ∈ U ∧ (ω (t + 1)).1 = s'} =
      ∑ s'' ∈ U, ENNReal.ofReal ((C.δ s'' 0 0).1 s') *
        playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω t).1 = s''} := by
  set T := playMeasure C (trivial₁ n 1) (trivial₂ n 1) s with hT
  have hlem := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ : ℕ => Stage n 1 1)
    (μ₀ := (initPMF (trivial₁ n 1) (trivial₂ n 1) s).toMeasure)
    (κ := stepKernel C (trivial₁ n 1) (trivial₂ n 1)) (a := t)
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) t) := by fun_prop
  have hg : Measurable (fun x : Play n 1 1 => (Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) t x, x (t + 1))) := by fun_prop
  have hA : MeasurableSet {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
      (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'} := by
    have h1 : MeasurableSet {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
        (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U} :=
      (Set.toFinite (U : Set (Fin n))).measurableSet.preimage (by fun_prop)
    have h2 : MeasurableSet {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 | p.2.1 = s'} :=
      measurableSet_eq_fun ((measurable_fst).comp measurable_snd) measurable_const
    exact h1.inter h2
  have e : {ω : Play n 1 1 | (ω t).1 ∈ U ∧ (ω (t + 1)).1 = s'} =
      (fun x : Play n 1 1 => (Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) t x, x (t + 1))) ⁻¹'
        {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
      (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'} := by
    ext ω; simp [Preorder.frestrictLe]
  have hT' : T = Kernel.trajMeasure (initPMF (trivial₁ n 1) (trivial₂ n 1) s).toMeasure
      (stepKernel C (trivial₁ n 1) (trivial₂ n 1)) := rfl
  rw [← hT'] at hlem
  rw [e, ← Measure.map_apply hg hA, ← hlem, Measure.compProd_apply hA]
  have h2 : ∀ y : (i : Finset.Iic t) → Stage n 1 1,
      stepKernel C (trivial₁ n 1) (trivial₂ n 1) t y (Prod.mk y ⁻¹' {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
        (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'}) =
      (fun s'' : Fin n => if s'' ∈ U then ENNReal.ofReal ((C.δ s'' 0 0).1 s') else 0)
        (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 := by
    intro y
    by_cases h : (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U
    · have : Prod.mk y ⁻¹' {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
        (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'} = {z | z.1 = s'} := by
        ext z; simp [h]
      rw [this, step_triv]; simp [h]
    · have : Prod.mk y ⁻¹' {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
        (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'} = ∅ := by
        ext z; simp [h]
      rw [this]; simp [h]
  rw [lintegral_congr h2]
  rw [lintegral_map (by fun_prop) hf]
  have hs : Measurable (fun a : Play n 1 1 => (a t).1) := by fun_prop
  have h4 : ∫⁻ (a : ℕ → Stage n 1 1), (fun s'' : Fin n => if s'' ∈ U then ENNReal.ofReal ((C.δ s'' 0 0).1 s') else 0)
        ((Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) t a ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1) ∂T
      = ∫⁻ (a : ℕ → Stage n 1 1), (fun s'' : Fin n => if s'' ∈ U then ENNReal.ofReal ((C.δ s'' 0 0).1 s') else 0) ((a t).1) ∂T := rfl
  rw [h4, ← lintegral_map (f := fun s'' : Fin n => if s'' ∈ U then ENNReal.ofReal ((C.δ s'' 0 0).1 s') else 0) (by fun_prop) hs,
    lintegral_fintype]
  have h5 : ∀ s'' : Fin n, (Measure.map (fun a : Play n 1 1 => (a t).1) T) {s''} = T {ω | (ω t).1 = s''} :=
    fun s'' => by rw [Measure.map_apply hs (measurableSet_singleton _)]; rfl
  simp_rw [h5, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma marg_succ {n : ℕ} (C : CSG n 1 1) (s s' : Fin n) (t : ℕ) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω (t + 1)).1 = s'} =
      ∑ s'' : Fin n, ENNReal.ofReal ((C.δ s'' 0 0).1 s') *
        playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω t).1 = s''} := by
  rw [← joint_succ C s s' t Finset.univ]
  congr 1; ext ω; simp

end ConcurrentStochasticApprox.Approx

namespace ConcurrentStochasticApprox.Approx
lemma marg {n : ℕ} (C : CSG n 1 1) (s : Fin n) (t : ℕ) (s' : Fin n) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω t).1 = s'} =
      ENNReal.ofReal ((mcMat C ^ t) s s') := by
  induction t generalizing s' with
  | zero => exact marg_zero C s s'
  | succ t ih =>
    rw [marg_succ]
    simp_rw [ih]
    rw [pow_succ, Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg
      (fun k _ => mul_nonneg (mcMat_pow_nonneg C t s k) (show 0 ≤ mcMat C k s' from (C.δ k 0 0).2.1 s'))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_mul (mcMat_pow_nonneg C t s k), mul_comm]
    rfl
end ConcurrentStochasticApprox.Approx

namespace ConcurrentStochasticApprox.Approx

instance dist1_subsingleton : Subsingleton (Dist 1) := by
  refine ⟨fun a b => Subtype.ext (funext fun i => ?_)⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have ha := a.2.2
  have hb := b.2.2
  simp at ha hb
  rw [ha, hb]

lemma value_triv {n : ℕ} (C : CSG n 1 1) (φ : Play n 1 1 → ℝ) (s : Fin n) :
    value C φ s = expect C (trivial₁ n 1) (trivial₂ n 1) s φ := by
  have e : ∀ σ τ, expect C σ τ s φ = expect C (trivial₁ n 1) (trivial₂ n 1) s φ := by
    intro σ τ
    rw [Subsingleton.elim σ (trivial₁ n 1), Subsingleton.elim τ (trivial₂ n 1)]
  haveI : Nonempty (Strategy₁ n 1 1) := ⟨trivial₁ n 1⟩
  haveI : Nonempty (Strategy₂ n 1 1) := ⟨trivial₂ n 1⟩
  simp only [value, e, ciInf_const, ciSup_const]

end ConcurrentStochasticApprox.Approx


namespace ConcurrentStochasticApprox.Approx

lemma mcMat_nonneg {n : ℕ} (C : CSG n 1 1) : ∀ i j, 0 ≤ mcMat C i j := fun i j => (C.δ i 0 0).2.1 j
lemma mcMat_sum {n : ℕ} (C : CSG n 1 1) : ∀ i, ∑ j, mcMat C i j = 1 := fun i => (C.δ i 0 0).2.2

lemma measSet {m : ℕ} (t : ℕ) (U : Set (Fin m)) :
    MeasurableSet {ω : Play m 1 1 | (ω t).1 ∈ U} :=
  (Set.toFinite U).measurableSet.preimage (by fun_prop)

lemma top_absorb_null {n : ℕ} (C : CSG n 1 1) (top : Fin n) (htop : IsAbsorbingState C top)
    (s : Fin n) (t : ℕ) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s
      {ω | (ω t).1 = top ∧ (ω (t + 1)).1 ≠ top} = 0 := by
  have hsub : {ω : Play n 1 1 | (ω t).1 = top ∧ (ω (t + 1)).1 ≠ top} ⊆
      ⋃ s' : {x : Fin n // x ≠ top},
        {ω : Play n 1 1 | (ω t).1 ∈ ({top} : Finset (Fin n)) ∧ (ω (t + 1)).1 = s'.1} := by
    intro ω hω
    exact Set.mem_iUnion.2 ⟨⟨(ω (t + 1)).1, hω.2⟩, ⟨by simpa using hω.1, rfl⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun s' => ?_)
  rw [joint_succ]
  simp only [Finset.sum_singleton]
  have : (C.δ top 0 0).1 s'.1 = 0 :=
    CSA64.row_one_off (mcMat_nonneg C) (mcMat_sum C) (a := top) htop s'.1 s'.2
  rw [this, ENNReal.ofReal_zero, zero_mul]

lemma reach_prob_gen {n : ℕ} (C : CSG n 1 1) (top : Fin n) (htop : IsAbsorbingState C top)
    (s : Fin n) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s
      {ω | ∃ t, (ω t).1 ∈ ({top} : Finset (Fin n))} =
    ⨆ t : ℕ, ENNReal.ofReal ((mcMat C ^ t) s top) := by
  set P := playMeasure C (trivial₁ n 1) (trivial₂ n 1) s with hP
  set A : ℕ → Set (Play n 1 1) := fun t => {ω | (ω t).1 = top} with hA
  set G : Set (Play n 1 1) := {ω | ∀ t, (ω t).1 = top → (ω (t + 1)).1 = top} with hG
  have hGc : P Gᶜ = 0 := by
    have : Gᶜ ⊆ ⋃ t, {ω : Play n 1 1 | (ω t).1 = top ∧ (ω (t + 1)).1 ≠ top} := by
      intro ω hω
      simp only [hG, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
      obtain ⟨t, h1, h2⟩ := hω
      exact Set.mem_iUnion.2 ⟨t, h1, h2⟩
    exact measure_mono_null this (measure_iUnion_null fun t => top_absorb_null C top htop s t)
  have hE : {ω : Play n 1 1 | ∃ t, (ω t).1 ∈ ({top} : Finset (Fin n))} = ⋃ t, A t := by
    ext ω; simp [hA]
  have hmono : Monotone fun t => A t ∩ G := by
    refine monotone_nat_of_le_succ fun t ω hω => ⟨?_, hω.2⟩
    exact hω.2 t hω.1
  have hupper : P (⋃ t, A t) ≤ ⨆ t, P (A t) := by
    calc P (⋃ t, A t) ≤ P ((⋃ t, A t ∩ G) ∪ Gᶜ) := by
          refine measure_mono fun ω hω => ?_
          by_cases h : ω ∈ G
          · left; obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hω
            exact Set.mem_iUnion.2 ⟨t, ht, h⟩
          · right; exact h
      _ ≤ P (⋃ t, A t ∩ G) + P Gᶜ := measure_union_le _ _
      _ = ⨆ t, P (A t ∩ G) := by rw [hGc, add_zero]; exact hmono.measure_iUnion
      _ ≤ ⨆ t, P (A t) := iSup_mono fun t => measure_mono Set.inter_subset_left
  have hlower : ⨆ t, P (A t) ≤ P (⋃ t, A t) := iSup_le fun t => measure_mono (Set.subset_iUnion A t)
  rw [hE, le_antisymm hupper hlower]
  exact iSup_congr fun t => marg C s t top

lemma reach_value_gen {n : ℕ} (C : CSG n 1 1) (top : Fin n) (htop : IsAbsorbingState C top)
    (s : Fin n) : reachValue C {top} s = CSA64.pv (mcMat C) top s := by
  unfold reachValue
  rw [value_triv]
  unfold expect
  set P := playMeasure C (trivial₁ n 1) (trivial₂ n 1) s with hP
  have hEm : MeasurableSet {ω : Play n 1 1 | ∃ t, (ω t).1 ∈ ({top} : Finset (Fin n))} := by
    have : {ω : Play n 1 1 | ∃ t, (ω t).1 ∈ ({top} : Finset (Fin n))} =
        ⋃ t, {ω : Play n 1 1 | (ω t).1 ∈ (({top} : Finset (Fin n)) : Set (Fin n))} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iUnion fun t => measSet t _
  have hf : reachObj ({top} : Finset (Fin n)) =
      Set.indicator {ω : Play n 1 1 | ∃ t, (ω t).1 ∈ ({top} : Finset (Fin n))} 1 := by
    funext ω
    unfold reachObj
    by_cases h : ∃ t, (ω t).1 ∈ ({top} : Finset (Fin n))
    · rw [if_pos h, Set.indicator_of_mem (show ω ∈ {ω : Play n 1 1 | ∃ t, (ω t).1 ∈ ({top} : Finset (Fin n))} from h)]
      rfl
    · rw [if_neg h, Set.indicator_of_notMem (show ω ∉ {ω : Play n 1 1 | ∃ t, (ω t).1 ∈ ({top} : Finset (Fin n))} from h)]
  rw [hf, integral_indicator_one hEm, Measure.real, hP, reach_prob_gen C top htop s]
  have hT : mcMat C top top = 1 := htop
  have h1 : (fun t : ℕ => ENNReal.ofReal ((mcMat C ^ t) s top)) = fun t => ENNReal.ofReal ((mcMat C ^ t) s top) := rfl
  have hmono : Monotone fun t : ℕ => ENNReal.ofReal ((mcMat C ^ t) s top) :=
    monotone_nat_of_le_succ fun t =>
      ENNReal.ofReal_le_ofReal (CSA64.pow_top_mono (mcMat_nonneg C) hT t s)
  have hlim1 := tendsto_atTop_iSup hmono
  have hlim2 := ENNReal.tendsto_ofReal (CSA64.pv_tendsto (mcMat_nonneg C) (mcMat_sum C) hT s)
  have heq : (⨆ t : ℕ, ENNReal.ofReal ((mcMat C ^ t) s top)) = ENNReal.ofReal (CSA64.pv (mcMat C) top s) :=
    tendsto_nhds_unique hlim1 hlim2
  rw [heq, ENNReal.toReal_ofReal (CSA64.pv_nonneg (mcMat_nonneg C) (mcMat_sum C) s)]

lemma absorb_reach {n : ℕ} (C : CSG n 1 1) (hC : IsAbsorbingMC C) (s : Fin n) :
    ∃ m a, mcMat C a a = 1 ∧ 0 < (mcMat C ^ m) s a := by
  by_contra h
  push_neg at h
  have hsub : {ω : Play n 1 1 | ∃ t, IsAbsorbingState C (ω t).1} ⊆
      ⋃ t : ℕ, ⋃ a : {a : Fin n // IsAbsorbingState C a}, {ω : Play n 1 1 | (ω t).1 = a.1} := by
    intro ω ⟨t, ht⟩
    exact Set.mem_iUnion.2 ⟨t, Set.mem_iUnion.2 ⟨⟨_, ht⟩, rfl⟩⟩
  have hnull : playMeasure C (trivial₁ n 1) (trivial₂ n 1) s
      {ω | ∃ t, IsAbsorbingState C (ω t).1} = 0 := by
    refine measure_mono_null hsub (measure_iUnion_null fun t => measure_iUnion_null fun a => ?_)
    rw [marg]
    have h0 : (mcMat C ^ t) s a.1 = 0 := by
      have := h t a.1 a.2
      exact le_antisymm this (CSA64.mat_pow_nonneg (mcMat_nonneg C) t s a.1)
    rw [h0, ENNReal.ofReal_zero]
  have := hC s
  rw [hnull] at this
  exact zero_ne_one this

lemma rel_bound (x x' e : ℝ) (hx : 0 ≤ x) (hx' : 0 ≤ x') (he : 0 ≤ e)
    (h : rel x x' ≤ ENNReal.ofReal e) :
    (0 < x ↔ 0 < x') ∧ x' ≤ (1 + e) * x ∧ x ≤ (1 + e) * x' := by
  unfold rel at h
  by_cases h0 : x = 0 ∧ x' = 0
  · obtain ⟨h1, h2⟩ := h0
    subst h1; subst h2
    simp [he]
  · rw [if_neg h0] at h
    by_cases h1 : x = 0 ∨ x' = 0
    · rw [if_pos h1] at h
      exact absurd h (by simp)
    · rw [if_neg h1] at h
      push_neg at h1
      have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm h1.1)
      have hxp' : 0 < x' := lt_of_le_of_ne hx' (Ne.symm h1.2)
      have h2 := (ENNReal.ofReal_le_ofReal_iff he).1 h
      have h3 : x / x' ≤ 1 + e := by
        have := le_max_left (x / x') (x' / x); linarith
      have h4 : x' / x ≤ 1 + e := by
        have := le_max_right (x / x') (x' / x); linarith
      refine ⟨⟨fun _ => hxp', fun _ => hxp⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hxp] at h4; linarith
      · rw [div_le_iff₀ hxp'] at h3; linarith

end ConcurrentStochasticApprox.Approx

namespace ConcurrentStochasticApprox.Approx

theorem main {k : ℕ} (C C' : CSG k 1 1) (top : Fin k) (hC : IsAbsorbingMC C)
    (hC' : IsAbsorbingMC C') (htop : IsAbsorbingState C top) (htop' : IsAbsorbingState C' top) :
    ∀ s, ENNReal.ofReal |reachValue C {top} s - reachValue C' {top} s| ≤
      4 * (k : ENNReal) * ⨆ s₀ : Fin k, ⨆ s' : Fin k,
        rel ((C.δ s₀ 0 0).1 s') ((C'.δ s₀ 0 0).1 s') := by
  intro s
  set η : ENNReal := ⨆ s₀ : Fin k, ⨆ s' : Fin k, rel ((C.δ s₀ 0 0).1 s') ((C'.δ s₀ 0 0).1 s') with hη
  have hkpos : 0 < k := C.hN
  rw [reach_value_gen C top htop, reach_value_gen C' top htop']
  have hP0 := mcMat_nonneg C
  have hP1 := mcMat_sum C
  have hQ0 := mcMat_nonneg C'
  have hQ1 := mcMat_sum C'
  have hp0 := CSA64.pv_nonneg (top := top) hP0 hP1 s
  have hp1 := CSA64.pv_le_one (top := top) hP0 hP1 s
  have hq0 := CSA64.pv_nonneg (top := top) hQ0 hQ1 s
  have hq1 := CSA64.pv_le_one (top := top) hQ0 hQ1 s
  by_cases hηt : η = ⊤
  · rw [hηt]
    have : (4 : ENNReal) * (k : ENNReal) ≠ 0 := by
      refine mul_ne_zero (by norm_num) ?_
      exact_mod_cast hkpos.ne'
    rw [ENNReal.mul_top this]
    exact le_top
  · set e := η.toReal with he
    have he0 : 0 ≤ e := ENNReal.toReal_nonneg
    have hηe : η = ENNReal.ofReal e := (ENNReal.ofReal_toReal hηt).symm
    have hrhs : 4 * (k : ENNReal) * η = ENNReal.ofReal (4 * k * e) := by
      rw [hηe, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      simp
    rw [hrhs]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases h4 : 1 ≤ 4 * (k : ℝ) * e
    · rw [abs_le]; constructor <;> linarith
    · push_neg at h4
      have hrel : ∀ s₀ s' : Fin k, rel (mcMat C s₀ s') (mcMat C' s₀ s') ≤ ENNReal.ofReal e := by
        intro s₀ s'
        rw [← hηe]
        exact le_iSup_of_le s₀ (le_iSup (fun s' : Fin k => rel ((C.δ s₀ 0 0).1 s') ((C'.δ s₀ 0 0).1 s')) s')
      have hb : ∀ s₀ s', _ := fun s₀ s' =>
        rel_bound _ _ e (hP0 s₀ s') (hQ0 s₀ s') he0 (hrel s₀ s')
      have hch := CSA64.hyb_chain (mcMat C) (mcMat C') top (1 + e) (by linarith) hP0 hP1 hQ0 hQ1
        htop htop'
        (fun s₀ j => (hb s₀ j).1)
        (fun s₀ j => ⟨(hb s₀ j).2.1, (hb s₀ j).2.2⟩)
        (absorb_reach C hC) s
      have hnum := CSA64.numeric (k := k) e he0 h4
      have hX : 1 ≤ (1 + e) ^ (2 * k) := one_le_pow₀ (by linarith)
      obtain ⟨c1, c2⟩ := hch
      rw [abs_le]
      constructor
      · nlinarith
      · nlinarith

end ConcurrentStochasticApprox.Approx

theorem solution {k : ℕ} (C C' : ConcurrentStochasticApprox.Approx.CSG k 1 1) (top : Fin k)
    (hC : ConcurrentStochasticApprox.Approx.IsAbsorbingMC C)
    (hC' : ConcurrentStochasticApprox.Approx.IsAbsorbingMC C')
    (htop : ConcurrentStochasticApprox.Approx.IsAbsorbingState C top)
    (htop' : ConcurrentStochasticApprox.Approx.IsAbsorbingState C' top) :
    ∀ s, ENNReal.ofReal |ConcurrentStochasticApprox.Approx.reachValue C {top} s -
        ConcurrentStochasticApprox.Approx.reachValue C' {top} s| ≤
      4 * (k : ENNReal) * ⨆ s₀ : Fin k, ⨆ s' : Fin k,
        ConcurrentStochasticApprox.Approx.rel ((C.δ s₀ 0 0).1 s') ((C'.δ s₀ 0 0).1 s') :=
  ConcurrentStochasticApprox.Approx.main C C' top hC hC' htop htop'
