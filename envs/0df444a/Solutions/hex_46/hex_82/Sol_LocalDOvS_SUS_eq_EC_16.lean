-- Prove2me | solution 1 for LocalDOvS.SUS.eq_EC_16
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:13:32.033451+00:00
-- url     : https://prove2.me/submissions/cd5fac31-591f-487a-92ed-11f87622dcbb

import Mathlib
import Definitions.hex_8a.hex_c7.Def_LocalDOvS_SUS_sus
import Definitions.hex_31.hex_1b.Def_LocalDOvS_SUS_susState__311ba0
import Definitions.hex_73.hex_6c.Def_LocalDOvS_SUS_histAt
import Definitions.hex_23.hex_7c.Def_LocalDOvS_SUS_GoodEvent
import Definitions.hex_d2.hex_59.Def_LocalDOvS_SUS_DiscConvex

open scoped NNReal
open LocalDOvS.SUS
set_option maxHeartbeats 1000000 in
theorem sus_core (F : ℝ → ℝ) (P : ℝ → Prop) (g : ℕ → ℝ) (x0 s : ℝ) (hgdef : ∀ j : ℕ, g j = x0 + j * s)
    (hs : 0 < s) (M : ℕ) (hM : 3 ≤ M) (ε : ℝ) (hε : 0 < ε)
    (h3 : ∀ a b c, P a → P b → P c → a ≤ b → b ≤ c →
      (c - b) * (F b - F a) ≤ (b - a) * (F c - F b))
    (hg : ∀ j : ℕ, j < M → P (g j))
    (hsp : ∀ i : ℕ, i < M → ∀ j : ℕ, j < M → F (g i) - F (g j) ≤ (M:ℝ) / 20 * ε) :
    ∃ j < (M + 1) / 2, ∀ z, P z → x0 - s ≤ z → z ≤ x0 + M * s →
      F (g (2 * j)) ≤ F z + ε / 2 := by
  set B := (M:ℝ) / 20 * ε with hBdef
  have hM' : (3:ℝ) ≤ M := by exact_mod_cast hM
  have hB : 0 ≤ B := by positivity
  obtain ⟨i, hi, himin⟩ := Finset.exists_min_image (Finset.range M) (fun j => F (g j))
    ⟨0, by simp; omega⟩
  simp only [Finset.mem_range] at hi himin
  have hdiff : ∀ a b : ℕ, a ≤ b → g b - g a = ((b:ℝ) - a) * s := by
    intro a b _; rw [hgdef, hgdef]; ring
  have hmono : ∀ a b : ℕ, a ≤ b → g a ≤ g b := by
    intro a b hab; rw [hgdef, hgdef]
    have : (a:ℝ) ≤ b := by exact_mod_cast hab
    linarith [mul_le_mul_of_nonneg_right this hs.le]
  -- Step A
  have hA : ∃ e < M, Even e ∧ ((M:ℝ) - 1) * (F (g e) - F (g i)) ≤ 2 * B := by
    rcases Nat.even_or_odd i with he | ho
    · exact ⟨i, hi, he, by simp; linarith⟩
    · have hi1 : 1 ≤ i := by obtain ⟨r, rfl⟩ := ho; omega
      by_cases hc : M - 1 ≤ 2 * i
      · refine ⟨i - 1, by omega, ?_, ?_⟩
        · obtain ⟨r, rfl⟩ := ho; exact ⟨r, by omega⟩
        · have key := h3 (g 0) (g (i-1)) (g i) (hg 0 (by omega)) (hg _ (by omega)) (hg i hi)
            (hmono _ _ (by omega)) (hmono _ _ (by omega))
          rw [hdiff (i-1) i (by omega), hdiff 0 (i-1) (by omega)] at key
          push_cast [Nat.cast_sub hi1] at key
          have k2 : F (g (i-1)) - F (g 0) ≤ ((i:ℝ) - 1) * (F (g i) - F (g (i-1))) := by
            refine le_of_mul_le_mul_left ?_ hs
            linarith
          have h0 := hsp 0 (by omega) i hi
          have hmi := himin (i-1) (by omega)
          have hc' : (M:ℝ) - 1 ≤ 2 * i := by
            have : M ≤ 2 * i + 1 := by omega
            have : (M:ℝ) ≤ 2 * i + 1 := by exact_mod_cast this
            linarith
          have hi' : (i:ℝ) * (F (g (i-1)) - F (g i)) ≤ B := by linarith
          linarith [mul_le_mul_of_nonneg_right hc' (sub_nonneg.2 hmi)]
      · refine ⟨i + 1, by omega, ?_, ?_⟩
        · obtain ⟨r, rfl⟩ := ho; exact ⟨r + 1, by omega⟩
        · have key := h3 (g i) (g (i+1)) (g (M-1)) (hg i hi) (hg _ (by omega)) (hg _ (by omega))
            (hmono _ _ (by omega)) (hmono _ _ (by omega))
          rw [hdiff i (i+1) (by omega), hdiff (i+1) (M-1) (by omega)] at key
          push_cast [Nat.cast_sub (by omega : 1 ≤ M)] at key
          have k2 : ((M:ℝ) - 1 - (i + 1)) * (F (g (i+1)) - F (g i)) ≤
              (F (g (M-1)) - F (g (i+1))) := by
            refine le_of_mul_le_mul_left ?_ hs
            linarith
          have h0 := hsp (M-1) (by omega) i hi
          have hmi := himin (i+1) (by omega)
          have hc' : (M:ℝ) - 1 ≤ 2 * ((M:ℝ) - 1 - i) := by
            have : 2 * i + 1 ≤ M := by omega
            have : (2 * i + 1 : ℝ) ≤ M := by exact_mod_cast this
            linarith
          have hi' : ((M:ℝ) - 1 - i) * (F (g (i+1)) - F (g i)) ≤ B := by linarith
          linarith [mul_le_mul_of_nonneg_right hc' (sub_nonneg.2 hmi)]
  -- Step B
  have hBz : ∀ z, P z → x0 - s ≤ z → z ≤ x0 + M * s → ((M:ℝ) - 2) * (F (g i) - F z) ≤ 2 * B := by
    intro z hz hz1 hz2
    have hm1 : -1 ≤ (z - x0) / s := by rw [le_div_iff₀ hs]; linarith
    have ht0 : 0 ≤ (z - x0) / s + 1 := by linarith
    set q := ⌊(z - x0) / s + 1⌋₊ with hqdef
    have hq1 : (q:ℝ) ≤ (z - x0) / s + 1 := Nat.floor_le ht0
    have hq2 : (z - x0) / s + 1 < q + 1 := Nat.lt_floor_add_one _
    have hzq1 : x0 + ((q:ℝ) - 1) * s ≤ z := by
      have : (q:ℝ) - 1 ≤ (z - x0) / s := by linarith
      rw [le_div_iff₀ hs] at this; linarith
    have hzq2 : z < x0 + (q:ℝ) * s := by
      have : (z - x0) / s < q := by linarith
      rw [div_lt_iff₀ hs] at this; linarith
    have hqM : q ≤ M + 1 := by
      have : (z - x0) / s ≤ M := by rw [div_le_iff₀ hs]; linarith
      have : (q:ℝ) ≤ M + 1 := by linarith
      exact_mod_cast this
    by_cases hc : M ≤ 2 * q
    · set k := min (q - 1) (M - 1) with hkdef
      have hk1 : 1 ≤ k := by omega
      have hkM : k < M := by omega
      have h2k : M ≤ 2 * k + 2 := by omega
      have hk : g k ≤ z ∧ z ≤ g k + s := by
        rcases le_total (q-1) (M-1) with h | h
        · have : k = q - 1 := min_eq_left h
          rw [this, hgdef]; push_cast [Nat.cast_sub (by omega : 1 ≤ q)]
          constructor <;> linarith
        · have : k = M - 1 := min_eq_right h
          have hqM' : M ≤ q := by omega
          have hqR : (M:ℝ) ≤ q := by exact_mod_cast hqM'
          rw [this, hgdef]; push_cast [Nat.cast_sub (by omega : 1 ≤ M)]
          constructor <;> linarith [mul_le_mul_of_nonneg_right hqR hs.le]
      have key := h3 (g 0) (g k) z (hg 0 (by omega)) (hg k hkM) hz
        (hmono _ _ (by omega)) hk.1
      rw [hdiff 0 k (by omega)] at key
      push_cast at key
      have h0 := hsp 0 (by omega) k hkM
      have e1 : (z - g k) * (F (g 0) - F (g k)) ≤ (z - g k) * B :=
        mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hk.1)
      have e2 : (z - g k) * B ≤ s * B := mul_le_mul_of_nonneg_right (by linarith) hB
      have kW : (k:ℝ) * (F (g k) - F z) ≤ B := by
        refine le_of_mul_le_mul_left ?_ hs
        have : s * ((k:ℝ) * (F (g k) - F z)) = (z - g k) * (F (g 0) - F (g k)) -
          ((z - g k) * (F (g k) - F (g 0)) + ((k:ℝ) - 0) * s * (F z - F (g k)))
          + 2 * ((z - g k) * (F (g k) - F (g 0))) := by ring
        linarith
      have hmi := himin k hkM
      have h2k' : (M:ℝ) - 2 ≤ 2 * k := by
        have : (M:ℝ) ≤ 2 * k + 2 := by exact_mod_cast h2k
        linarith
      by_cases hv : F (g i) - F z ≤ 0
      · linarith [mul_nonneg (by linarith : (0:ℝ) ≤ (M:ℝ) - 2) (by linarith : (0:ℝ) ≤ -(F (g i) - F z))]
      · push_neg at hv
        have a1 := mul_le_mul_of_nonneg_right h2k' hv.le
        have a2 := mul_le_mul_of_nonneg_left (by linarith : F (g i) - F z ≤ F (g k) - F z)
            (by positivity : (0:ℝ) ≤ 2 * k)
        linarith
    · push_neg at hc
      have hqlt : q < M := by omega
      have hgq : z ≤ g q ∧ g q ≤ z + s := by
        rw [hgdef]; constructor <;> linarith
      have key := h3 z (g q) (g (M-1)) hz (hg q hqlt) (hg _ (by omega)) hgq.1
        (hmono _ _ (by omega))
      rw [hdiff q (M-1) (by omega)] at key
      push_cast [Nat.cast_sub (by omega : 1 ≤ M)] at key
      have h0 := hsp (M-1) (by omega) q hqlt
      have e1 : (g q - z) * (F (g (M-1)) - F (g q)) ≤ (g q - z) * B :=
        mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hgq.1)
      have e2 : (g q - z) * B ≤ s * B := mul_le_mul_of_nonneg_right (by linarith) hB
      have kW : ((M:ℝ) - 1 - q) * (F (g q) - F z) ≤ B := by
        refine le_of_mul_le_mul_left ?_ hs
        have : s * (((M:ℝ) - 1 - q) * (F (g q) - F z)) = ((M:ℝ) - 1 - q) * s * (F (g q) - F z) := by ring
        linarith
      have hmi := himin q hqlt
      have h2k' : (M:ℝ) - 2 ≤ 2 * ((M:ℝ) - 1 - q) := by
        have : (2 * q : ℝ) ≤ M := by exact_mod_cast hc.le
        linarith
      have hpos : (0:ℝ) ≤ (M:ℝ) - 1 - q := by
        have : (q:ℝ) + 1 ≤ M := by exact_mod_cast hqlt
        linarith
      by_cases hv : F (g i) - F z ≤ 0
      · linarith [mul_nonneg (by linarith : (0:ℝ) ≤ (M:ℝ) - 2) (by linarith : (0:ℝ) ≤ -(F (g i) - F z))]
      · push_neg at hv
        have a1 := mul_le_mul_of_nonneg_right h2k' hv.le
        have a2 := mul_le_mul_of_nonneg_left (by linarith : F (g i) - F z ≤ F (g q) - F z)
            (by linarith : (0:ℝ) ≤ 2 * ((M:ℝ) - 1 - q))
        linarith
  obtain ⟨e, heM, ⟨r, hr⟩, hU⟩ := hA
  refine ⟨r, by omega, ?_⟩
  intro z hz hz1 hz2
  have hV := hBz z hz hz1 hz2
  have he : 2 * r = e := by omega
  rw [he]
  have hU' : 20 * (F (g e) - F (g i)) ≤ 3 * ε := by
    by_contra hcon
    push_neg at hcon
    linarith [mul_pos (by linarith : (0:ℝ) < (M:ℝ) - 1) (by linarith : (0:ℝ) < 20 * (F (g e) - F (g i)) - 3 * ε),
      mul_nonneg (by linarith : (0:ℝ) ≤ (M:ℝ) - 3) hε.le]
  have hV' : 10 * (F (g i) - F z) ≤ 3 * ε := by
    by_contra hcon
    push_neg at hcon
    linarith [mul_pos (by linarith : (0:ℝ) < (M:ℝ) - 2) (by linarith : (0:ℝ) < 10 * (F (g i) - F z) - 3 * ε),
      mul_nonneg (by linarith : (0:ℝ) ≤ (M:ℝ) - 3) hε.le]
  linarith

set_option maxHeartbeats 1000000 in
theorem sus_disc_three (N : ℕ) (f : ℕ → ℝ) (hf : DiscConvex N f) :
    ∀ a p q : ℕ, 1 ≤ a → a + p + q ≤ N →
      (q:ℝ) * (f (a + p) - f a) ≤ (p:ℝ) * (f (a + p + q) - f (a + p)) := by
  have dmono : ∀ k x : ℕ, 1 ≤ x → x + k + 1 ≤ N →
      f (x + 1) - f x ≤ f (x + k + 1) - f (x + k) := by
    intro k
    induction k with
    | zero => intro x _ _; simp
    | succ k ih =>
      intro x hx hxk
      have h1 := ih x hx (by omega)
      have h2 := hf (x + k + 1) (by omega) (by omega)
      have e : x + k + 1 - 1 = x + k := by omega
      rw [e] at h2
      have e2 : x + (k + 1) + 1 = x + k + 1 + 1 := by ring
      have e3 : x + (k + 1) = x + k + 1 := by ring
      rw [e2, e3]
      linarith
  have sumUp : ∀ p a : ℕ, 1 ≤ a → a + p + 1 ≤ N →
      f (a + p + 1) - f a ≤ ((p:ℝ) + 1) * (f (a + p + 1) - f (a + p)) := by
    intro p
    induction p with
    | zero => intro a _ _; simp
    | succ p ih =>
      intro a ha hap
      have h1 := ih a ha (by omega)
      have h2 := dmono 1 (a + p) (by omega) (by omega)
      have e2 : a + (p + 1) + 1 = a + p + 1 + 1 := by ring
      have e3 : a + (p + 1) = a + p + 1 := by ring
      rw [e2, e3]
      push_cast
      have e4 : a + p + 1 + 1 = a + p + 1 + 1 := rfl
      nlinarith
  have sumDown : ∀ q b : ℕ, 1 ≤ b → b + q ≤ N →
      (q:ℝ) * (f (b + 1) - f b) ≤ f (b + q) - f b := by
    intro q
    induction q with
    | zero => intro b _ _; simp
    | succ q ih =>
      intro b hb hbq
      have h1 := ih b hb (by omega)
      have h2 := dmono q b hb (by omega)
      have e3 : b + (q + 1) = b + q + 1 := by ring
      rw [e3]
      push_cast
      nlinarith
  intro a p q ha hN
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have h1 := sumUp p' a ha (by omega)
  have h2 := sumDown q (a + p' + 1) (by omega) (by omega)
  have h3 := dmono 1 (a + p') (by omega) (by omega)
  have e1 : a + (p' + 1) = a + p' + 1 := by ring
  rw [e1]
  push_cast
  have hq' : (0:ℝ) ≤ q := by positivity
  have hp' : (0:ℝ) ≤ p' := by positivity
  have e5 : a + p' + 1 + 1 = a + p' + 1 + 1 := rfl
  nlinarith [mul_le_mul_of_nonneg_left h1 hq', mul_le_mul_of_nonneg_left h3 hq',
    mul_le_mul_of_nonneg_left h3 hp', mul_le_mul_of_nonneg_left h2 hp', mul_nonneg hq' hp']

set_option maxHeartbeats 1000000 in
theorem sus_case_II (N : ℕ) (f : ℕ → ℝ) (hf : DiscConvex N f) (ε : ℝ) (hε : 0 < ε)
    (x₀ s M xL xU : ℕ) (hM : 3 ≤ M) (hs : 1 ≤ s)
    (hS : ∀ j < M, x₀ + j * s ∈ Finset.Icc 1 N)
    (hL : (x₀ : ℤ) - s ≤ xL) (hL' : xL ≤ x₀)
    (hU : x₀ + (M - 1) * s ≤ xU) (hU' : xU ≤ x₀ + (M - 1) * s + s)
    (hLU : 1 ≤ xL ∧ xU ≤ N)
    (hmin : ∃ z ∈ Finset.Icc xL xU, ∀ y ∈ Finset.Icc 1 N, f z ≤ f y)
    (hspread : ∀ i < M, ∀ j < M, f (x₀ + i * s) - f (x₀ + j * s) ≤ (M : ℝ) / 20 * ε) :
    ∃ j < (M + 1) / 2, ∀ y ∈ Finset.Icc 1 N, f (x₀ + j * (2 * s)) ≤ f y + ε / 2 := by
  have three := sus_disc_three N f hf
  set F : ℝ → ℝ := fun r => f ⌊r⌋₊ with hFdef
  have hF : ∀ n : ℕ, F n = f n := by intro n; simp [hFdef]
  set P : ℝ → Prop := fun r => ∃ n : ℕ, (n:ℝ) = r ∧ 1 ≤ n ∧ n ≤ N with hPdef
  have h3 : ∀ a b c, P a → P b → P c → a ≤ b → b ≤ c →
      (c - b) * (F b - F a) ≤ (b - a) * (F c - F b) := by
    rintro a b c ⟨n1, rfl, h11, h12⟩ ⟨n2, rfl, h21, h22⟩ ⟨n3, rfl, h31, h32⟩ hab hbc
    have hab' : n1 ≤ n2 := by exact_mod_cast hab
    have hbc' : n2 ≤ n3 := by exact_mod_cast hbc
    rw [hF, hF, hF]
    obtain ⟨p, rfl⟩ : ∃ p, n2 = n1 + p := ⟨n2 - n1, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q, n3 = n1 + p + q := ⟨n3 - (n1 + p), by omega⟩
    have := three n1 p q h11 (by omega)
    push_cast
    convert this using 2 <;> ring
  set g : ℕ → ℝ := fun j => ((x₀ + j * s : ℕ) : ℝ) with hgd
  have hgdef : ∀ j : ℕ, g j = (x₀:ℝ) + j * (s:ℝ) := by intro j; simp [hgd]
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  obtain ⟨j, hj, hjz⟩ := sus_core F P g x₀ s hgdef hsR M hM ε hε h3
    (by intro j hj; have := hS j hj; simp only [Finset.mem_Icc] at this
        exact ⟨_, rfl, this.1, this.2⟩)
    (by intro i hi j hj; simp only [hgd, hF]; exact hspread i hi j hj)
  refine ⟨j, hj, ?_⟩
  obtain ⟨z, hz, hzmin⟩ := hmin
  simp only [Finset.mem_Icc] at hz
  intro y hy
  have := hjz z ⟨z, rfl, by omega, by omega⟩
    (by have : ((x₀:ℤ) - s : ℤ) ≤ z := by omega
        exact_mod_cast this)
    (by have : xU ≤ x₀ + M * s := by
          have : (M - 1) * s + s = M * s := by
            rcases M with _ | M
            · omega
            · simp [Nat.succ_mul]
          omega
        have : z ≤ x₀ + M * s := by omega
        exact_mod_cast this)
  simp only [hgd, hF] at this
  have e : x₀ + 2 * j * s = x₀ + j * (2 * s) := by ring
  rw [e] at this
  linarith [hzmin y hy]

def susInv (st : SUSState) : Prop :=
  ((st.x0 : ℤ) - st.s ≤ st.xL ∧ (st.xL : ℤ) ≤ st.x0) ∧
    ((st.x0 : ℤ) + ((st.M : ℤ) - 1) * st.s ≤ st.xU ∧
      (st.xU : ℤ) ≤ st.x0 + ((st.M : ℤ) - 1) * st.s + st.s)

set_option maxHeartbeats 1000000 in
theorem susInv_typeI (st : SUSState) (hinv : susInv st) (j l : ℕ) (hj : j < st.M)
    (hl : l < st.M) (hjl : j ≠ l) : susInv (typeIUpdate st j l) := by
  unfold typeIUpdate
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hinv
  split_ifs with h
  · refine ⟨⟨h1, h2⟩, ?_, ?_⟩ <;> simp only <;> push_cast <;> nlinarith
  · have hlj : l < j := by omega
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only
    · push_cast; nlinarith
    · push_cast; nlinarith
    · push_cast [Nat.cast_sub (by omega : l + 1 ≤ st.M)]; nlinarith
    · push_cast [Nat.cast_sub (by omega : l + 1 ≤ st.M)]
      have : ((st.M:ℤ) - 1) * st.s + st.s = st.M * st.s := by ring
      nlinarith

set_option maxHeartbeats 1000000 in
theorem susInv_typeII (st : SUSState) (hinv : susInv st) (hM : 1 ≤ st.M) :
    susInv (typeIIUpdate st) := by
  unfold typeIIUpdate
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hinv
  have hs0 : (0:ℤ) ≤ st.s := by positivity
  have hq1 : 2 * ((st.M + 1) / 2) ≤ st.M + 1 := Nat.mul_div_le _ _
  have hq2 : st.M ≤ 2 * ((st.M + 1) / 2) := by omega
  have hq1' : (2:ℤ) * (((st.M + 1) / 2 : ℕ) : ℤ) ≤ st.M + 1 := by exact_mod_cast hq1
  have hq2' : (st.M : ℤ) ≤ 2 * (((st.M + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hq2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only <;> push_cast
  · nlinarith
  · exact h2
  · nlinarith [mul_le_mul_of_nonneg_right hq1' hs0]
  · nlinarith [mul_le_mul_of_nonneg_right hq2' hs0]

theorem susInv_look (N : ℕ) (σ : ℝ≥0) (ε δ : ℝ)
    (pick : SUSState → (ℕ → ℕ → ℝ) → ℕ × ℕ) (D : ℕ → ℕ → ℝ) (st : SUSState)
    (hinv : susInv st) (hM : 3 ≤ st.M) : susInv (lookStep N σ ε δ pick D st) := by
  unfold lookStep
  dsimp only
  split_ifs with hI hv
  · obtain ⟨h1, h2, h3, _⟩ := hv
    refine susInv_typeI _ ?_ _ _ h1 h2 h3
    exact hinv
  · have hc := Classical.choose_spec hI
    obtain ⟨h1, h2, h3, _⟩ := hc
    refine susInv_typeI _ ?_ _ _ h1 h2 h3
    exact hinv
  · exact susInv_typeII _ hinv (by simp only; omega)


theorem sus_disc3 (N : ℕ) (f : ℕ → ℝ) (hf : DiscConvex N f) (a b c : ℕ) (ha : 1 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ N) :
    ((c:ℝ) - b) * (f b - f a) ≤ ((b:ℝ) - a) * (f c - f b) := by
  obtain ⟨p, rfl⟩ : ∃ p, b = a + p := ⟨b - a, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, c = a + p + q := ⟨c - (a + p), by omega⟩
  have := sus_disc_three N f hf a p q ha (by omega)
  push_cast
  convert this using 2 <;> ring

theorem sus_prefix (A : SeqAlg) (ω : ℕ × ℕ → ℝ) : ∀ t x j,
    j < (ptVals (histAt A ω t) x).length → (ptVals (histAt A ω t) x).getD j 0 = ω (x, j) := by
  intro t
  induction t with
  | zero => intro x j hj; simp [histAt, ptVals] at hj
  | succ t ih =>
    intro x j hj
    simp only [histAt] at hj ⊢
    split at hj
    · rename_i y hy
      by_cases hxy : y = x
      · subst hxy
        have e : ptVals (histAt A ω t ++ [(y, ω (y, (ptVals (histAt A ω t) y).length))]) y =
            ptVals (histAt A ω t) y ++ [ω (y, (ptVals (histAt A ω t) y).length)] := by
          simp [ptVals, List.filter_append]
        rw [e] at hj ⊢
        simp only [List.length_append, List.length_singleton] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
        · rw [List.getD_append _ _ _ _ h]; exact ih y j h
        · subst h
          rw [List.getD_append_right _ _ _ _ le_rfl]; simp
      · have e : ptVals (histAt A ω t ++ [(y, ω (y, (ptVals (histAt A ω t) y).length))]) x =
            ptVals (histAt A ω t) x := by
          simp [ptVals, List.filter_append, hxy]
        rw [e] at hj ⊢
        exact ih x j hj
    · exact ih x j hj

theorem sus_hwLook (N : ℕ) (σ : ℝ≥0) (hσ : 0 < σ) (ε δ : ℝ) (hε : 0 < ε) (hL : 0 < Real.log (2 / alphaSUS N δ))
    (m : ℕ) (hm : 1 ≤ m) :
    1 ≤ nLook N σ ε δ m ∧ halfWidth σ (alphaSUS N δ) (nLook N σ ε δ m) ≤ m * ε / 80 := by
  have hσR : (0:ℝ) < (σ:ℝ) := by exact_mod_cast hσ
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  set L := Real.log (2 / alphaSUS N δ)
  have hX : 0 < 12800 * (σ:ℝ) ^ 2 * L / ((m:ℝ) ^ 2 * ε ^ 2) := by positivity
  have hn1 : 1 ≤ nLook N σ ε δ m := by
    unfold nLook; exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 hX))
  refine ⟨hn1, ?_⟩
  have hnge : 12800 * (σ:ℝ) ^ 2 * L / ((m:ℝ) ^ 2 * ε ^ 2) ≤ nLook N σ ε δ m := Nat.le_ceil _
  have hnR : (0:ℝ) < nLook N σ ε δ m := by exact_mod_cast hn1
  unfold halfWidth
  rw [show (m:ℝ) * ε / 80 = Real.sqrt ((m * ε / 80) ^ 2) by
    rw [Real.sqrt_sq]; positivity]
  apply Real.sqrt_le_sqrt
  rw [div_le_iff₀ (by positivity)] at hnge
  rw [div_mul_eq_mul_div, div_le_iff₀ hnR]
  nlinarith

theorem sus_hwFin (N : ℕ) (σ : ℝ≥0) (ε δ : ℝ) (hε : 0 < ε) (hL : 0 < Real.log (2 / alphaSUS N δ))
    (n : ℕ) (hn : nFin N σ ε δ ≤ n) :
    halfWidth σ (alphaSUS N δ) n < ε / 4 := by
  set L := Real.log (2 / alphaSUS N δ)
  have hlt : 32 * (σ:ℝ) ^ 2 * L / ε ^ 2 < nFin N σ ε δ := by
    unfold nFin; push_cast; exact Nat.lt_floor_add_one _
  have hnR' : (nFin N σ ε δ : ℝ) ≤ n := by exact_mod_cast hn
  have hσ0 : (0:ℝ) ≤ (σ:ℝ) ^ 2 := by positivity
  have h0 : (0:ℝ) ≤ 32 * (σ:ℝ) ^ 2 * L / ε ^ 2 := by positivity
  have hnR : (0:ℝ) < n := by linarith
  unfold halfWidth
  rw [Real.sqrt_lt' (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hlt
  rw [div_mul_eq_mul_div, div_lt_iff₀ hnR]
  nlinarith

def CoreInv (N : ℕ) (ε : ℝ) (f : ℕ → ℝ) (fuel : ℕ) (st : SUSState) : Prop :=
  susInv st ∧ 1 ≤ st.xL ∧ st.xU ≤ N ∧
    (∃ z ∈ Finset.Icc st.xL st.xU, ∀ y ∈ Finset.Icc 1 N, f z ≤ f y) ∧
    (∃ x ∈ actSet st, ∀ y ∈ Finset.Icc 1 N, f x ≤ f y + ε / 2) ∧
    1 ≤ st.s ∧ 1 ≤ st.M ∧ st.M ≤ fuel + 2

theorem sus_grid_mem (N : ℕ) (ε : ℝ) (f : ℕ → ℝ) (fuel : ℕ) (st : SUSState)
    (hI : CoreInv N ε f fuel st) : ∀ j < st.M, st.x0 + j * st.s ∈ Finset.Icc 1 N := by
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, hL1, hUN, -, -, hs, hM1, -⟩ := hI
  intro j hj
  have hjR : (j:ℤ) ≤ (st.M:ℤ) - 1 := by omega
  have hs0 : (0:ℤ) ≤ st.s := by positivity
  have : (st.x0:ℤ) + j * st.s ≤ st.xU := by nlinarith [mul_le_mul_of_nonneg_right hjR hs0]
  have h5 : ((st.x0 + j * st.s : ℕ) : ℤ) ≤ st.xU := by push_cast; exact this
  have h6 : st.x0 + j * st.s ≤ st.xU := by exact_mod_cast h5
  have h7 : st.xL ≤ st.x0 := by exact_mod_cast h2
  simp only [Finset.mem_Icc]; constructor <;> omega

theorem sus_mem_act (st : SUSState) (x : ℕ) (hx : x ∈ actSet st) : ∃ k < st.M, x = st.x0 + k * st.s := by
  simp only [actSet, Finset.mem_image, Finset.mem_range] at hx
  obtain ⟨k, hk, rfl⟩ := hx; exact ⟨k, hk, rfl⟩

set_option maxHeartbeats 2000000 in
theorem sus_typeI_core (N : ℕ) (ε : ℝ) (f : ℕ → ℝ) (hf : DiscConvex N f) (fuel : ℕ) (st : SUSState)
    (hI : CoreInv N ε f (fuel + 1) st) (j l : ℕ) (hj : j < st.M) (hl : l < st.M) (hjl : j ≠ l)
    (hfl : f (st.x0 + j * st.s) ≤ f (st.x0 + l * st.s)) :
    CoreInv N ε f fuel (typeIUpdate st j l) := by
  have hgm := sus_grid_mem N ε f _ st hI
  have hinv' := susInv_typeI st hI.1 j l hj hl hjl
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, hL1, hUN, ⟨z, hz, hzmin⟩, ⟨w, hw, hwopt⟩, hs, hM1, hMf⟩ := hI
  simp only [Finset.mem_Icc] at hz
  have hxLx0 : st.xL ≤ st.x0 := by exact_mod_cast h2
  have hgj := hgm j hj
  have hgl := hgm l hl
  simp only [Finset.mem_Icc] at hgj hgl
  obtain ⟨k, hk, rfl⟩ := sus_mem_act st w hw
  have hgk := hgm k hk
  simp only [Finset.mem_Icc] at hgk
  have hxU : st.x0 + (st.M - 1) * st.s ≤ st.xU := by
    have : ((st.x0 + (st.M - 1) * st.s : ℕ) : ℤ) ≤ st.xU := by
      push_cast [Nat.cast_sub hM1]; exact h3
    exact_mod_cast this
  have hmono : ∀ a b : ℕ, a ≤ b → st.x0 + a * st.s ≤ st.x0 + b * st.s := by
    intro a b hab; have := Nat.mul_le_mul_right st.s hab; omega
  have hsmono : ∀ a b : ℕ, a < b → st.x0 + a * st.s < st.x0 + b * st.s := by
    intro a b hab; have := Nat.mul_lt_mul_of_pos_right hab (by omega : 0 < st.s); omega
  have hMs : ∀ a < st.M, st.x0 + a * st.s ≤ st.xU := by
    intro a ha; have := hmono a (st.M - 1) (by omega); omega
  -- three point helper: f b ≥ f a-ish
  have d3 := sus_disc3 N f hf
  unfold typeIUpdate
  split_ifs with hlt
  · refine ⟨(by have h := hinv'; unfold typeIUpdate at h; rw [if_pos hlt] at h; exact h),
      hL1, ?_, ?_, ?_, hs, by simp only; omega, by simp only; omega⟩
    · simp only; omega
    · -- minimizer
      simp only
      by_cases hzl : z ≤ st.x0 + l * st.s
      · exact ⟨z, by simp only [Finset.mem_Icc]; omega, hzmin⟩
      · push_neg at hzl
        refine ⟨st.x0 + l * st.s, by simp only [Finset.mem_Icc]; omega, ?_⟩
        intro y hy
        have hlz : f (st.x0 + l * st.s) ≤ f z := by
          have hjl' := hsmono j l hlt
          have key := d3 (st.x0 + j * st.s) (st.x0 + l * st.s) z hgj.1 hjl'.le hzl.le (by omega)
          by_contra hc; push_neg at hc
          have hz1 : (0:ℝ) < (z:ℝ) - (st.x0 + l * st.s : ℕ) := by
            have : ((st.x0 + l * st.s : ℕ) : ℝ) < z := by exact_mod_cast hzl
            linarith
          have hz2 : (0:ℝ) < ((st.x0 + l * st.s : ℕ) : ℝ) - (st.x0 + j * st.s : ℕ) := by
            have : ((st.x0 + j * st.s : ℕ) : ℝ) < (st.x0 + l * st.s : ℕ) := by exact_mod_cast hjl'
            linarith
          have e1 : 0 ≤ ((z:ℝ) - (st.x0 + l * st.s : ℕ)) * (f (st.x0 + l * st.s) - f (st.x0 + j * st.s)) :=
            mul_nonneg hz1.le (by linarith)
          have e2 : ((st.x0 + l * st.s : ℕ) - (st.x0 + j * st.s : ℕ) : ℝ) * (f z - f (st.x0 + l * st.s)) < 0 :=
            mul_neg_of_pos_of_neg hz2 (by linarith)
          linarith
        linarith [hzmin y hy]
    · by_cases hkl : k < l
      · exact ⟨st.x0 + k * st.s, by simp only [actSet, Finset.mem_image, Finset.mem_range]; exact ⟨k, hkl, rfl⟩, hwopt⟩
      · push_neg at hkl
        refine ⟨st.x0 + j * st.s, by simp only [actSet, Finset.mem_image, Finset.mem_range]; exact ⟨j, hlt, rfl⟩, ?_⟩
        intro y hy
        have hlk : f (st.x0 + l * st.s) ≤ f (st.x0 + k * st.s) := by
          rcases eq_or_lt_of_le hkl with h | h
          · rw [h]
          have hjl' := hsmono j l hlt
          have hlk' := hsmono l k h
          have key := d3 (st.x0 + j * st.s) (st.x0 + l * st.s) (st.x0 + k * st.s) hgj.1 hjl'.le hlk'.le hgk.2
          by_contra hc; push_neg at hc
          have hz1 : (0:ℝ) < ((st.x0 + k * st.s : ℕ):ℝ) - (st.x0 + l * st.s : ℕ) := by
            have : ((st.x0 + l * st.s : ℕ) : ℝ) < (st.x0 + k * st.s : ℕ) := by exact_mod_cast hlk'
            linarith
          have hz2 : (0:ℝ) < ((st.x0 + l * st.s : ℕ) : ℝ) - (st.x0 + j * st.s : ℕ) := by
            have : ((st.x0 + j * st.s : ℕ) : ℝ) < (st.x0 + l * st.s : ℕ) := by exact_mod_cast hjl'
            linarith
          have e1 := mul_nonneg hz1.le (by linarith : (0:ℝ) ≤ f (st.x0 + l * st.s) - f (st.x0 + j * st.s))
          have e2 := mul_neg_of_pos_of_neg hz2 (by linarith : f (st.x0 + k * st.s) - f (st.x0 + l * st.s) < 0)
          linarith
        linarith [hwopt y hy]
  · have hlj : l < j := by omega
    refine ⟨(by have h := hinv'; unfold typeIUpdate at h; rw [if_neg hlt] at h; exact h),
      ?_, hUN, ?_, ?_, hs, by simp only; omega, by simp only; omega⟩
    · simp only; omega
    · simp only
      by_cases hzl : st.x0 + l * st.s ≤ z
      · exact ⟨z, by simp only [Finset.mem_Icc]; omega, hzmin⟩
      · push_neg at hzl
        refine ⟨st.x0 + l * st.s, by simp only [Finset.mem_Icc]; constructor <;> [omega; exact hMs l hl], ?_⟩
        intro y hy
        have hlz : f (st.x0 + l * st.s) ≤ f z := by
          have hjl' := hsmono l j hlj
          have key := d3 z (st.x0 + l * st.s) (st.x0 + j * st.s) (by omega) hzl.le hjl'.le hgj.2
          by_contra hc; push_neg at hc
          have hz1 : (0:ℝ) < ((st.x0 + l * st.s : ℕ):ℝ) - z := by
            have : (z:ℝ) < ((st.x0 + l * st.s : ℕ) : ℝ) := by exact_mod_cast hzl
            linarith
          have hz2 : (0:ℝ) < ((st.x0 + j * st.s : ℕ) : ℝ) - (st.x0 + l * st.s : ℕ) := by
            have : ((st.x0 + l * st.s : ℕ) : ℝ) < (st.x0 + j * st.s : ℕ) := by exact_mod_cast hjl'
            linarith
          have e1 := mul_pos hz2 (by linarith : (0:ℝ) < f (st.x0 + l * st.s) - f z)
          have e2 := mul_nonpos_of_nonneg_of_nonpos hz1.le (by linarith : f (st.x0 + j * st.s) - f (st.x0 + l * st.s) ≤ 0)
          linarith
        linarith [hzmin y hy]
    · have hmemj : ∃ a < st.M - (l + 1), st.x0 + (l + 1) * st.s + a * st.s = st.x0 + j * st.s := by
        refine ⟨j - (l + 1), by omega, ?_⟩
        have : (j - (l + 1)) * st.s + (l + 1) * st.s = j * st.s := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      by_cases hkl : l < k
      · refine ⟨st.x0 + k * st.s, ?_, hwopt⟩
        simp only [actSet, Finset.mem_image, Finset.mem_range]
        refine ⟨k - (l + 1), by omega, ?_⟩
        have : (k - (l + 1)) * st.s + (l + 1) * st.s = k * st.s := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      · push_neg at hkl
        refine ⟨st.x0 + j * st.s, by simp only [actSet, Finset.mem_image, Finset.mem_range]; exact hmemj, ?_⟩
        intro y hy
        have hlk : f (st.x0 + l * st.s) ≤ f (st.x0 + k * st.s) := by
          rcases eq_or_lt_of_le hkl with h | h
          · rw [h]
          have hjl' := hsmono l j hlj
          have hlk' := hsmono k l h
          have key := d3 (st.x0 + k * st.s) (st.x0 + l * st.s) (st.x0 + j * st.s) hgk.1 hlk'.le hjl'.le hgj.2
          by_contra hc; push_neg at hc
          have hz1 : (0:ℝ) < ((st.x0 + l * st.s : ℕ):ℝ) - (st.x0 + k * st.s : ℕ) := by
            have : ((st.x0 + k * st.s : ℕ) : ℝ) < (st.x0 + l * st.s : ℕ) := by exact_mod_cast hlk'
            linarith
          have hz2 : (0:ℝ) < ((st.x0 + j * st.s : ℕ) : ℝ) - (st.x0 + l * st.s : ℕ) := by
            have : ((st.x0 + l * st.s : ℕ) : ℝ) < (st.x0 + j * st.s : ℕ) := by exact_mod_cast hjl'
            linarith
          have e1 := mul_pos hz2 (by linarith : (0:ℝ) < f (st.x0 + l * st.s) - f (st.x0 + k * st.s))
          have e2 := mul_nonpos_of_nonneg_of_nonpos hz1.le (by linarith : f (st.x0 + j * st.s) - f (st.x0 + l * st.s) ≤ 0)
          linarith
        linarith [hwopt y hy]

set_option maxHeartbeats 1000000 in
theorem sus_typeII_core (N : ℕ) (ε : ℝ) (hε : 0 < ε) (f : ℕ → ℝ) (hf : DiscConvex N f) (fuel : ℕ)
    (st : SUSState) (hI : CoreInv N ε f (fuel + 1) st) (hM3 : 3 ≤ st.M)
    (hsp : ∀ i < st.M, ∀ k < st.M, f (st.x0 + i * st.s) - f (st.x0 + k * st.s) ≤ (st.M : ℝ) / 20 * ε) :
    CoreInv N ε f fuel (typeIIUpdate st) := by
  have hgm := sus_grid_mem N ε f _ st hI
  have hinv' := susInv_typeII st hI.1 (by omega)
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, hL1, hUN, hmin, -, hs, hM1, hMf⟩ := hI
  have hxLx0 : st.xL ≤ st.x0 := by exact_mod_cast h2
  have hxU : st.x0 + (st.M - 1) * st.s ≤ st.xU := by
    have : ((st.x0 + (st.M - 1) * st.s : ℕ) : ℤ) ≤ st.xU := by
      push_cast [Nat.cast_sub hM1]; exact h3
    exact_mod_cast this
  have hxU' : st.xU ≤ st.x0 + (st.M - 1) * st.s + st.s := by
    have : (st.xU : ℤ) ≤ ((st.x0 + (st.M - 1) * st.s + st.s : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hM1]; exact h4
    exact_mod_cast this
  obtain ⟨j, hj, hjopt⟩ := sus_case_II N f hf ε hε st.x0 st.s st.M st.xL st.xU hM3 hs hgm h1
    hxLx0 hxU hxU' ⟨hL1, hUN⟩ hmin hsp
  unfold typeIIUpdate
  refine ⟨hinv', hL1, hUN, hmin, ⟨st.x0 + j * (2 * st.s), ?_, hjopt⟩, by simp only; omega,
    by simp only; omega, by simp only; omega⟩
  simp only [actSet, Finset.mem_image, Finset.mem_range]
  exact ⟨j, hj, rfl⟩

def CntInv (N : ℕ) (σ : ℝ≥0) (ε δ : ℝ) (st : SUSState) : Prop :=
  ∀ x, st.cnt x = 0 ∨ ∃ m ∈ Finset.Icc 3 N, st.cnt x = nLook N σ ε δ m

theorem sus_typeI_cnt (st : SUSState) (j l : ℕ) : (typeIUpdate st j l).cnt = st.cnt := by
  unfold typeIUpdate; split_ifs <;> rfl

theorem sus_M_le (N : ℕ) (ε : ℝ) (f : ℕ → ℝ) (fuel : ℕ) (st : SUSState)
    (hI : CoreInv N ε f fuel st) : st.M ≤ N := by
  have hg := sus_grid_mem N ε f fuel st hI (st.M - 1) (by have := hI.2.2.2.2.2.2.1; omega)
  have hs := hI.2.2.2.2.2.1
  have hg0 := sus_grid_mem N ε f fuel st hI 0 (by have := hI.2.2.2.2.2.2.1; omega)
  simp only [Finset.mem_Icc] at hg hg0
  have : st.M - 1 ≤ (st.M - 1) * st.s := Nat.le_mul_of_pos_right _ (by omega)
  omega

set_option maxHeartbeats 2000000 in
theorem sus_look_inv (N : ℕ) (σ : ℝ≥0) (hσ : 0 < σ) (ε δ : ℝ) (hε : 0 < ε)
    (hL : 0 < Real.log (2 / alphaSUS N δ)) (f : ℕ → ℝ) (hf : DiscConvex N f)
    (pick : SUSState → (ℕ → ℕ → ℝ) → ℕ × ℕ) (D : ℕ → ℕ → ℝ) (fuel : ℕ) (st : SUSState)
    (hI : CoreInv N ε f (fuel + 1) st) (hC : CntInv N σ ε δ st) (hM3 : 3 ≤ st.M)
    (hacc : ∀ j < st.M, |sampleMean D (st.x0 + j * st.s) (nLook N σ ε δ st.M) - f (st.x0 + j * st.s)|
      ≤ halfWidth σ (alphaSUS N δ) (nLook N σ ε δ st.M)) :
    CoreInv N ε f fuel (lookStep N σ ε δ pick D st) ∧ CntInv N σ ε δ (lookStep N σ ε δ pick D st) := by
  have hMN := sus_M_le N ε f _ st hI
  obtain ⟨_, hhw⟩ := sus_hwLook N σ hσ ε δ hε hL st.M (by omega)
  have hcnt' : ∀ x, (if x ∈ actSet st then nLook N σ ε δ st.M else st.cnt x) = 0 ∨
      ∃ m ∈ Finset.Icc 3 N, (if x ∈ actSet st then nLook N σ ε δ st.M else st.cnt x) = nLook N σ ε δ m := by
    intro x; split_ifs
    · exact Or.inr ⟨st.M, Finset.mem_Icc.2 ⟨hM3, hMN⟩, rfl⟩
    · exact hC x
  unfold lookStep
  dsimp only
  split_ifs with hI' hv
  · obtain ⟨h1, h2, h3, h4⟩ := hv
    have a1 := abs_le.1 (hacc _ h1)
    have a2 := abs_le.1 (hacc _ h2)
    refine ⟨sus_typeI_core N ε f hf fuel _ ?_ _ _ h1 h2 h3 (by linarith), ?_⟩
    · exact hI
    · intro x; rw [sus_typeI_cnt]; exact hcnt' x
  · have hc := Classical.choose_spec hI'
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have a1 := abs_le.1 (hacc _ h1)
    have a2 := abs_le.1 (hacc _ h2)
    refine ⟨sus_typeI_core N ε f hf fuel _ ?_ _ _ h1 h2 h3 (by linarith), ?_⟩
    · exact hI
    · intro x; rw [sus_typeI_cnt]; exact hcnt' x
  · refine ⟨sus_typeII_core N ε hε f hf fuel _ ?_ hM3 ?_, ?_⟩
    · exact hI
    · intro i hi k hk
      have hMR : (0:ℝ) ≤ (st.M:ℝ) / 20 * ε := by positivity
      by_cases hik : i = k
      · subst hik; simp only [sub_self]; exact hMR
      push_neg at hI'
      have := hI' (k, i) hk hi (Ne.symm hik)
      have a1 := abs_le.1 (hacc _ hi)
      have a2 := abs_le.1 (hacc _ hk)
      have : (4:ℝ) * halfWidth σ (alphaSUS N δ) (nLook N σ ε δ st.M) ≤ (st.M:ℝ) / 20 * ε := by
        linarith
      dsimp only
      linarith
    · intro x; exact hcnt' x

set_option maxHeartbeats 2000000 in
theorem sus_final (N : ℕ) (σ : ℝ≥0) (ε δ : ℝ) (hε : 0 < ε)
    (hL : 0 < Real.log (2 / alphaSUS N δ)) (f : ℕ → ℝ)
    (tie : SUSState → (ℕ → ℕ → ℝ) → Bool) (D : ℕ → ℕ → ℝ) (fuel : ℕ) (st : SUSState)
    (hI : CoreInv N ε f fuel st) (hM2 : st.M ≤ 2)
    (hacc : ∀ j < st.M, |sampleMean D (st.x0 + j * st.s) (max (st.cnt (st.x0 + j * st.s)) (nFin N σ ε δ))
        - f (st.x0 + j * st.s)| < ε / 4) :
    finalChoice N σ ε δ tie D st ∈ Finset.Icc 1 N ∧
      ∀ y ∈ Finset.Icc 1 N, f (finalChoice N σ ε δ tie D st) ≤ f y + ε := by
  have hgm := sus_grid_mem N ε f fuel st hI
  obtain ⟨-, -, -, -, ⟨w, hw, hwopt⟩, hs, hM1, -⟩ := hI
  obtain ⟨k, hk, rfl⟩ := sus_mem_act st w hw
  set m : ℕ → ℝ := fun j => sampleMean D (st.x0 + j * st.s)
    (max (st.cnt (st.x0 + j * st.s)) (nFin N σ ε δ)) with hm
  have key : ∀ a b : ℕ, a < st.M → b < st.M → (a = k ∨ b = k) → m a ≤ m b →
      st.x0 + a * st.s ∈ Finset.Icc 1 N ∧ ∀ y ∈ Finset.Icc 1 N, f (st.x0 + a * st.s) ≤ f y + ε := by
    intro a b ha hb hab hmab
    refine ⟨hgm a ha, ?_⟩
    intro y hy
    rcases hab with rfl | rfl
    · linarith [hwopt y hy]
    · have h1 := abs_lt.1 (hacc a ha)
      have h2 := abs_lt.1 (hacc b hb)
      simp only [hm] at hmab
      linarith [hwopt y hy]
  unfold finalChoice
  dsimp only
  have e0 : st.x0 = st.x0 + 0 * st.s := by simp
  have e1 : st.x0 + st.s = st.x0 + 1 * st.s := by simp
  split_ifs with h1 h2 h3 h4
  · have hk0 : k = 0 := by omega
    rw [e0]; exact key 0 0 (by omega) (by omega) (Or.inl hk0.symm) le_rfl
  · rw [e0]; exact key 0 1 (by omega) (by omega) (by omega) (by simp only [hm]; linarith)
  · rw [e1]; exact key 1 0 (by omega) (by omega) (by omega) (by simp only [hm]; linarith)
  · rw [e0]; exact key 0 1 (by omega) (by omega) (by omega) (by simp only [hm]; push_neg at h2 h3; linarith)
  · rw [e1]; exact key 1 0 (by omega) (by omega) (by omega) (by simp only [hm]; push_neg at h2 h3; linarith)

set_option maxHeartbeats 2000000 in
theorem sus_go (N : ℕ) (σ : ℝ≥0) (hσ : 0 < σ) (ε δ : ℝ) (hε : 0 < ε)
    (hL : 0 < Real.log (2 / alphaSUS N δ)) (f : ℕ → ℝ) (hf : DiscConvex N f)
    (pick : SUSState → (ℕ → ℕ → ℝ) → ℕ × ℕ) (tie : SUSState → (ℕ → ℕ → ℝ) → Bool)
    (h : List (ℕ × ℝ))
    (hacc : ∀ x ∈ Finset.Icc 1 N, ∀ n ∈ sampleSizes N σ ε δ, n ≤ (ptVals h x).length →
      |sampleMean (fun x j => (ptVals h x).getD j 0) x n - f x| ≤ halfWidth σ (alphaSUS N δ) n) :
    ∀ fuel st, CoreInv N ε f fuel st → CntInv N σ ε δ st →
      (∃ fuel', CoreInv N ε f fuel' (susGo N σ ε δ pick tie h fuel st).1) ∧
      ∀ z, (susGo N σ ε δ pick tie h fuel st).2 = Step.stop z →
        z ∈ Finset.Icc 1 N ∧ ∀ y ∈ Finset.Icc 1 N, f z ≤ f y + ε := by
  -- final stage helper
  have fin : ∀ fuel st, CoreInv N ε f fuel st → CntInv N σ ε δ st → st.M ≤ 2 →
      (List.range st.M).find? (fun j => decide ((ptVals h (st.x0 + j * st.s)).length <
          max (st.cnt (st.x0 + j * st.s)) (nFin N σ ε δ))) = none →
      finalChoice N σ ε δ tie (fun x j => (ptVals h x).getD j 0) st ∈ Finset.Icc 1 N ∧
      ∀ y ∈ Finset.Icc 1 N, f (finalChoice N σ ε δ tie (fun x j => (ptVals h x).getD j 0) st) ≤ f y + ε := by
    intro fuel st hI hC hM2 hfind
    apply sus_final N σ ε δ hε hL f tie _ fuel st hI hM2
    intro j hj
    have hlen := List.find?_eq_none.1 hfind j (List.mem_range.2 hj)
    simp only [decide_eq_true_eq, not_lt] at hlen
    have hmem : max (st.cnt (st.x0 + j * st.s)) (nFin N σ ε δ) ∈ sampleSizes N σ ε δ := by
      unfold sampleSizes
      rcases hC (st.x0 + j * st.s) with h0 | ⟨m, hm, hm'⟩
      · rw [h0]; simp
      · rcases max_choice (st.cnt (st.x0 + j * st.s)) (nFin N σ ε δ) with e | e <;> rw [e]
        · rw [hm']; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)
        · simp
    have := hacc _ (sus_grid_mem N ε f fuel st hI j hj) _ hmem hlen
    exact lt_of_le_of_lt this (sus_hwFin N σ ε δ hε hL _ (le_max_right _ _))
  intro fuel
  induction fuel with
  | zero =>
    intro st hI hC
    unfold susGo
    have hM2 : st.M ≤ 2 := hI.2.2.2.2.2.2.2
    split
    · exact ⟨⟨0, hI⟩, fun z hz => by simp at hz⟩
    · rename_i hfind
      refine ⟨⟨0, hI⟩, fun z hz => ?_⟩
      simp only [Step.stop.injEq] at hz
      subst hz
      exact fin 0 st hI hC hM2 hfind
  | succ n ih =>
    intro st hI hC
    unfold susGo
    split_ifs with hM3
    · split
      · exact ⟨⟨n + 1, hI⟩, fun z hz => by simp at hz⟩
      · rename_i hfind
        apply ih
        · exact (sus_look_inv N σ hσ ε δ hε hL f hf pick _ n st hI hC hM3 (by
            intro j hj
            have hlen := List.find?_eq_none.1 hfind j (List.mem_range.2 hj)
            simp only [decide_eq_true_eq, not_lt] at hlen
            have hMN := sus_M_le N ε f _ st hI
            exact hacc _ (sus_grid_mem N ε f _ st hI j hj) _
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨hM3, hMN⟩)))
              hlen)).1
        · exact (sus_look_inv N σ hσ ε δ hε hL f hf pick _ n st hI hC hM3 (by
            intro j hj
            have hlen := List.find?_eq_none.1 hfind j (List.mem_range.2 hj)
            simp only [decide_eq_true_eq, not_lt] at hlen
            have hMN := sus_M_le N ε f _ st hI
            exact hacc _ (sus_grid_mem N ε f _ st hI j hj) _
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨hM3, hMN⟩)))
              hlen)).2
    · split
      · exact ⟨⟨n + 1, hI⟩, fun z hz => by simp at hz⟩
      · rename_i hfind
        refine ⟨⟨n + 1, hI⟩, fun z hz => ?_⟩
        simp only [Step.stop.injEq] at hz
        subst hz
        exact fin (n + 1) st hI hC (by omega) hfind

set_option maxHeartbeats 1000000 in
theorem solution (N : ℕ) (hN : 2 ≤ N) (σ : ℝ≥0) (hσ : 0 < σ) (ε : ℝ) (hε : 0 < ε)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (f : ℕ → ℝ) (hf : DiscConvex N f)
    (pick : SUSState → (ℕ → ℕ → ℝ) → ℕ × ℕ) (tie : SUSState → (ℕ → ℕ → ℝ) → Bool)
    (ω : ℕ × ℕ → ℝ) (hω : ω ∈ GoodEvent N σ ε δ f) (t : ℕ) :
    let A := sus N σ ε δ pick tie
    let st := susState N σ ε δ pick tie (histAt A ω t)
    ((∃ x ∈ actSet st, ∀ y ∈ Finset.Icc 1 N, f x ≤ f y + ε / 2) ∧
      (1 ≤ st.xL ∧ st.xU ≤ N ∧ ∃ x ∈ Finset.Icc st.xL st.xU, ∀ y ∈ Finset.Icc 1 N, f x ≤ f y)) ∧
    ∀ z, A (histAt A ω t) = Step.stop z →
      z ∈ Finset.Icc 1 N ∧ ∀ y ∈ Finset.Icc 1 N, f z ≤ f y + ε := by
  intro A st
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < Real.log (2 / alphaSUS N δ) := by
    apply Real.log_pos
    unfold alphaSUS
    rw [div_div_eq_mul_div, lt_div_iff₀ hδ0]
    nlinarith
  set h := histAt A ω t with hh
  have hacc : ∀ x ∈ Finset.Icc 1 N, ∀ n ∈ sampleSizes N σ ε δ, n ≤ (ptVals h x).length →
      |sampleMean (fun x j => (ptVals h x).getD j 0) x n - f x| ≤ halfWidth σ (alphaSUS N δ) n := by
    intro x hx n hn hlen
    have e : sampleMean (fun x j => (ptVals h x).getD j 0) x n = sampleMean (fun x j => ω (x, j)) x n := by
      unfold sampleMean
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have := sus_prefix A ω t x j
      rw [← hh] at this
      exact this (by omega)
    rw [e]
    exact hω x hx n hn
  obtain ⟨z0, hz0, hz0min⟩ := Finset.exists_min_image (Finset.Icc 1 N) f ⟨1, by simp; omega⟩
  have hinit : CoreInv N ε f N (initState N) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [susInv, initState]; push_cast
      refine ⟨⟨trivial, trivial⟩, by linarith, by linarith⟩
    · simp [initState]
    · simp [initState]
    · exact ⟨z0, hz0, hz0min⟩
    · refine ⟨z0, ?_, fun y hy => by linarith [hz0min y hy]⟩
      simp only [actSet, initState, Finset.mem_image, Finset.mem_range]
      simp only [Finset.mem_Icc] at hz0
      exact ⟨z0 - 1, by omega, by omega⟩
    · simp [initState]
    · simp only [initState]; omega
    · simp only [initState]; omega
  have hcinit : CntInv N σ ε δ (initState N) := fun x => Or.inl rfl
  obtain ⟨⟨fuel', hI⟩, hstop⟩ := sus_go N σ hσ ε δ hε hL f hf pick tie h hacc N (initState N) hinit hcinit
  refine ⟨⟨hI.2.2.2.2.1, hI.2.1, hI.2.2.1, hI.2.2.2.1⟩, ?_⟩
  intro z hz
  exact hstop z hz
