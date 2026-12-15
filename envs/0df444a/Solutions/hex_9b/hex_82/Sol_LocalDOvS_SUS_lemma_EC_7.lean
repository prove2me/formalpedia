-- Prove2me | solution 1 for LocalDOvS.SUS.lemma_EC_7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:56:02.595031+00:00
-- url     : https://prove2.me/submissions/b8c55ff4-1b4d-4ba9-bfd9-6e98725a15ea

import Mathlib
import Definitions.hex_d2.hex_59.Def_LocalDOvS_SUS_DiscConvex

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
theorem solution (h : ℝ → ℝ) (M : ℕ) (a : ℝ) (hM : 3 ≤ M) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hconv : ConvexOn ℝ (Set.Icc (1 : ℝ) (M + a)) h) :
    DiscConvex M (fun n => h n) ∧
    ∀ ε : ℝ, 0 < ε →
      (∀ i ∈ Finset.Icc 1 M, ∀ j ∈ Finset.Icc 1 M, h i - h j ≤ (M : ℝ) / 20 * ε) →
      ∃ y ∈ Finset.Icc 1 ((M + 1) / 2), ∀ x ∈ Set.Icc (1 : ℝ) (M + a),
        h ((2 * y - 1 : ℕ) : ℝ) ≤ h x + ε / 2 := by
  constructor
  · intro x hx2 hxM
    have hx1 : 1 ≤ x := by omega
    have hxR : (2:ℝ) ≤ x := by exact_mod_cast hx2
    have hxMR : (x:ℝ) + 1 ≤ M := by exact_mod_cast hxM
    have hm1 : (x:ℝ) - 1 ∈ Set.Icc (1:ℝ) (M + a) := ⟨by linarith, by linarith⟩
    have hm2 : (x:ℝ) + 1 ∈ Set.Icc (1:ℝ) (M + a) := ⟨by linarith, by linarith⟩
    have hmid := hconv.2 hm1 hm2 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)
    simp only [smul_eq_mul] at hmid
    have e : (1/2:ℝ) * ((x:ℝ) - 1) + 1/2 * ((x:ℝ) + 1) = x := by ring
    rw [e] at hmid
    show 2 * h (x:ℝ) ≤ h ((x + 1 : ℕ) : ℝ) + h ((x - 1 : ℕ) : ℝ)
    push_cast [Nat.cast_sub hx1]
    linarith
  · intro ε hε hsp
    have h3 : ∀ u v w, u ∈ Set.Icc (1:ℝ) (M + a) → v ∈ Set.Icc (1:ℝ) (M + a) →
        w ∈ Set.Icc (1:ℝ) (M + a) → u ≤ v → v ≤ w →
        (w - v) * (h v - h u) ≤ (v - u) * (h w - h v) := by
      intro x y z hx hy hz hxy hyz
      rcases eq_or_lt_of_le hxy with rfl | hxy'
      · simp
      rcases eq_or_lt_of_le hyz with rfl | hyz'
      · simp
      have := hconv.slope_mono_adjacent hx hz hxy' hyz'
      rw [div_le_div_iff₀ (by linarith) (by linarith)] at this
      linarith
    have hMR : (3:ℝ) ≤ M := by exact_mod_cast hM
    obtain ⟨j, hj, hjz⟩ := sus_core h (fun r => r ∈ Set.Icc (1:ℝ) (M + a))
      (fun j => 1 + (j:ℝ) * 1) 1 1 (fun j => rfl) one_pos M hM ε hε h3
      (by intro j hj
          have : (j:ℝ) + 1 ≤ M := by exact_mod_cast hj
          have : (0:ℝ) ≤ j := by positivity
          exact ⟨by linarith, by linarith⟩)
      (by intro i hi j hj
          have := hsp (i + 1) (by simp; omega) (j + 1) (by simp; omega)
          push_cast at this
          simpa [add_comm] using this)
    refine ⟨j + 1, by simp; omega, ?_⟩
    intro x hx
    have := hjz x hx (by linarith [hx.1]) (by linarith [hx.2])
    have e : ((2 * (j + 1) - 1 : ℕ) : ℝ) = 1 + ((2 * j : ℕ) : ℝ) * 1 := by
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]; push_cast; ring
    rw [e]
    exact this
