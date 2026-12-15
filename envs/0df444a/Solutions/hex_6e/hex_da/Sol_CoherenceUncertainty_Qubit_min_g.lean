-- Prove2me | solution 1 for CoherenceUncertainty.Qubit.min_g
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:23:43.93272+00:00
-- url     : https://prove2.me/submissions/f1baf2f3-aa57-4d7a-ba7c-cdc527d38fe1

import Mathlib
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_f0.hex_1a.Def_CoherenceUncertainty_Qubit_Model

open CoherenceUncertainty.Qubit

lemma mg_binary_eq (y : ℝ) : WildeQIT.binaryEntropy y = Real.binEntropy y / Real.log 2 := by
  unfold WildeQIT.binaryEntropy Real.binEntropy Real.logb
  rw [Real.log_inv, Real.log_inv]; ring

lemma mg_fp_eq (p x : ℝ) : fp p x = Real.binEntropy (x * p + (1 - x) * (1 - p)) / Real.log 2 := by
  unfold fp; rw [mg_binary_eq]

lemma mg_fp_symm (p x : ℝ) : fp p (1 - x) = fp p x := by
  rw [mg_fp_eq, mg_fp_eq, ← Real.binEntropy_one_sub]
  congr 2; ring

lemma mg_fp_concave (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (fp p) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 := hx.1; have hx1 := hx.2; have hy0 := hy.1; have hy1 := hy.2
  have hyx : ∀ z ∈ Set.Icc (0:ℝ) 1, z * p + (1 - z) * (1 - p) ∈ Set.Icc (0:ℝ) 1 := by
    intro z hz
    constructor <;> nlinarith [hz.1, hz.2]
  have key := Real.strictConcave_binEntropy.concaveOn.2 (hyx x hx) (hyx y hy) ha hb hab
  simp only [smul_eq_mul] at key ⊢
  rw [mg_fp_eq, mg_fp_eq, mg_fp_eq]
  have e : (a * x + b * y) * p + (1 - (a * x + b * y)) * (1 - p)
      = a * (x * p + (1 - x) * (1 - p)) + b * (y * p + (1 - y) * (1 - p)) := by
    have : b = 1 - a := by linarith
    subst this; ring
  rw [e, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right key hl.le

lemma mg_fp_anti (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    AntitoneOn (fp p) (Set.Icc (1/2:ℝ) 1) := by
  have hc := mg_fp_concave p hp0 hp1
  intro x hx y hy hxy
  -- x ≤ y in [1/2,1]; x between 1-y and y
  have h1 : (0:ℝ) ≤ 1 - y := by linarith [hy.2]
  have hxm : x ∈ Set.Icc (1 - y) y := ⟨by linarith [hx.1, hy.1], hxy⟩
  have hyI : y ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
  have hyI' : 1 - y ∈ Set.Icc (0:ℝ) 1 := ⟨h1, by linarith [hy.1]⟩
  have hxI : x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hlt : 1 - y ≤ y := by linarith [hy.1]
  by_cases hyy : 1 - y = y
  · have : x = y := by linarith [hxm.1, hxm.2]
    rw [this]
  have hlt' : 1 - y < y := lt_of_le_of_ne hlt hyy
  -- x = λ (1-y) + (1-λ) y
  set l := (y - x) / (y - (1 - y)) with hl
  have hd : 0 < y - (1 - y) := by linarith
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hd.le
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hd]; linarith [hxm.1]
  have hxe : x = l * (1 - y) + (1 - l) * y := by
    rw [hl]; field_simp; ring
  have := hc.2 hyI' hyI hl0 (by linarith : (0:ℝ) ≤ 1 - l) (by ring)
  simp only [smul_eq_mul] at this
  rw [← hxe, mg_fp_symm] at this
  nlinarith [this]

lemma mg_spread (F : ℝ → ℝ) (S : Set ℝ) (hF : ConcaveOn ℝ S F) {a b c d : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≤ b) (hbd : b ≤ d) (hac : a ≤ c) (hcd : c ≤ d) (hs : b + c = a + d) :
    F a + F d ≤ F b + F c := by
  by_cases h : a = d
  · have hb' : b = a := by linarith
    have hc' : c = a := by linarith
    rw [hb', hc', ← h]
  have hlt : a < d := lt_of_le_of_ne (le_trans hab hbd) h
  have hdd : 0 < d - a := by linarith
  set l := (d - b) / (d - a) with hl
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hdd.le
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hdd]; linarith
  have hbe : b = l * a + (1 - l) * d := by rw [hl]; field_simp; ring
  have hce : c = (1 - l) * a + l * d := by
    have : c = a + d - b := by linarith
    rw [this, hbe]; ring
  have h1 := hF.2 ha hd hl0 (by linarith : (0:ℝ) ≤ 1 - l) (by ring)
  have h2 := hF.2 ha hd (by linarith : (0:ℝ) ≤ 1 - l) hl0 (by ring)
  simp only [smul_eq_mul] at h1 h2
  rw [← hbe] at h1; rw [← hce] at h2
  nlinarith

lemma mg_main (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s u v : ℝ)
    (hs0 : 1/2 ≤ s) (hs1 : s ≤ 1) (hu0 : 1/2 ≤ u) (hu1 : u ≤ 1) (hv0 : 1/2 ≤ v) (hv1 : v ≤ 1)
    (huv : u + v ≤ 1 + s) : fp p 1 + fp p s ≤ fp p u + fp p v := by
  have hc := (mg_fp_concave p hp0 hp1).subset (Set.Icc_subset_Icc (by norm_num : (0:ℝ) ≤ 1/2) (le_refl (1:ℝ))) (convex_Icc (1/2:ℝ) 1)
  have han := mg_fp_anti p hp0 hp1
  have mem : ∀ z : ℝ, 1/2 ≤ z → z ≤ 1 → z ∈ Set.Icc (1/2:ℝ) 1 := fun z h1 h2 => ⟨h1, h2⟩
  have m1 : (1:ℝ) ∈ Set.Icc (1/2:ℝ) 1 := mem 1 (by norm_num) le_rfl
  have mh : (1/2:ℝ) ∈ Set.Icc (1/2:ℝ) 1 := mem (1/2) le_rfl (by norm_num)
  wlog hvu : v ≤ u generalizing u v
  · have := this v u hv0 hv1 hu0 hu1 (by linarith) (by linarith)
    linarith
  by_cases h32 : 3/2 ≤ u + v
  · -- spread to (u+v-1, 1)
    have := mg_spread (fp p) _ hc (mem (u+v-1) (by linarith) (by linarith)) (mem v hv0 hv1)
      (mem u hu0 hu1) m1 (by linarith) (by linarith) (by linarith)
      (by linarith) (by ring)
    have h2 := han (mem (u+v-1) (by linarith) (by linarith)) (mem s hs0 hs1) (by linarith)
    linarith
  · push_neg at h32
    have := mg_spread (fp p) _ hc mh (mem v hv0 hv1)
      (mem u hu0 hu1) (mem (u+v-1/2) (by linarith) (by linarith)) (by linarith) (by linarith)
      (by linarith) (by linarith) (by ring)
    have h2 := han (mem (u+v-1/2) (by linarith) (by linarith)) m1 (by linarith)
    have h3 := han mh (mem s hs0 hs1) hs0
    linarith

theorem solution (p c a b : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : 1 / 2 ≤ c) (hc1 : c ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hlo : 1 - Real.sqrt c ≤ a + b) (hhi : a + b ≤ 1 + Real.sqrt c)
    (hdiff : |a - b| ≤ Real.sqrt (1 - c)) :
    fp p 0 + fp p (Real.sqrt c) ≤ fp p a + fp p b := by
  have hs : Real.sqrt (1 - c) ≤ Real.sqrt c := Real.sqrt_le_sqrt (by linarith)
  have hs0 : 1/2 ≤ Real.sqrt c := by
    rw [show (1/2:ℝ) = Real.sqrt (1/4) by
      rw [show (1/4:ℝ) = (1/2)^2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs1 : Real.sqrt c ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hc1
  set s := Real.sqrt c
  have hab := abs_le.mp (hdiff.trans hs)
  have h0 : fp p 0 = fp p 1 := by rw [← mg_fp_symm p 1]; norm_num
  rw [h0]
  have ea : fp p a = fp p (max a (1 - a)) := by
    rcases le_total a (1 - a) with h | h
    · rw [max_eq_right h, mg_fp_symm]
    · rw [max_eq_left h]
  have eb : fp p b = fp p (max b (1 - b)) := by
    rcases le_total b (1 - b) with h | h
    · rw [max_eq_right h, mg_fp_symm]
    · rw [max_eq_left h]
  rw [ea, eb]
  apply mg_main p hp0 hp1 s _ _ hs0 hs1
  · rcases le_total a (1 - a) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · exact max_le (by linarith) (by linarith)
  · rcases le_total b (1 - b) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · exact max_le (by linarith) (by linarith)
  · rcases le_total a (1 - a) with h | h <;> rcases le_total b (1 - b) with h' | h' <;>
      simp only [max_eq_right, max_eq_left, h, h'] <;> linarith [hab.1, hab.2]
