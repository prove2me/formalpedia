-- Prove2me | solution 1 for ErrBoundQG.ProxGrad.theorem_3_4_subdiff_to_prox
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:32:20.582591+00:00
-- url     : https://prove2.me/submissions/d95e0f22-c20f-4617-a2ea-878fc8692d01

import Mathlib
import Definitions.hex_5a.hex_e5.Def_ErrBoundQG_ProxGrad_Setting

open ErrBoundQG.ProxGrad

/-- Turn an `EReal` prox-type inequality with a real right side into a real one. -/
lemma errbq34_real {t q b r : ℝ} (ht : 0 < t) {u : EReal} (hu : u ≠ ⊥)
    (hle : (t : EReal) * u + (q : EReal) ≤ (t : EReal) * (b : EReal) + (r : EReal)) :
    ∃ a : ℝ, u = a ∧ t * a + q ≤ t * b + r := by
  induction u using EReal.rec with
  | bot => exact absurd rfl hu
  | coe a =>
    refine ⟨a, rfl, ?_⟩
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add] at hle
    exact_mod_cast hle
  | top =>
    rw [EReal.coe_mul_top_of_pos ht, EReal.top_add_coe, ← EReal.coe_mul, ← EReal.coe_add]
      at hle
    exact absurd hle (not_le.2 (EReal.coe_lt_top _))

theorem solution {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → EReal)
    (hh : RockafellarMaxMono.Shared.ProperConvex h) (hhc : LowerSemicontinuous h)
    (S : Set (EuclideanSpace ℝ (Fin n))) (hS : S = minSet h) (hSne : S.Nonempty)
    (hstar : ℝ) (hhstar : ∀ x ∈ S, h x = (hstar : EReal)) (ν : ℝ) (hν : 0 < ν)
    (L t : ℝ) (hL : 0 < L) (ht : 0 < t) (hEB : SubdiffErrorBound h S hstar L ν) :
    ProxErrorBound h S hstar (L + t) t ν := by
  intro x hx p hp
  have hxs : h x ≤ ((hstar + ν : ℝ) : EReal) := hx
  have hxtop : h x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hxs
  set c : ℝ := (h x).toReal with hcdef
  have hc : h x = (c : EReal) := (EReal.coe_toReal hxtop (hh.1 x)).symm
  -- h p is real and h p ≤ h x
  have h1 := hp x
  beta_reduce at h1
  rw [hc] at h1
  obtain ⟨a, ha, hac⟩ := errbq34_real ht (hh.1 p) h1
  have hpx : a ≤ c := by
    have : 0 ≤ ‖p - x‖ ^ 2 / 2 := by positivity
    simp at hac
    nlinarith
  -- (x - p)/t is a subgradient of h at p
  have hsub : t⁻¹ • (x - p) ∈ ProxAlg.FixedPoint.subdifferential h p := by
    refine ⟨by rw [ha]; exact EReal.coe_lt_top a, fun z => ?_⟩
    rcases eq_or_ne (h z) ⊤ with hz | hz
    · rw [hz]; exact le_top
    set b : ℝ := (h z).toReal
    have hb : h z = (b : EReal) := (EReal.coe_toReal hz (hh.1 z)).symm
    rw [ha, hb, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have key : ∀ s : ℝ, 0 < s → s < 1 →
        t * a ≤ t * b + inner ℝ (p - x) (z - p) + s / 2 * ‖z - p‖ ^ 2 := by
      intro s hs0 hs1
      have hconv := hh.2.2 p z s hs0 hs1
      rw [ha, hb, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hconv
      set y := (1 - s) • p + s • z
      have hyb : h y ≠ ⊥ := hh.1 y
      have hytop : h y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hconv
      set e : ℝ := (h y).toReal
      have he : h y = (e : EReal) := (EReal.coe_toReal hytop hyb).symm
      rw [he, EReal.coe_le_coe_iff] at hconv
      have h2 := hp y
      beta_reduce at h2
      rw [ha, he] at h2
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h2
      have hyx : y - x = (p - x) + s • (z - p) := by
        simp only [y, smul_sub, sub_smul, one_smul]; abel
      have hnorm : ‖y - x‖ ^ 2 = ‖p - x‖ ^ 2 + 2 * s * inner ℝ (p - x) (z - p)
          + s ^ 2 * ‖z - p‖ ^ 2 := by
        rw [hyx, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
          sq_abs]
        ring
      have hm : t * s * a ≤ t * s * b + s * inner ℝ (p - x) (z - p) + s ^ 2 / 2 * ‖z - p‖ ^ 2 := by
        nlinarith
      have : s * (t * a) ≤ s * (t * b + inner ℝ (p - x) (z - p) + s / 2 * ‖z - p‖ ^ 2) := by
        nlinarith
      exact le_of_mul_le_mul_left this hs0
    have hlim : t * a ≤ t * b + inner ℝ (p - x) (z - p) := by
      by_contra hcon
      rw [not_le] at hcon
      set D := t * a - (t * b + inner ℝ (p - x) (z - p))
      have hD : 0 < D := by simp only [D]; linarith
      set K := ‖z - p‖ ^ 2
      have hK : 0 ≤ K := by positivity
      set s := min (1 / 2) (D / (K + 1))
      have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
      have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hk := key s hs0 hs1
      have hsD : s * (K + 1) ≤ D := by
        have := min_le_right (1 / 2 : ℝ) (D / (K + 1))
        rw [le_div_iff₀ (by positivity)] at this
        exact this
      nlinarith
    have hin : inner ℝ (t⁻¹ • (x - p)) (z - p) = -(t⁻¹ * inner ℝ (p - x) (z - p)) := by
      rw [inner_smul_left, ← neg_sub p x, inner_neg_left]
      simp
    rw [hin]
    have : t⁻¹ * (t * a) ≤ t⁻¹ * (t * b + inner ℝ (p - x) (z - p)) :=
      mul_le_mul_of_nonneg_left hlim (by positivity)
    rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul, one_mul] at this
    linarith
  have hpS : p ∈ sublevel h (hstar + ν) := by
    show h p ≤ _
    rw [ha]
    exact le_trans (EReal.coe_le_coe_iff.2 hpx) (hc ▸ hxs)
  have hd := hEB p hpS _ hsub
  have htri := Metric.infDist_le_infDist_add_dist (x := x) (y := p) (s := S)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht)] at hd
  rw [dist_eq_norm] at htri
  have : ‖x - p‖ = t * (t⁻¹ * ‖x - p‖) := by field_simp
  nlinarith
