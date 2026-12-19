-- Prove2me | solution 1 for ConstructiveBundling.proposition_7
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:59:08.501944+00:00
-- url     : https://prove2.me/submissions/c46761ba-87bc-44c9-b79f-345f4963ddb4

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_db.hex_14.Def_ConstructiveBundling_Applications

open ConstructiveBundling

private lemma leftMin {x y : ℝ} {z : ℝ → ℝ} {d : ℝ} (hxy : x < y)
    (hd : HasDerivWithinAt z d (Set.Icc x y) x) (h : IsMinOn z (Set.Icc x y) x) : 0 ≤ d := by
  have hT : y - x ∈ posTangentConeAt (Set.Icc x y) x :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_eq_Icc hxy.le])
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hxy)
  simpa using! h.localize.hasFDerivWithinAt_nonneg hd hT

private lemma rightMin {x y : ℝ} {z : ℝ → ℝ} {d : ℝ} (hxy : x < y)
    (hd : HasDerivWithinAt z d (Set.Icc x y) y) (h : IsMinOn z (Set.Icc x y) y) : d ≤ 0 := by
  have hT : x - y ∈ posTangentConeAt (Set.Icc x y) y :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm, segment_eq_Icc hxy.le])
  apply nonpos_of_mul_nonneg_right _ (sub_neg.mpr hxy)
  simpa using! h.localize.hasFDerivWithinAt_nonneg hd hT

private lemma signMono : Monotone Real.sign := by
  intro x y h
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_neg hy]
    · norm_num
    · rw [Real.sign_of_pos hy]; norm_num
  · rcases h.eq_or_lt with rfl | hy
    · exact le_rfl
    · rw [Real.sign_of_pos hy]; norm_num
  · rw [Real.sign_of_pos hx, Real.sign_of_pos (hx.trans_le h)]

theorem solution (tlo thi : ℝ) (hlt : tlo < thi) (z : ℝ → ℝ)
    (hz : ContDiffOn ℝ 1 z (typeSpace tlo thi)) :
    StrictQuasiconcaveOn (typeSpace tlo thi) z ↔
      (¬ ∃ t ∈ (typeSpace tlo thi), ∃ t' ∈ (typeSpace tlo thi), t < t' ∧
          Real.sign (derivWithin z (typeSpace tlo thi) t) < 0 ∧
          0 < Real.sign (derivWithin z (typeSpace tlo thi) t')) ∧
        ∀ c d : ℝ, c < d → Set.Icc c d ⊆ (typeSpace tlo thi) →
          ¬ ∀ t ∈ Set.Icc c d, derivWithin z (typeSpace tlo thi) t = 0 := by
  let T := typeSpace tlo thi
  let D := derivWithin z T
  have hd : ∀ x ∈ T, HasDerivWithinAt z (D x) T x :=
    fun x hx => (hz.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have mvt (x y : ℝ) (hx : x ∈ T) (hy : y ∈ T) (hxy : x < y) :
      ∃ w ∈ Set.Ioo x y, D w = (z y - z x) / (y - x) := by
    have hsub := Set.Icc_subset_Icc hx.1 hy.2
    refine exists_hasDerivAt_eq_slope z D hxy (hz.continuousOn.mono hsub) ?_
    intro w hw
    exact (hd w (hsub (Set.Ioo_subset_Icc_self hw))).hasDerivAt
      (Filter.mem_of_superset (Icc_mem_nhds hw.1 hw.2) hsub)
  constructor
  · intro h
    have between (x y : ℝ) (hx : x ∈ T) (hy : y ∈ T) (hxy : x < y)
        (s : ℝ) (hs : s ∈ Set.Ioo x y) : min (z x) (z y) < z s := by
      have hp := sub_pos.mpr hxy
      have he := h x hx y hy hxy.ne ((y - s) / (y - x)) (div_pos (sub_pos.mpr hs.2) hp)
        ((div_lt_one hp).mpr (by linarith [hs.1]))
      rwa [show (y - s) / (y - x) * x + (1 - (y - s) / (y - x)) * y = s by field_simp; ring] at he
    constructor
    · rintro ⟨x, hx, y, hy, hxy, h1, h2⟩
      have hsub := Set.Icc_subset_Icc hx.1 hy.2
      have hmin : ∀ s ∈ Set.Icc x y, min (z x) (z y) ≤ z s := by
        intro s hs
        rcases hs.1.eq_or_lt with hxs | hxs
        · rw [← hxs]; exact min_le_left _ _
        rcases hs.2.eq_or_lt with hsy | hsy
        · rw [hsy]; exact min_le_right _ _
        exact (between x y hx hy hxy s ⟨hxs, hsy⟩).le
      rcases le_total (z x) (z y) with e | e
      · have hm : IsMinOn z (Set.Icc x y) x := fun s hs => by simpa [min_eq_left e] using hmin s hs
        have hp := signMono (leftMin hxy ((hd x hx).mono hsub) hm)
        exact (not_lt.mpr (by simpa [D, T] using hp)) h1
      · have hm : IsMinOn z (Set.Icc x y) y := fun s hs => by simpa [min_eq_right e] using hmin s hs
        have hp := signMono (rightMin hxy ((hd y hy).mono hsub) hm)
        exact (not_lt.mpr (by simpa [D, T] using hp)) h2
    · intro x y hxy hsub hzero
      obtain ⟨s, hxs, hsy⟩ := exists_between hxy
      have hx := hsub (Set.left_mem_Icc.mpr hxy.le)
      have hy := hsub (Set.right_mem_Icc.mpr hxy.le)
      have hs := hsub (show s ∈ Set.Icc x y from ⟨hxs.le, hsy.le⟩)
      have hconst (w : ℝ) (hw : w ∈ T) (hxw : x < w) (hwy : w ≤ y) : z w = z x := by
        obtain ⟨u, hu, he⟩ := mvt x w hx hw hxw
        have e : D u = 0 := hzero u ⟨hu.1.le, hu.2.le.trans hwy⟩
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp (he.symm.trans e)).resolve_right (sub_pos.mpr hxw).ne')
      have hp := between x y hx hy hxy s ⟨hxs, hsy⟩
      rw [hconst s hs hxs hsy.le, hconst y hy hxy le_rfl, min_self] at hp
      exact lt_irrefl _ hp
  · rintro ⟨hcross, hflat⟩
    have high (x y : ℝ) (hx : x ∈ T) (hy : y ∈ T) (hxy : x < y) (h : z x = z y) :
        ∃ w ∈ Set.Icc x y, z x < z w ∨ z w < z x := by
      by_contra! hn
      have hsub := Set.Icc_subset_Icc hx.1 hy.2
      apply hflat x y hxy hsub
      intro w hw
      have hc : Set.EqOn z (fun _ => z x) (Set.Icc x y) :=
        fun u hu => le_antisymm (hn u hu).1 (hn u hu).2
      have he := ((hd w (hsub hw)).mono hsub).derivWithin (uniqueDiffOn_Icc hxy w hw)
      rw [derivWithin_congr hc (hc hw)] at he
      simpa [D, T] using he.symm
    have nodip (x y : ℝ) (hx : x ∈ T) (hy : y ∈ T) (hxy : x < y)
        (s : ℝ) (hs : s ∈ Set.Ioo x y) : min (z x) (z y) < z s := by
      by_contra! h
      have hs' : s ∈ T := ⟨hx.1.trans hs.1.le, hs.2.le.trans hy.2⟩
      have slopes (u w : ℝ) (hu : u ∈ T) (hw : w ∈ T) (huw : u < w)
          (hz' : z w ≤ z u) : ∃ r ∈ Set.Ioo u w, Real.sign (D r) < 0 := by
        obtain ⟨x', y', hx', hy', hxy', hdec⟩ : ∃ x' y', u ≤ x' ∧ y' ≤ w ∧ x' < y' ∧ z y' < z x' := by
          rcases hz'.eq_or_lt with e | e
          · obtain ⟨a, ha, hza⟩ := high u w hu hw huw e.symm
            rcases hza with e' | e'
            · exact ⟨a, w, ha.1, le_rfl, lt_of_le_of_ne ha.2 (by rintro rfl; linarith), by linarith⟩
            · exact ⟨u, a, le_rfl, ha.2, lt_of_le_of_ne ha.1 (by rintro rfl; linarith), e'⟩
          · exact ⟨u, w, le_rfl, le_rfl, huw, e⟩
        obtain ⟨r, hr, he⟩ := mvt x' y' ⟨hu.1.trans hx', hxy'.le.trans (hy'.trans hw.2)⟩
          ⟨hu.1.trans (hx'.trans hxy'.le), hy'.trans hw.2⟩ hxy'
        refine ⟨r, ⟨hx'.trans_lt hr.1, hr.2.trans_le hy'⟩, ?_⟩
        rw [he, Real.sign_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr hdec) (sub_pos.mpr hxy'))]
        norm_num
      have rises (u w : ℝ) (hu : u ∈ T) (hw : w ∈ T) (huw : u < w)
          (hz' : z u ≤ z w) : ∃ r ∈ Set.Ioo u w, 0 < Real.sign (D r) := by
        obtain ⟨x', y', hx', hy', hxy', hdec⟩ : ∃ x' y', u ≤ x' ∧ y' ≤ w ∧ x' < y' ∧ z x' < z y' := by
          rcases hz'.eq_or_lt with e | e
          · obtain ⟨a, ha, hza⟩ := high u w hu hw huw e
            rcases hza with e' | e'
            · exact ⟨u, a, le_rfl, ha.2, lt_of_le_of_ne ha.1 (by rintro rfl; linarith), e'⟩
            · exact ⟨a, w, ha.1, le_rfl, lt_of_le_of_ne ha.2 (by rintro rfl; linarith), by linarith⟩
          · exact ⟨u, w, le_rfl, le_rfl, huw, e⟩
        obtain ⟨r, hr, he⟩ := mvt x' y' ⟨hu.1.trans hx', hxy'.le.trans (hy'.trans hw.2)⟩
          ⟨hu.1.trans (hx'.trans hxy'.le), hy'.trans hw.2⟩ hxy'
        refine ⟨r, ⟨hx'.trans_lt hr.1, hr.2.trans_le hy'⟩, ?_⟩
        rw [he, Real.sign_of_pos (div_pos (sub_pos.mpr hdec) (sub_pos.mpr hxy'))]
        norm_num
      obtain ⟨r, hr, hneg⟩ := slopes x s hx hs' hs.1 (h.trans (min_le_left _ _))
      obtain ⟨w, hw, hpos⟩ := rises s y hs' hy hs.2 (h.trans (min_le_right _ _))
      exact hcross ⟨r, ⟨hx.1.trans hr.1.le, hr.2.le.trans hs'.2⟩, w,
        ⟨hs'.1.trans hw.1.le, hw.2.le.trans hy.2⟩, hr.2.trans hw.1, hneg, hpos⟩
    intro x hx y hy hne p hp hq
    rcases lt_or_gt_of_ne hne with h | h
    · exact nodip x y hx hy h _ ⟨by nlinarith, by nlinarith⟩
    · rw [min_comm]
      exact nodip y x hy hx h _ ⟨by nlinarith, by nlinarith⟩
