-- Prove2me | solution 1 for RoulletRioul2026.thm_binary_mgl
-- status  : ACCEPTED   (prove)
-- author  : @frknbls
-- created : 2026-12-17T20:59:52.559912+00:00
-- url     : https://prove2.me/submissions/daa70e52-aa87-4af5-bfc8-6bd9161bb5f2

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs

namespace RoulletRioul2026

open Real Set Filter Topology

/-- `A t = log (1 + t) - log (1 - t)` (twice the inverse hyperbolic tangent). -/
noncomputable def mglA (t : ℝ) : ℝ := log (1 + t) - log (1 - t)

lemma mglA_hasDerivAt {t : ℝ} (h0 : -1 < t) (h1 : t < 1) :
    HasDerivAt mglA (2 / (1 - t ^ 2)) t := by
  have ha := ((hasDerivAt_id t).const_add 1).log (by simp; linarith)
  have hb := ((hasDerivAt_id t).const_sub 1).log (by simp; linarith)
  have hne1 : (1 + t) ≠ 0 := by linarith
  have hne2 : (1 - t) ≠ 0 := by linarith
  have hne3 : (1 - t ^ 2) ≠ 0 := by nlinarith
  show HasDerivAt (fun s => log (1 + s) - log (1 - s)) _ t
  refine (ha.sub hb).congr_deriv ?_
  simp only [id]
  field_simp
  ring

lemma mglA_ge {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : 2 * t ≤ mglA t := by
  have hs := hasSum_log_sub_log_of_abs_lt_one (x := t) (abs_lt.2 ⟨by linarith, h1⟩)
  have := le_hasSum hs 0 (fun j _ => by positivity)
  simpa [mglA] using this

lemma mglA_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < mglA t := by
  have := mglA_ge h0.le h1
  linarith

/-- `ψ t = (1 - t²) A(t) / t`. -/
noncomputable def mglPsi (t : ℝ) : ℝ := (1 - t ^ 2) * mglA t / t

lemma mglPsi_hasDerivAt {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt mglPsi ((2 * t - (1 + t ^ 2) * mglA t) / t ^ 2) t := by
  have hA := mglA_hasDerivAt (by linarith : -1 < t) h1
  have hp := ((hasDerivAt_pow 2 t).const_sub 1)
  have hne3 : (1 - t ^ 2) ≠ 0 := by nlinarith
  show HasDerivAt (fun s => (1 - s ^ 2) * mglA s / s) _ t
  refine ((hp.mul hA).div (hasDerivAt_id t) h0.ne').congr_deriv ?_
  simp only [id, Pi.mul_apply]
  field_simp
  ring

lemma mglPsi_antitone : AntitoneOn mglPsi (Ioo 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
  · intro t ht
    exact (mglPsi_hasDerivAt ht.1 ht.2).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    exact (mglPsi_hasDerivAt ht.1 ht.2).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    rw [(mglPsi_hasDerivAt ht.1 ht.2).deriv]
    have hg := mglA_ge ht.1.le ht.2
    have hp := mglA_pos ht.1 ht.2
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) hp.le]

/-- `Φ_c(t) = A(c t) / A(t)`. -/
noncomputable def mglPhi (c t : ℝ) : ℝ := mglA (c * t) / mglA t

lemma mglPhi_antitone {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    AntitoneOn (mglPhi c) (Ioo 0 1) := by
  have hD : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (mglPhi c)
      ((2 / (1 - (c * t) ^ 2) * c * mglA t - mglA (c * t) * (2 / (1 - t ^ 2))) /
        mglA t ^ 2) t := by
    intro t ht
    have hct0 : 0 < c * t := mul_pos hc0 ht.1
    have hct1 : c * t < 1 := by nlinarith [ht.2]
    have h1 := (mglA_hasDerivAt (by linarith : -1 < c * t) hct1).comp t
      ((hasDerivAt_id t).const_mul c)
    have h2 := mglA_hasDerivAt (by linarith [ht.1] : -1 < t) ht.2
    show HasDerivAt (fun s => mglA (c * s) / mglA s) _ t
    refine (h1.div h2 (mglA_pos ht.1 ht.2).ne').congr_deriv ?_
    simp only [Function.comp_apply, mul_one]
  apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
  · intro t ht
    exact (hD t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    exact (hD t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    rw [(hD t ht).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have hct0 : 0 < c * t := mul_pos hc0 ht.1
    have hct1 : c * t < 1 := by nlinarith [ht.2]
    have hle : c * t ≤ t := by nlinarith [ht.1]
    have hpsi := mglPsi_antitone ⟨hct0, hct1⟩ ht hle
    unfold mglPsi at hpsi
    rw [div_le_div_iff₀ ht.1 hct0] at hpsi
    have ha : 0 < 1 - (c * t) ^ 2 := by nlinarith
    have hb : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have key : c * (1 - t ^ 2) * mglA t ≤ (1 - (c * t) ^ 2) * mglA (c * t) := by
      have : (c * (1 - t ^ 2) * mglA t) * t ≤ ((1 - (c * t) ^ 2) * mglA (c * t)) * t := by
        nlinarith
      exact le_of_mul_le_mul_right this ht.1
    have hexpr : 2 / (1 - (c * t) ^ 2) * c * mglA t - mglA (c * t) * (2 / (1 - t ^ 2)) =
        2 * (c * (1 - t ^ 2) * mglA t - (1 - (c * t) ^ 2) * mglA (c * t)) /
          ((1 - (c * t) ^ 2) * (1 - t ^ 2)) := by
      have ha2 : 1 - c ^ 2 * t ^ 2 ≠ 0 := by nlinarith
      have hb2 : 1 - t ^ 2 ≠ 0 := hb.ne'
      field_simp
    rw [hexpr]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    linarith


lemma log_sub_eq_mglA {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    log (1 - u) - log u = mglA (1 - 2 * u) := by
  unfold mglA
  have e1 : 1 + (1 - 2 * u) = 2 * (1 - u) := by ring
  have e2 : 1 - (1 - 2 * u) = 2 * u := by ring
  rw [e1, e2, log_mul (by norm_num) (by linarith), log_mul (by norm_num) h0.ne']
  ring

lemma binEntropy_hasDerivAt_mglA {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    HasDerivAt binEntropy (mglA (1 - 2 * u)) u := by
  rw [← log_sub_eq_mglA h0 h1]
  exact hasDerivAt_binEntropy h0.ne' h1.ne

lemma mglK_hasDerivAt {b u : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 2⁻¹) (hu0 : 0 < u) (hu1 : u < 2⁻¹) :
    HasDerivAt (fun v => binEntropy (v + b - 2 * v * b))
      ((1 - 2 * b) * mglA ((1 - 2 * b) * (1 - 2 * u))) u := by
  have hw0 : 0 < u + b - 2 * u * b := by nlinarith
  have hw1 : u + b - 2 * u * b < 1 := by nlinarith
  have hin : HasDerivAt (fun v => v + b - 2 * v * b) (1 - 2 * b) u := by
    have := ((hasDerivAt_id' u).add_const b).sub (((hasDerivAt_id' u).const_mul 2).mul_const b)
    refine this.congr_deriv ?_
    ring
  have := (binEntropy_hasDerivAt_mglA hw0 hw1).comp u hin
  refine this.congr_deriv ?_
  rw [show 1 - 2 * (u + b - 2 * u * b) = (1 - 2 * b) * (1 - 2 * u) by ring]
  ring

lemma mgl_slope_eq {b u1 u2 : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 2⁻¹) (h0 : 0 ≤ u1) (h12 : u1 < u2)
    (h2 : u2 ≤ 2⁻¹) :
    ∃ ξ ∈ Ioo u1 u2,
      (binEntropy (u2 + b - 2 * u2 * b) - binEntropy (u1 + b - 2 * u1 * b)) /
        (binEntropy u2 - binEntropy u1) = (1 - 2 * b) * mglPhi (1 - 2 * b) (1 - 2 * ξ) := by
  obtain ⟨ξ, hξ, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun v => binEntropy (v + b - 2 * v * b))
    (fun v => (1 - 2 * b) * mglA ((1 - 2 * b) * (1 - 2 * v))) h12
    (by fun_prop)
    (fun x hx => mglK_hasDerivAt hb0 hb1 (by linarith [hx.1]) (by linarith [hx.2]))
    binEntropy (fun v => mglA (1 - 2 * v)) binEntropy_continuous.continuousOn
    (fun x hx => binEntropy_hasDerivAt_mglA (by linarith [hx.1]) (by linarith [hx.2]))
  refine ⟨ξ, hξ, ?_⟩
  have hA : 0 < mglA (1 - 2 * ξ) := mglA_pos (by linarith [hξ.2]) (by linarith [hξ.1])
  have hd : 0 < binEntropy u2 - binEntropy u1 :=
    sub_pos.2 (binEntropy_strictMonoOn ⟨h0, by linarith⟩ ⟨by linarith, h2⟩ h12)
  unfold mglPhi
  rw [div_eq_iff hd.ne', mul_div_assoc', div_mul_eq_mul_div, eq_div_iff hA.ne']
  linarith [heq]

lemma mglR_mono {b ξ η : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 2⁻¹) (hξ0 : 0 < ξ) (hξη : ξ ≤ η)
    (hη : η < 2⁻¹) :
    (1 - 2 * b) * mglPhi (1 - 2 * b) (1 - 2 * ξ) ≤ (1 - 2 * b) * mglPhi (1 - 2 * b) (1 - 2 * η) := by
  rcases eq_or_lt_of_le hb1 with h | h
  · subst h; norm_num
  · apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact mglPhi_antitone (by linarith) (by linarith) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)

lemma univ_zmod2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

lemma ent_zmod2 (P : ZMod 2 → ℝ) : ent P = negMulLog (P 0) + negMulLog (P 1) := by
  unfold ent
  rw [univ_zmod2, Finset.sum_pair (by decide)]

lemma conv_zmod2_zero (P Q : ZMod 2 → ℝ) : conv P Q 0 = P 0 * Q 0 + P 1 * Q 1 := by
  unfold conv
  rw [univ_zmod2, Finset.sum_pair (by decide)]
  have e : (0 : ZMod 2) - 1 = 1 := by decide
  simp [e]

lemma conv_zmod2_one (P Q : ZMod 2 → ℝ) : conv P Q 1 = P 0 * Q 1 + P 1 * Q 0 := by
  unfold conv
  rw [univ_zmod2, Finset.sum_pair (by decide)]
  simp

lemma simplex_zmod2 {P : ZMod 2 → ℝ} (hP : P ∈ stdSimplex ℝ (ZMod 2)) :
    0 ≤ P 0 ∧ P 0 ≤ 1 ∧ P 1 = 1 - P 0 := by
  obtain ⟨hnn, hs⟩ := hP
  rw [univ_zmod2, Finset.sum_pair (by decide)] at hs
  have := hnn 1
  exact ⟨hnn 0, by linarith, by linarith⟩

lemma binEntropy_eq_cases {p u : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 2⁻¹)
    (h : binEntropy p = binEntropy u) : p = u ∨ p = 1 - u := by
  rcases le_or_gt p 2⁻¹ with hp | hp
  · left
    exact binEntropy_strictMonoOn.injOn ⟨hp0, hp⟩ ⟨hu0, hu1⟩ h
  · right
    have : 1 - p = u := binEntropy_strictMonoOn.injOn ⟨by linarith, by linarith⟩ ⟨hu0, hu1⟩
      (by rw [binEntropy_one_sub]; exact h)
    linarith

lemma minOutEnt_zmod2 {u b : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 2⁻¹) (hb0 : 0 ≤ b) (hb1 : b ≤ 2⁻¹) :
    minOutEnt (ZMod 2) (binEntropy u) (binEntropy b) = binEntropy (u + b - 2 * u * b) := by
  unfold minOutEnt
  have key : {z : ℝ | ∃ P ∈ stdSimplex ℝ (ZMod 2), ∃ Q ∈ stdSimplex ℝ (ZMod 2),
      ent P = binEntropy u ∧ ent Q = binEntropy b ∧ ent (conv P Q) = z} =
      {binEntropy (u + b - 2 * u * b)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨P, hP, Q, hQ, hx, hy, rfl⟩
      obtain ⟨hp0, hp1, hP1⟩ := simplex_zmod2 hP
      obtain ⟨hq0, hq1, hQ1⟩ := simplex_zmod2 hQ
      rw [ent_zmod2, hP1, ← binEntropy_eq_negMulLog_add_negMulLog_one_sub] at hx
      rw [ent_zmod2, hQ1, ← binEntropy_eq_negMulLog_add_negMulLog_one_sub] at hy
      rw [ent_zmod2, conv_zmod2_zero, conv_zmod2_one, hP1, hQ1]
      have e : P 0 * (1 - Q 0) + (1 - P 0) * Q 0 = 1 - (P 0 * Q 0 + (1 - P 0) * (1 - Q 0)) := by
        ring
      rw [e, ← binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      rcases binEntropy_eq_cases hp0 hp1 hu0 hu1 hx with h1 | h1 <;>
      rcases binEntropy_eq_cases hq0 hq1 hb0 hb1 hy with h2 | h2 <;>
      rw [h1, h2] <;>
      first
        | (congr 1; ring1)
        | (rw [← binEntropy_one_sub]; congr 1; ring1)
    · rintro rfl
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      refine ⟨fun j => if j = 0 then u else 1 - u, ⟨?_, ?_⟩,
        fun j => if j = 0 then b else 1 - b, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · intro j
        dsimp only
        split_ifs <;> linarith
      · rw [univ_zmod2, Finset.sum_pair (by decide)]
        simp [h10]
      · intro j
        dsimp only
        split_ifs <;> linarith
      · rw [univ_zmod2, Finset.sum_pair (by decide)]
        simp [h10]
      · rw [ent_zmod2, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        simp [h10]
      · rw [ent_zmod2, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        simp [h10]
      · rw [ent_zmod2, conv_zmod2_zero, conv_zmod2_one, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        simp only [h10, if_true, if_false]
        rw [add_comm]
        congr 2 <;> ring
  rw [key, csInf_singleton]

theorem thm_binary_mgl : MGLHolds (ZMod 2) := by
  intro y hy
  have hcard : ((Fintype.card (ZMod 2) : ℕ) : ℝ) = 2 := by rw [ZMod.card]; norm_num
  rw [hcard] at hy ⊢
  have hsurj : ∀ x ∈ Icc (0 : ℝ) (log 2), ∃ u ∈ Icc (0 : ℝ) 2⁻¹, binEntropy u = x := by
    intro x hx
    have := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      binEntropy_continuous.continuousOn
    simp only [binEntropy_zero, binEntropy_two_inv] at this
    exact this hx
  obtain ⟨b, hb, rfl⟩ := hsurj y hy
  apply convexOn_of_slope_mono_adjacent (convex_Icc _ _)
  intro x1 x2 x3 hx1 hx3 h12 h23
  have hx2 : x2 ∈ Icc 0 (log 2) := ⟨by linarith [hx1.1], by linarith [hx3.2]⟩
  obtain ⟨u1, hu1, rfl⟩ := hsurj x1 hx1
  obtain ⟨u2, hu2, rfl⟩ := hsurj x2 hx2
  obtain ⟨u3, hu3, rfl⟩ := hsurj x3 hx3
  have hu12 : u1 < u2 := (binEntropy_strictMonoOn.lt_iff_lt hu1 hu2).1 h12
  have hu23 : u2 < u3 := (binEntropy_strictMonoOn.lt_iff_lt hu2 hu3).1 h23
  show (minOutEnt (ZMod 2) (binEntropy u2) (binEntropy b) -
      minOutEnt (ZMod 2) (binEntropy u1) (binEntropy b)) / (binEntropy u2 - binEntropy u1) ≤
    (minOutEnt (ZMod 2) (binEntropy u3) (binEntropy b) -
      minOutEnt (ZMod 2) (binEntropy u2) (binEntropy b)) / (binEntropy u3 - binEntropy u2)
  rw [minOutEnt_zmod2 hu1.1 hu1.2 hb.1 hb.2, minOutEnt_zmod2 hu2.1 hu2.2 hb.1 hb.2,
    minOutEnt_zmod2 hu3.1 hu3.2 hb.1 hb.2]
  obtain ⟨ξ, hξ, e1⟩ := mgl_slope_eq hb.1 hb.2 hu1.1 hu12 hu2.2
  obtain ⟨η, hη, e2⟩ := mgl_slope_eq hb.1 hb.2 (by linarith [hu1.1]) hu23 hu3.2
  rw [e1, e2]
  exact mglR_mono hb.1 hb.2 (by linarith [hξ.1, hu1.1]) (by linarith [hξ.2, hη.1])
    (by linarith [hη.2, hu3.2])

end RoulletRioul2026

namespace RoulletRioul2026

open Real Set Filter Topology

theorem _root_.solution : MGLHolds (ZMod 2) := RoulletRioul2026.thm_binary_mgl

end RoulletRioul2026
