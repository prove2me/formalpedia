-- Prove2me | solution 1 for MatMulTimeLP.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:38:23.960737+00:00
-- url     : https://prove2.me/submissions/9b15f06e-bd1c-4491-ae7e-977851e296ab

import Mathlib
import Definitions.hex_24.hex_29.Def_MatMulTimeLP_Chain

section
namespace MatMulTimeLP
namespace Dev
namespace L57

lemma hasDerivAt_of_pieces {f g1 g2 : ℝ → ℝ} {c : ℝ}
    (h1 : HasDerivAt g1 c 0) (h2 : HasDerivAt g2 c 0)
    (e1 : ∀ s, 0 ≤ s → f s = g1 s) (e2 : ∀ s, s ≤ 0 → f s = g2 s) : HasDerivAt f c 0 := by
  have a1 : HasDerivWithinAt f c (Set.Ici 0) 0 :=
    h1.hasDerivWithinAt.congr (fun s hs => e1 s hs) (e1 0 le_rfl)
  have a2 : HasDerivWithinAt f c (Set.Iic 0) 0 :=
    h2.hasDerivWithinAt.congr (fun s hs => e2 s hs) (e2 0 le_rfl)
  have := a2.union a1
  rw [Set.Iic_union_Ici] at this
  exact this.hasDerivAt Filter.univ_mem

/-- smooth branch of psi -/
noncomputable def gP (σ : ℝ) (s : ℝ) : ℝ := σ * s / 2 - Real.log (1 + σ * s / 2)
/-- smooth branch of dpsi -/
noncomputable def gD (σ : ℝ) (s : ℝ) : ℝ := s / (2 * (2 + σ * s))

lemma hasDerivAt_gP (σ x : ℝ) (hx : 1 + σ * x / 2 ≠ 0) :
    HasDerivAt (gP σ) (σ / 2 - (σ / 2) / (1 + σ * x / 2)) x := by
  unfold gP
  have h1 : HasDerivAt (fun s : ℝ => σ * s / 2) (σ / 2) x := by
    simpa using ((hasDerivAt_id x).const_mul σ).div_const 2
  have h2 : HasDerivAt (fun s : ℝ => 1 + σ * s / 2) (σ / 2) x := h1.const_add 1
  exact h1.sub (h2.log hx)

lemma hasDerivAt_gD (σ x : ℝ) (hx : 2 + σ * x ≠ 0) :
    HasDerivAt (gD σ) (1 / (2 + σ * x) ^ 2) x := by
  unfold gD
  have h1 : HasDerivAt (fun s : ℝ => 2 * (2 + σ * s)) (2 * σ) x := by
    simpa using (((hasDerivAt_id x).const_mul σ).const_add 2).const_mul 2
  have := (hasDerivAt_id x).div h1 (by simpa using hx)
  refine this.congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

lemma psi_eq_pos {s : ℝ} (h : 0 ≤ s) : psi s = gP 1 s := by
  simp [psi, gP, abs_of_nonneg h]
lemma psi_eq_neg {s : ℝ} (h : s ≤ 0) : psi s = gP (-1) s := by
  simp [psi, gP, abs_of_nonpos h]
lemma dpsi_eq_pos {s : ℝ} (h : 0 ≤ s) : dpsi s = gD 1 s := by
  simp [dpsi, gD, abs_of_nonneg h]
lemma dpsi_eq_neg {s : ℝ} (h : s ≤ 0) : dpsi s = gD (-1) s := by
  simp [dpsi, gD, abs_of_nonpos h]

lemma hasDerivAt_psi (t : ℝ) : HasDerivAt psi (dpsi t) t := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have h := hasDerivAt_gP (-1) t (by linarith)
    have e : dpsi t = (-1) / 2 - ((-1) / 2) / (1 + (-1) * t / 2) := by
      rw [dpsi_eq_neg ht.le, gD]
      have h1 : 2 - t ≠ 0 := by linarith
      have h3 : 1 + (-1) * t / 2 = (2 - t) / 2 := by ring
      rw [h3, show 2 + -1 * t = 2 - t by ring]
      field_simp
      ring
    rw [e]
    exact h.congr_of_eventuallyEq
      ((show ∀ᶠ s in nhds t, s < 0 from Iio_mem_nhds ht).mono fun s hs => psi_eq_neg (le_of_lt hs))
  · subst ht
    have e0 : dpsi 0 = 0 := by simp [dpsi]
    have h1 := hasDerivAt_gP 1 0 (by norm_num)
    have h2 := hasDerivAt_gP (-1) 0 (by norm_num)
    norm_num at h1 h2
    rw [e0]
    exact hasDerivAt_of_pieces h1 h2 (fun s hs => psi_eq_pos hs) (fun s hs => psi_eq_neg hs)
  · have h := hasDerivAt_gP 1 t (by linarith)
    have e : dpsi t = 1 / 2 - (1 / 2) / (1 + 1 * t / 2) := by
      rw [dpsi_eq_pos ht.le, gD]
      have h1 : 2 + t ≠ 0 := by linarith
      have h3 : 1 + 1 * t / 2 = (2 + t) / 2 := by ring
      rw [h3, show 2 + 1 * t = 2 + t by ring]
      field_simp
      ring
    rw [e]
    exact h.congr_of_eventuallyEq
      ((show ∀ᶠ s in nhds t, 0 < s from Ioi_mem_nhds ht).mono fun s hs => psi_eq_pos (le_of_lt hs))

lemma hasDerivAt_dpsi (t : ℝ) : HasDerivAt dpsi (1 / (2 + |t|) ^ 2) t := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have h := hasDerivAt_gD (-1) t (by linarith)
    rw [abs_of_neg ht]
    have e : (1 : ℝ) / (2 + -t) ^ 2 = 1 / (2 + -1 * t) ^ 2 := by ring
    rw [e]
    exact h.congr_of_eventuallyEq
      ((show ∀ᶠ s in nhds t, s < 0 from Iio_mem_nhds ht).mono fun s hs => dpsi_eq_neg (le_of_lt hs))
  · subst ht
    have h1 := hasDerivAt_gD 1 0 (by norm_num)
    have h2 := hasDerivAt_gD (-1) 0 (by norm_num)
    norm_num at h1 h2
    simp only [abs_zero, add_zero]
    norm_num
    exact hasDerivAt_of_pieces h1 h2 (fun s hs => dpsi_eq_pos hs) (fun s hs => dpsi_eq_neg hs)
  · have h := hasDerivAt_gD 1 t (by linarith)
    rw [abs_of_pos ht]
    have e : (1 : ℝ) / (2 + t) ^ 2 = 1 / (2 + 1 * t) ^ 2 := by ring
    rw [e]
    exact h.congr_of_eventuallyEq
      ((show ∀ᶠ s in nhds t, 0 < s from Ioi_mem_nhds ht).mono fun s hs => dpsi_eq_pos (le_of_lt hs))

lemma dpsi_inv (y : ℝ) (hy : |y| < 1 / 2) : dpsi (4 * y / (1 - 2 * |y|)) = y := by
  have hd : 0 < 1 - 2 * |y| := by linarith
  have h2 : 2 + |4 * y / (1 - 2 * |y|)| = 2 / (1 - 2 * |y|) := by
    rw [abs_div, abs_mul, abs_of_pos hd, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    field_simp
    ring
  unfold dpsi
  rw [h2]
  field_simp
  ring

/-- strong convexity on an interval where `2 + |t| ≤ B` -/
lemma strong {a b : ℝ} {s : Set ℝ} (hs : s = Set.uIcc a b) (B : ℝ) (hB : ∀ t ∈ s, 2 + |t| ≤ B)
    (m : ℝ) (hm : m ≤ 1 / B ^ 2) : StrongConvexOn s m psi := by
  rw [strongConvexOn_iff_convex]
  have hconv : Convex ℝ s := by rw [hs]; exact Set.OrdConnected.convex Set.ordConnected_uIcc
  have dd : ∀ t, HasDerivAt (fun x : ℝ => psi x - m / 2 * ‖x‖ ^ 2) (dpsi t - m * t) t := by
    intro t
    have := (hasDerivAt_psi t).sub (((hasDerivAt_id t).pow 2).const_mul (m / 2))
    simp only [Real.norm_eq_abs, sq_abs]
    refine this.congr_deriv ?_
    simp; ring
  have hmono : MonotoneOn (fun t => dpsi t - m * t) s := by
    apply monotoneOn_of_deriv_nonneg hconv
    · exact (continuous_iff_continuousAt.2 fun t =>
        ((hasDerivAt_dpsi t).sub ((hasDerivAt_id t).const_mul m)).continuousAt).continuousOn
    · intro t _
      exact ((hasDerivAt_dpsi t).differentiableAt.sub
        ((differentiableAt_id).const_mul m)).differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have := ((hasDerivAt_dpsi t).sub ((hasDerivAt_id t).const_mul m)).deriv
      simp only [mul_one, id] at this
      show 0 ≤ deriv (dpsi - fun y => m * y) t
      rw [this]
      have hb := hB t ht'
      have hpos : 0 < 2 + |t| := by positivity
      have : 1 / B ^ 2 ≤ 1 / (2 + |t|) ^ 2 := by
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_left₀ hpos.le hb 2
      linarith
  apply MonotoneOn.convexOn_of_deriv hconv
  · exact (continuous_iff_continuousAt.2 fun t => (dd t).continuousAt).continuousOn
  · exact fun t _ => (dd t).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [(dd x).deriv, (dd y).deriv]
    exact hmono (interior_subset hx) (interior_subset hy) hxy

lemma core (zz r : ℝ) :
    15 / (8 * (2 + |zz|)) ≤ 1 - 2 * |dpsi zz + r / (8 * ((2 + |zz|) ^ 2 + r ^ 2))| := by
  have ha : 0 < 2 + |zz| := by positivity
  set a := 2 + |zz| with hadef
  have hw : 0 < a ^ 2 + r ^ 2 := by positivity
  have h1 : |r / (8 * (a ^ 2 + r ^ 2))| ≤ 1 / (16 * a) := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 8 * (a ^ 2 + r ^ 2)), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (a - |r|), sq_abs r, abs_nonneg r]
  have h2 : |dpsi zz| = |zz| / (2 * a) := by
    unfold dpsi
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * (2 + |zz|))]
  have h3 := abs_add_le (dpsi zz) (r / (8 * (a ^ 2 + r ^ 2)))
  have h4 : 2 * (|zz| / (2 * a) + 1 / (16 * a)) = 1 - 15 / (8 * a) := by
    rw [hadef]
    field_simp
    ring
  have : 2 * |dpsi zz + r / (8 * (a ^ 2 + r ^ 2))| ≤ 1 - 15 / (8 * a) := by
    rw [← h4]; rw [h2] at h3; linarith
  linarith

end L57
end Dev

theorem chk_lemma_5_7 {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (h z : Fin n → ℝ) (i : Fin n) :
    |dpsi (z i) + residual H h z i / (8 * weight H h z i)| < 1 / 2 ∧
    dpsi (coordNew H h z i) = dpsi (z i) + residual H h z i / (8 * weight H h z i) ∧
    StrongConvexOn (Set.uIcc (z i) (coordNew H h z i)) (((2 + |z i|) ^ 2)⁻¹ / 2) psi ∧
    (weight H h z i)⁻¹ / 2 ≤ ((2 + |z i|) ^ 2)⁻¹ / 2 := by
  have hw : weight H h z i = (2 + |z i|) ^ 2 + residual H h z i ^ 2 := rfl
  have hc := Dev.L57.core (z i) (residual H h z i)
  rw [← hw] at hc
  set y := dpsi (z i) + residual H h z i / (8 * weight H h z i) with hy
  set a := 2 + |z i| with hadef
  have ha : 0 < a := by positivity
  have hd : 15 / (8 * a) ≤ 1 - 2 * |y| := hc
  have hdp : 0 < 15 / (8 * a) := by positivity
  have hylt : |y| < 1 / 2 := by linarith
  have hnew : coordNew H h z i = 4 * y / (1 - 2 * |y|) := rfl
  refine ⟨hylt, ?_, ?_, ?_⟩
  · rw [hnew]; exact Dev.L57.dpsi_inv y hylt
  · set u := coordNew H h z i with hu
    have hd0 : 0 < 1 - 2 * |y| := by linarith
    have h2u : 2 + |u| = 2 / (1 - 2 * |y|) := by
      rw [hnew, abs_div, abs_mul, abs_of_pos hd0, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      field_simp
      ring
    have hu16 : 2 + |u| ≤ 16 / 15 * a := by
      rw [h2u, div_le_iff₀ hd0]
      have : 15 / (8 * a) * (16 / 15 * a) = 2 := by field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 16 / 15 * a)]
    apply Dev.L57.strong rfl (16 / 15 * a)
    · intro t ht
      have hz : (2:ℝ) + |z i| ≤ 16 / 15 * a := by rw [← hadef]; linarith
      have hab : |t| ≤ max |z i| |u| := by
        rcases Set.mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact abs_le_max_abs_abs h1 h2
        · rw [max_comm]; exact abs_le_max_abs_abs h1 h2
      rcases max_cases |z i| |u| with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at hab <;> linarith
    · have : 1 / (16 / 15 * a) ^ 2 = (225 / 256) * (a ^ 2)⁻¹ := by field_simp; norm_num
      rw [this]
      have : 0 < (a ^ 2)⁻¹ := by positivity
      linarith
  · have : (2 + |z i|) ^ 2 ≤ weight H h z i := by rw [hw]; nlinarith [sq_nonneg (residual H h z i)]
    have hp : 0 < (2 + |z i|) ^ 2 := by positivity
    have := inv_anti₀ hp this
    linarith

end MatMulTimeLP
end

theorem solution : type_of% @MatMulTimeLP.chk_lemma_5_7 := @MatMulTimeLP.chk_lemma_5_7
