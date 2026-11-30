-- Prove2me | solution 1 for ZCDPtoGDP.Sharp.lemma_17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:31:04.070768+00:00
-- url     : https://prove2.me/submissions/2fd25903-b619-421f-84a8-3558a9e4e3e2

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis
import Theorems.hex_32.hex_bb.Thm_ZCDPtoGDP_Sharp_Aux_phi_facts
import Theorems.hex_d4.hex_b8.Thm_ZCDPtoGDP_Sharp_Aux_g_facts
import Theorems.hex_a6.hex_95.Thm_ZCDPtoGDP_Sharp_Aux_C_strictAnti

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZG_L17
open ZCDPtoGDP.Sharp

noncomputable def phi (z : ℝ) : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)
noncomputable def S (u : ℝ) : ℝ := Real.sigmoid u * (1 - Real.sigmoid u)
noncomputable def G1 (u : ℝ) : ℝ := S u / phi (gFun u)
noncomputable def sF (u : ℝ) : ℝ := Real.sinh (u / 2) / Real.cosh (u / 2)
noncomputable def kap (u : ℝ) : ℝ := (u⁻¹ - (Real.sinh u)⁻¹) / 2
noncomputable def Q (u : ℝ) : ℝ := u * Real.cosh (u / 2) / Real.sinh (u / 2)
noncomputable def Mf (u : ℝ) : ℝ := Real.sqrt (Q u)
noncomputable def P (u : ℝ) : ℝ := phi (gFun u) * (sF u - kap u) - gFun u * S u
noncomputable def Lam (u : ℝ) : ℝ := P u * Mf u
noncomputable def R (u : ℝ) : ℝ := G1 u ^ 2 * Q u
noncomputable def E (u : ℝ) : ℝ :=
  1 / (4 * u ^ 2) + Real.cosh u / (2 * u * Real.sinh u) - 3 / (4 * Real.sinh u ^ 2)
noncomputable def Cf (u : ℝ) : ℝ := E u * Q u

lemma phi_pos (z : ℝ) : 0 < phi z := by unfold phi; positivity

lemma hasDerivAt_phi (z : ℝ) : HasDerivAt phi (-z * phi z) z := by
  have h1 : HasDerivAt (fun z : ℝ => -z ^ 2 / 2) (-z) z := by
    have := ((hasDerivAt_pow 2 z).neg).div_const 2
    exact this.congr_deriv (by push_cast; ring)
  have := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  exact this.congr_deriv (by unfold phi; ring)

lemma hasDerivAt_g (u : ℝ) : HasDerivAt gFun (G1 u) u :=
  ZCDPtoGDP.Sharp.Aux.g_facts.2.2.2.2.2.1 u

lemma S_pos (u : ℝ) : 0 < S u := by
  unfold S; have := Real.sigmoid_pos u; have := Real.sigmoid_lt_one u; nlinarith

lemma G1_pos (u : ℝ) : 0 < G1 u := div_pos (S_pos u) (phi_pos _)

lemma S_eq_G1 (u : ℝ) : S u = G1 u * phi (gFun u) := by
  unfold G1; field_simp [(phi_pos (gFun u)).ne']

lemma exp_sq (u : ℝ) : Real.exp u = Real.exp (u / 2) ^ 2 := by
  rw [sq, ← Real.exp_add]; ring_nf

lemma sinh_half (u : ℝ) : Real.sinh (u / 2) = (Real.exp (u/2) - (Real.exp (u/2))⁻¹) / 2 := by
  rw [Real.sinh_eq, Real.exp_neg]
lemma cosh_half (u : ℝ) : Real.cosh (u / 2) = (Real.exp (u/2) + (Real.exp (u/2))⁻¹) / 2 := by
  rw [Real.cosh_eq, Real.exp_neg]
lemma sinh_full (u : ℝ) : Real.sinh u = (Real.exp (u/2) ^ 2 - (Real.exp (u/2) ^ 2)⁻¹) / 2 := by
  rw [Real.sinh_eq, Real.exp_neg, exp_sq u]
lemma cosh_full (u : ℝ) : Real.cosh u = (Real.exp (u/2) ^ 2 + (Real.exp (u/2) ^ 2)⁻¹) / 2 := by
  rw [Real.cosh_eq, Real.exp_neg, exp_sq u]

lemma sF_eq (u : ℝ) : sF u = 2 * Real.sigmoid u - 1 := by
  unfold sF
  rw [sinh_half, cosh_half, Real.sigmoid_def, Real.exp_neg, exp_sq u]
  have hx := Real.exp_pos (u / 2)
  generalize Real.exp (u / 2) = x at *
  field_simp
  ring

lemma hasDerivAt_S (u : ℝ) : HasDerivAt S (-(sF u) * S u) u := by
  have h := Real.hasDerivAt_sigmoid u
  have := h.mul (h.const_sub 1)
  exact this.congr_deriv (by rw [sF_eq]; unfold S; ring)

lemma hasDerivAt_phig (u : ℝ) :
    HasDerivAt (fun y => phi (gFun y)) (-(gFun u) * phi (gFun u) * G1 u) u :=
  (hasDerivAt_phi (gFun u)).comp u (hasDerivAt_g u)

lemma hasDerivAt_G1 (u : ℝ) : HasDerivAt G1 (G1 u * (gFun u * G1 u - sF u)) u := by
  have := (hasDerivAt_S u).div (hasDerivAt_phig u) (phi_pos (gFun u)).ne'
  have hp := (phi_pos (gFun u)).ne'
  exact this.congr_deriv (by rw [S_eq_G1]; field_simp; ring)

lemma hasDerivAt_half_sinh (u : ℝ) :
    HasDerivAt (fun y => Real.sinh (y / 2)) (Real.cosh (u / 2) / 2) u := by
  have := (Real.hasDerivAt_sinh (u / 2)).comp u ((hasDerivAt_id u).div_const 2)
  exact this.congr_deriv (by ring)

lemma hasDerivAt_half_cosh (u : ℝ) :
    HasDerivAt (fun y => Real.cosh (y / 2)) (Real.sinh (u / 2) / 2) u := by
  have := (Real.hasDerivAt_cosh (u / 2)).comp u ((hasDerivAt_id u).div_const 2)
  exact this.congr_deriv (by ring)

lemma hasDerivAt_sF (u : ℝ) : HasDerivAt sF (1 / (2 * Real.cosh (u / 2) ^ 2)) u := by
  have := (hasDerivAt_half_sinh u).div (hasDerivAt_half_cosh u) (Real.cosh_pos _).ne'
  have hc := (Real.cosh_pos (u / 2)).ne'
  have h2 := Real.cosh_sq (u / 2)
  exact this.congr_deriv (by field_simp; nlinarith [h2])

lemma hasDerivAt_kap (u : ℝ) (hu : 0 < u) :
    HasDerivAt kap ((-(u ^ 2)⁻¹ + Real.cosh u / Real.sinh u ^ 2) / 2) u := by
  have hs : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.2 hu).ne'
  have h1 := hasDerivAt_inv hu.ne'
  have h2 := (Real.hasDerivAt_sinh u).inv hs
  have := (h1.sub h2).div_const 2
  exact this.congr_deriv (by ring)

lemma hasDerivAt_Q (u : ℝ) (hu : 0 < u) : HasDerivAt Q (2 * kap u * Q u) u := by
  have hs : Real.sinh (u / 2) ≠ 0 := (Real.sinh_pos_iff.2 (by linarith)).ne'
  have := ((hasDerivAt_id u).mul (hasDerivAt_half_cosh u)).div (hasDerivAt_half_sinh u) hs
  refine this.congr_deriv ?_
  unfold kap Q
  simp only [Pi.mul_apply, id]
  rw [sinh_half, cosh_half, sinh_full]
  have hx : 1 < Real.exp (u / 2) := Real.one_lt_exp_iff.2 (by linarith)
  generalize Real.exp (u / 2) = x at *
  have hx0 : x ≠ 0 := by positivity
  have hx1 : x ^ 2 - 1 ≠ 0 := by nlinarith
  have hx2 : x ^ 4 - 1 ≠ 0 := by
    have : x ^ 4 - 1 = (x ^ 2 - 1) * (x ^ 2 + 1) := by ring
    rw [this]; exact mul_ne_zero hx1 (by positivity)
  field_simp
  ring

lemma Q_pos (u : ℝ) (hu : 0 < u) : 0 < Q u := by
  unfold Q
  have := Real.sinh_pos_iff.2 (show 0 < u / 2 by linarith)
  have := Real.cosh_pos (u / 2)
  positivity

lemma Mf_pos (u : ℝ) (hu : 0 < u) : 0 < Mf u := Real.sqrt_pos.2 (Q_pos u hu)

lemma Mf_sq (u : ℝ) (hu : 0 < u) : Mf u ^ 2 = Q u := Real.sq_sqrt (Q_pos u hu).le

lemma hasDerivAt_Mf (u : ℝ) (hu : 0 < u) : HasDerivAt Mf (kap u * Mf u) u := by
  have := (hasDerivAt_Q u hu).sqrt (Q_pos u hu).ne'
  refine this.congr_deriv ?_
  have h1 := Mf_pos u hu
  have h2 := Mf_sq u hu
  unfold Mf at h1 h2 ⊢
  rw [div_eq_iff (by positivity)]
  linear_combination (-2 * kap u) * h2

lemma E_eq (u : ℝ) (hu : 0 < u) : E u = 1 / (2 * Real.cosh (u / 2) ^ 2) -
    (-(u ^ 2)⁻¹ + Real.cosh u / Real.sinh u ^ 2) / 2 + kap u * (sF u - kap u) := by
  unfold E kap sF
  rw [sinh_half, cosh_half, sinh_full, cosh_full]
  have hx : 1 < Real.exp (u / 2) := Real.one_lt_exp_iff.2 (by linarith)
  generalize Real.exp (u / 2) = x at *
  have hu0 : u ≠ 0 := hu.ne'
  have hx0 : x ≠ 0 := by positivity
  have hx1 : x ^ 2 - 1 ≠ 0 := by nlinarith
  have hx3 : x ^ 2 + 1 ≠ 0 := by positivity
  have hx2 : x ^ 4 - 1 ≠ 0 := by
    have : x ^ 4 - 1 = (x ^ 2 - 1) * (x ^ 2 + 1) := by ring
    rw [this]; exact mul_ne_zero hx1 hx3
  field_simp
  ring

lemma hasDerivAt_Lam (u : ℝ) (hu : 0 < u) :
    HasDerivAt Lam (Mf u * phi (gFun u) * (E u - G1 u ^ 2)) u := by
  have hP := ((hasDerivAt_phig u).mul ((hasDerivAt_sF u).sub (hasDerivAt_kap u hu))).sub
    ((hasDerivAt_g u).mul (hasDerivAt_S u))
  have := hP.mul (hasDerivAt_Mf u hu)
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply]
  rw [E_eq u hu, S_eq_G1]
  ring

lemma hasDerivAt_R (u : ℝ) (hu : 0 < u) :
    HasDerivAt R (-2 * R u * (sF u - kap u - gFun u * G1 u)) u := by
  have := ((hasDerivAt_G1 u).pow 2).mul (hasDerivAt_Q u hu)
  refine this.congr_deriv ?_
  simp only [Pi.pow_apply]
  unfold R
  ring

lemma Lam_eq (u : ℝ) : Lam u = phi (gFun u) * (sF u - kap u - gFun u * G1 u) * Mf u := by
  unfold Lam P; rw [S_eq_G1]; ring

lemma Cf_sub_R (u : ℝ) : Cf u - R u = (E u - G1 u ^ 2) * Q u := by
  unfold Cf R; ring

lemma hasDerivAt_Lam' (u : ℝ) (hu : 0 < u) :
    HasDerivAt Lam (Mf u * phi (gFun u) / Q u * (Cf u - R u)) u := by
  refine (hasDerivAt_Lam u hu).congr_deriv ?_
  rw [Cf_sub_R]; have := (Q_pos u hu).ne'; field_simp

/-- abstract first-order minimum argument -/
lemma abstract_nonneg (L Rr C K D : ℝ → ℝ)
    (hL : ∀ u, 0 < u → HasDerivAt L (K u * (C u - Rr u)) u) (hK : ∀ u, 0 < u → 0 < K u)
    (hR : ∀ u, 0 < u → HasDerivAt Rr (D u) u) (hD : ∀ u, 0 < u → L u < 0 → 0 < D u)
    (hC : StrictAntiOn C (Set.Ioi 0))
    (h0 : ∀ u0, 0 < u0 → L u0 < 0 → ∃ e, 0 < e ∧ e < u0 ∧ L u0 < L e)
    (hinf : ∀ u0, 0 < u0 → L u0 < 0 → ∃ T, u0 < T ∧ L u0 < L T) :
    ∀ u, 0 < u → 0 ≤ L u := by
  intro u0 hu0
  by_contra hneg
  push Not at hneg
  obtain ⟨e, he0, heu, hLe⟩ := h0 u0 hu0 hneg
  obtain ⟨T, hTu, hLT⟩ := hinf u0 hu0 hneg
  have hcont : ContinuousOn L (Set.Icc e T) := fun x hx =>
    (hL x (by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨v, hv, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 (by linarith)) hcont
  have hLv : L v ≤ L u0 := hmin ⟨heu.le, hTu.le⟩
  have hve : e < v := lt_of_le_of_ne hv.1 (fun h => by rw [← h] at hLv; linarith)
  have hvT : v < T := lt_of_le_of_ne hv.2 (fun h => by rw [h] at hLv; linarith)
  have hv0 : 0 < v := by linarith
  have hLv0 : L v < 0 := by linarith
  have hloc : IsLocalMin L v := hmin.isLocalMin (Icc_mem_nhds hve hvT)
  have hd0 := hloc.hasDerivAt_eq_zero (hL v hv0)
  have hCR : C v = Rr v := by
    rcases mul_eq_zero.1 hd0 with h | h
    · exact absurd h (hK v hv0).ne'
    · linarith
  have hev : ∀ᶠ x in 𝓝 v, L x < 0 := (hL v hv0).continuousAt.eventually (gt_mem_nhds hLv0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set w := v + min (δ / 2) (T - v) with hw
  have hmin1 : 0 < min (δ / 2) (T - v) := lt_min (by linarith) (by linarith)
  have hmin2 : min (δ / 2) (T - v) ≤ δ / 2 := min_le_left _ _
  have hmin3 : min (δ / 2) (T - v) ≤ T - v := min_le_right _ _
  have hvw : v < w := by linarith
  have hwT : w ≤ T := by linarith
  have hneg' : ∀ x ∈ Set.Icc v w, L x < 0 := by
    intro x hx
    apply hball
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have hRmono : MonotoneOn Rr (Set.Icc v w) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc v w)
    · exact fun x hx => (hR x (by linarith [hx.1])).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun x hx => (hR x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      rw [(hR x hx0).deriv]
      exact (hD x hx0 (hneg' x ⟨hx.1.le, hx.2.le⟩)).le
  have hLanti : StrictAntiOn L (Set.Icc v w) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc v w)
    · exact fun x hx => (hL x (by linarith [hx.1])).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      rw [(hL x hx0).deriv]
      have h1 : C x < C v := hC (Set.mem_Ioi.2 hv0) (Set.mem_Ioi.2 hx0) hx.1
      have h2 : Rr v ≤ Rr x := hRmono ⟨le_refl v, hvw.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1.le
      exact mul_neg_of_pos_of_neg (hK x hx0) (by linarith)
  have h1 : L w < L v := hLanti ⟨le_refl v, hvw.le⟩ ⟨hvw.le, le_refl w⟩ hvw
  have h2 : L v ≤ L w := hmin ⟨by linarith, hwT⟩
  linarith

lemma sinh_le_mul_cosh (u : ℝ) (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  have hmono : MonotoneOn (fun y => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
    have hd : ∀ y, HasDerivAt (fun y => y * Real.cosh y - Real.sinh y) (y * Real.sinh y) y := by
      intro y
      have := ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)
      exact this.congr_deriv (by simp)
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]; intro x hx; rw [(hd x).deriv]
      have : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx
      exact mul_nonneg (le_of_lt hx) this.le
  have := hmono (Set.mem_Ici.2 (le_refl 0)) (Set.mem_Ici.2 hu) hu
  simp at this; linarith

lemma sF_pos (u : ℝ) (hu : 0 < u) : 0 < sF u := by
  unfold sF
  exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)

lemma two_sF_sub_kap (u : ℝ) (hu : 0 < u) :
    2 * (sF u - kap u) = sF u + (Real.cosh u / Real.sinh u - u⁻¹) := by
  unfold sF kap
  rw [sinh_half, cosh_half, sinh_full, cosh_full]
  have hx : 1 < Real.exp (u / 2) := Real.one_lt_exp_iff.2 (by linarith)
  generalize Real.exp (u / 2) = x at *
  have hu0 : u ≠ 0 := hu.ne'
  have hx0 : x ≠ 0 := by positivity
  have hx1 : x ^ 2 - 1 ≠ 0 := by nlinarith
  have hx3 : x ^ 2 + 1 ≠ 0 := by positivity
  have hx2 : x ^ 4 - 1 ≠ 0 := by
    have : x ^ 4 - 1 = (x ^ 2 - 1) * (x ^ 2 + 1) := by ring
    rw [this]; exact mul_ne_zero hx1 hx3
  field_simp
  ring

lemma sF_sub_kap_nonneg (u : ℝ) (hu : 0 < u) : 0 ≤ sF u - kap u := by
  have h1 := two_sF_sub_kap u hu
  have h2 := sF_pos u hu
  have hs : 0 < Real.sinh u := Real.sinh_pos_iff.2 hu
  have h3 : u⁻¹ ≤ Real.cosh u / Real.sinh u := by
    rw [inv_eq_one_div, div_le_div_iff₀ hu hs]
    linarith [sinh_le_mul_cosh u hu.le]
  linarith

lemma Lam_lower (u : ℝ) (hu : 0 < u) : -(gFun u * S u * Mf u) ≤ Lam u := by
  unfold Lam P
  have h1 := mul_nonneg (phi_pos (gFun u)).le (sF_sub_kap_nonneg u hu)
  have h2 := Mf_pos u hu
  nlinarith

lemma S_le_quarter (u : ℝ) : S u ≤ 1 / 4 := by
  unfold S; nlinarith [sq_nonneg (Real.sigmoid u - 1 / 2)]

lemma g_nonneg (u : ℝ) (hu : 0 ≤ u) : 0 ≤ gFun u := by
  have h0 := ZCDPtoGDP.Sharp.Aux.g_facts.1
  have hm := ZCDPtoGDP.Sharp.Aux.g_facts.2.2.1
  rw [← h0]; exact hm.monotone hu

lemma cosh_half_le_two (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) : Real.cosh (u / 2) ≤ 2 := by
  rw [Real.cosh_eq]
  have h1 : Real.exp (u / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-(u / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 := Real.exp_one_lt_d9
  linarith

lemma Q_le_four (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) : Q u ≤ 4 := by
  unfold Q
  have ha : u / 2 ≤ Real.sinh (u / 2) := Real.self_le_sinh_iff.2 (by linarith)
  have hb := cosh_half_le_two u hu.le hu1
  have hs : 0 < Real.sinh (u / 2) := by linarith
  rw [div_le_iff₀ hs]
  nlinarith

lemma Mf_le_two (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) : Mf u ≤ 2 := by
  unfold Mf
  calc Real.sqrt (Q u) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith [Q_le_four u hu hu1])
    _ = 2 := Real.sqrt_sq (by norm_num)

lemma near_zero (u0 : ℝ) (hu0 : 0 < u0) (hL : Lam u0 < 0) :
    ∃ e, 0 < e ∧ e < u0 ∧ Lam u0 < Lam e := by
  have hc : Continuous gFun := ZCDPtoGDP.Sharp.Aux.g_facts.2.2.2.1
  have h0 : gFun 0 = 0 := ZCDPtoGDP.Sharp.Aux.g_facts.1
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), gFun x < -Lam u0 :=
    hc.continuousAt.eventually (gt_mem_nhds (by rw [h0]; linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set e := min (u0 / 2) (min (1 / 2) (δ / 2)) with he
  have he1 : e ≤ u0 / 2 := min_le_left _ _
  have he2 : e ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have he3 : e ≤ δ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have he0 : 0 < e := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  refine ⟨e, he0, by linarith, ?_⟩
  have hg : gFun e < -Lam u0 := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos he0]; linarith)
  have hg0 := g_nonneg e he0.le
  have hS := S_le_quarter e
  have hS0 := (S_pos e).le
  have hM := Mf_le_two e he0 (by linarith)
  have hM0 := (Mf_pos e he0).le
  have hlow := Lam_lower e he0
  have : gFun e * S e * Mf e ≤ gFun e * (1 / 4) * 2 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hS hg0) hM hM0 (by positivity)
  linarith

lemma g_sq_le (u : ℝ) (hu : 0 ≤ u) : gFun u ^ 2 ≤ 2 * u + 2 := by
  have hch := ZCDPtoGDP.Sharp.Aux.phi_facts.2.2.2.2.2.2.2.2.2.2 (gFun u) (g_nonneg u hu)
  rw [ZCDPtoGDP.Sharp.Aux.g_facts.2.2.2.2.1 u, ← Real.sigmoid_neg, Real.sigmoid_def, neg_neg] at hch
  have he1 : Real.exp (-u - 1) ≤ (1 + Real.exp u)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos _) (by positivity), ← Real.exp_neg]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : Real.exp (-(-u - 1)) = Real.exp u * Real.exp 1 := by
      rw [← Real.exp_add]; ring_nf
    rw [h3]
    have h4 : 1 ≤ Real.exp u := Real.one_le_exp hu
    nlinarith
  have := Real.exp_le_exp.1 (le_trans he1 hch)
  linarith

lemma S_le_exp (u : ℝ) : S u ≤ Real.exp (-u) := by
  unfold S
  rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg u]
  have h1 := Real.sigmoid_pos u
  have h2 := Real.sigmoid_le_one u
  have h3 := Real.exp_pos (-u)
  have : Real.sigmoid u * (Real.sigmoid u * Real.exp (-u)) ≤ 1 * (1 * Real.exp (-u)) := by
    apply mul_le_mul h2 (mul_le_mul_of_nonneg_right h2 h3.le) (by positivity) (by norm_num)
  linarith

lemma Q_le_three (u : ℝ) (hu : 1 ≤ u) : Q u ≤ 3 * u := by
  unfold Q
  have ha : u / 2 ≤ Real.sinh (u / 2) := Real.self_le_sinh_iff.2 (by linarith)
  have hb := Real.cosh_pos (u / 2)
  have hsq := Real.cosh_sq (u / 2)
  have hs : 0 < Real.sinh (u / 2) := by linarith
  have hb3 : Real.cosh (u / 2) ≤ 3 * Real.sinh (u / 2) := by nlinarith
  rw [div_le_iff₀ hs]
  nlinarith

lemma at_infinity (u0 : ℝ) (hu0 : 0 < u0) (hL : Lam u0 < 0) :
    ∃ T, u0 < T ∧ Lam u0 < Lam T := by
  have hlim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have hpos : 0 < Lam u0 ^ 2 / 12 := by nlinarith
  have hev := (hlim.eventually (gt_mem_nhds hpos)).and (eventually_ge_atTop (u0 + 1))
  obtain ⟨T, hT1, hT2⟩ := hev.exists
  have hT0 : 1 ≤ T := by linarith
  refine ⟨T, by linarith, ?_⟩
  have hg0 := g_nonneg T (by linarith)
  have hg2 := g_sq_le T (by linarith)
  have hS := S_le_exp T
  have hS0 := (S_pos T).le
  have hQ := Q_le_three T hT0
  have hM2 := Mf_sq T (by linarith)
  have hM0 := (Mf_pos T (by linarith)).le
  have he1 : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he0 := Real.exp_pos (-T)
  set x := gFun T * S T * Mf T with hx
  have hx0 : 0 ≤ x := by positivity
  have hS2 : S T ^ 2 ≤ Real.exp (-T) := by nlinarith
  have hxsq : x ^ 2 ≤ 12 * (T ^ 2 * Real.exp (-T)) := by
    have : x ^ 2 = gFun T ^ 2 * S T ^ 2 * Q T := by rw [hx, ← hM2]; ring
    rw [this]
    have h1 : gFun T ^ 2 * S T ^ 2 ≤ (2 * T + 2) * Real.exp (-T) :=
      mul_le_mul hg2 hS2 (by positivity) (by linarith)
    calc gFun T ^ 2 * S T ^ 2 * Q T ≤ (2 * T + 2) * Real.exp (-T) * (3 * T) :=
          mul_le_mul h1 hQ (Q_pos T (by linarith)).le (by positivity)
      _ ≤ 12 * (T ^ 2 * Real.exp (-T)) := by
          have h6 : (2 * T + 2) * (3 * T) ≤ 12 * T ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right h6 he0.le]
  have hlow := Lam_lower T (by linarith)
  have hx2 : x ^ 2 < Lam u0 ^ 2 := by linarith
  nlinarith

theorem Lam_nonneg : ∀ u, 0 < u → 0 ≤ Lam u := by
  refine abstract_nonneg Lam R Cf (fun u => Mf u * phi (gFun u) / Q u)
    (fun u => -2 * R u * (sF u - kap u - gFun u * G1 u)) hasDerivAt_Lam' ?_ hasDerivAt_R ?_
    ZCDPtoGDP.Sharp.Aux.C_strictAnti near_zero at_infinity
  · intro u hu
    have := Mf_pos u hu; have := phi_pos (gFun u); have := Q_pos u hu
    positivity
  · intro u hu hL
    rw [Lam_eq] at hL
    have h1 := Mf_pos u hu; have h2 := phi_pos (gFun u)
    have hR : 0 < R u := by unfold R; have := G1_pos u; have := Q_pos u hu; positivity
    have hN : sF u - kap u - gFun u * G1 u < 0 := by
      by_contra h; push Not at h
      have : 0 ≤ phi (gFun u) * (sF u - kap u - gFun u * G1 u) * Mf u := by positivity
      linarith
    nlinarith

theorem R_anti : AntitoneOn R (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun x hx => (hasDerivAt_R x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun x hx => (hasDerivAt_R x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro u hu
    rw [(hasDerivAt_R u hu).deriv]
    have hL := Lam_nonneg u hu
    rw [Lam_eq] at hL
    have h1 := Mf_pos u hu; have h2 := phi_pos (gFun u)
    have hR : 0 < R u := by unfold R; have := G1_pos u; have := Q_pos u hu; positivity
    have hN : 0 ≤ sF u - kap u - gFun u * G1 u := by
      by_contra h; push Not at h
      have : phi (gFun u) * (sF u - kap u - gFun u * G1 u) * Mf u < 0 := by
        have := mul_neg_of_pos_of_neg h2 h
        exact mul_neg_of_neg_of_pos this h1
      linarith
    nlinarith

lemma deriv_g (u : ℝ) : deriv gFun u = G1 u := (hasDerivAt_g u).deriv

lemma wFun_of_ne (u : ℝ) (hu : u ≠ 0) : wFun u = Real.sqrt (Real.tanh (u / 2) / u) := by
  simp [wFun, hu]

lemma tanh_div (u : ℝ) : Real.tanh (u / 2) / u = sF u / u := by
  rw [Real.tanh_eq_sinh_div_cosh]; rfl

lemma r_eq_sqrt (u : ℝ) (hu : 0 < u) : deriv gFun u / wFun u = Real.sqrt (R u) := by
  rw [deriv_g, wFun_of_ne u hu.ne', tanh_div]
  unfold R
  have hG := G1_pos u
  have hQ := Q_pos u hu
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hG.le]
  have hTQ : sF u / u * Q u = 1 := by
    unfold sF Q
    have hs : Real.sinh (u / 2) ≠ 0 := (Real.sinh_pos_iff.2 (by linarith)).ne'
    have hc := (Real.cosh_pos (u / 2)).ne'
    field_simp
  have h1 : Real.sqrt (sF u / u) * Real.sqrt (Q u) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg (sF_pos u hu).le hu.le), hTQ, Real.sqrt_one]
  have h2 : 0 < Real.sqrt (sF u / u) := Real.sqrt_pos.2 (div_pos (sF_pos u hu) hu)
  field_simp
  linarith

lemma r_anti_pos : AntitoneOn (fun u => deriv gFun u / wFun u) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only
  rw [r_eq_sqrt a ha, r_eq_sqrt b hb]
  exact Real.sqrt_le_sqrt (R_anti ha hb hab)

lemma tendsto_r0 : Tendsto (fun u => deriv gFun u / wFun u) (𝓝[>] 0)
    (𝓝 (deriv gFun 0 / wFun 0)) := by
  have hs := (hasDerivAt_sF 0)
  rw [hasDerivAt_iff_tendsto_slope] at hs
  have hs' : Tendsto (fun u => sF u / u) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have h0 : sF 0 = 0 := by simp [sF]
    have := hs.mono_left (nhdsWithin_mono _ (fun x (hx : (0:ℝ) < x) => (ne_of_gt hx)))
    simp only [Real.cosh_zero, zero_div] at this
    refine (this.congr' ?_).trans (by norm_num)
    exact eventually_nhdsWithin_of_forall fun u _ => by
      rw [slope_def_field, h0]; simp
  have hsq := (Real.continuous_sqrt.tendsto _).comp hs'
  have hG : Tendsto G1 (𝓝[>] 0) (𝓝 (G1 0)) :=
    (hasDerivAt_G1 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hne : Real.sqrt (1 / 2) ≠ 0 := by positivity
  have := hG.div hsq hne
  have hw0 : wFun 0 = Real.sqrt (1 / 2) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    simp [wFun]
  rw [deriv_g, hw0]
  refine this.congr' ?_
  exact eventually_nhdsWithin_of_forall fun u (hu : (0:ℝ) < u) => by
    show G1 u / Real.sqrt (sF u / u) = deriv gFun u / wFun u
    rw [deriv_g, wFun_of_ne u hu.ne', tanh_div]

lemma r_anti : AntitoneOn (fun u => deriv gFun u / wFun u) (Set.Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (Set.mem_Ici.1 ha) with h | h
  · subst h
    rcases eq_or_lt_of_le (Set.mem_Ici.1 hb) with h' | h'
    · subst h'; exact le_refl _
    · apply ge_of_tendsto tendsto_r0
      filter_upwards [Ioo_mem_nhdsGT h'] with e he
      exact r_anti_pos (Set.mem_Ioi.2 he.1) (Set.mem_Ioi.2 h') he.2.le
  · exact r_anti_pos (Set.mem_Ioi.2 h) (Set.mem_Ioi.2 (lt_of_lt_of_le h hab)) hab

lemma phi_neg (z : ℝ) : phi (-z) = phi z := by unfold phi; ring_nf

lemma G1_neg (x : ℝ) : G1 (-x) = G1 x := by
  unfold G1 S
  rw [ZCDPtoGDP.Sharp.Aux.g_facts.2.1 x, phi_neg, Real.sigmoid_neg]
  ring_nf

lemma wFun_neg (x : ℝ) : wFun (-x) = wFun x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [wFun_of_ne x hx, wFun_of_ne (-x) (neg_ne_zero.2 hx), neg_div, Real.tanh_neg,
      neg_div_neg_eq]

lemma wFun_pos (x : ℝ) : 0 < wFun x := by
  have hpos : ∀ u : ℝ, 0 < u → 0 < wFun u := fun u hu => by
    rw [wFun_of_ne u hu.ne', tanh_div]
    exact Real.sqrt_pos.2 (div_pos (sF_pos u hu) hu)
  rcases lt_trichotomy x 0 with h | h | h
  · rw [← wFun_neg]; exact hpos _ (by linarith)
  · subst h; simp [wFun]
  · exact hpos x h

lemma r_abs (x : ℝ) : deriv gFun |x| / wFun |x| = deriv gFun x / wFun x := by
  rcases abs_choice x with h | h <;> rw [h]
  rw [deriv_g, deriv_g, G1_neg, wFun_neg]

end ZG_L17

open ZCDPtoGDP.Sharp

theorem solution :
    (∀ u : ℝ, DifferentiableAt ℝ gFun u) ∧
    AntitoneOn (fun u => deriv gFun u / wFun u) (Set.Ici 0) ∧
    ∀ x y : ℝ, |x| < y → deriv gFun y / deriv gFun x ≤ wFun y / wFun x := by
  refine ⟨fun u => (ZG_L17.hasDerivAt_g u).differentiableAt, ZG_L17.r_anti, ?_⟩
  intro x y hxy
  have hy : 0 ≤ y := le_trans (abs_nonneg x) hxy.le
  have h := ZG_L17.r_anti (Set.mem_Ici.2 (abs_nonneg x)) (Set.mem_Ici.2 hy) hxy.le
  simp only at h
  rw [ZG_L17.r_abs] at h
  rw [ZG_L17.deriv_g, ZG_L17.deriv_g] at h ⊢
  have h1 := ZG_L17.G1_pos x; have h2 := ZG_L17.G1_pos y
  have h3 := ZG_L17.wFun_pos x; have h4 := ZG_L17.wFun_pos y
  rw [div_le_div_iff₀ h4 h3] at h
  rw [div_le_div_iff₀ h1 h3]
  linarith
