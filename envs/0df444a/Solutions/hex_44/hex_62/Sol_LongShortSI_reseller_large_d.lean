-- Prove2me | solution 1 for LongShortSI.reseller_large_d
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T20:36:49.439156+00:00
-- url     : https://prove2.me/submissions/1882ec88-3f17-4afc-a859-78eedf2a9a52

import Mathlib
import Definitions.hex_26.hex_77.Def_LongShortSI_Model
import Definitions.hex_ec.hex_97.Def_LongShortSI_ClosedForms
import Theorems.hex_c3.hex_e1.Thm_LongShortSI_ssi_threshold

open scoped NNReal
open Filter Topology
open LongShortSI

namespace LongShortSI.ResellerAux

def AX (d : ℝ) : ℝ :=
  2736 - d * (2664 - d * (432 + d * (372 - d * (171 - d * (9 + 2 * (5 - d) * d)))))

def BX (d : ℝ) : ℝ :=
  2124 - d * (1260 + d * (189 - d * (150 + 9 * d - 2 * d ^ 3)))

def CX (d : ℝ) : ℝ :=
  2790 - d * (1512 + d * (153 - d * (198 - d * (21 + 2 * (4 - d) * d))))

def mb (d : ℝ) : ℝ := 30 - d * (9 + d * (3 - d))
def nb (d : ℝ) : ℝ := 30 - d * (9 + d)

def dgNum (d : ℝ) : ℝ := AX d * nb d - BX d * mb d

lemma D_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < D d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : D d = 102 * (1 - d) ^ 4 + 327 * d * (1 - d) ^ 3 + 378 * d ^ 2 * (1 - d) ^ 2 +
      191 * d ^ 3 * (1 - d) + 36 * d ^ 4 := by unfold D; ring
  rw [hB]; positivity

lemma AX_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < AX d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : AX d = 2736 * (1 - d) ^ 7 + 16488 * d * (1 - d) ^ 6 + 41904 * d ^ 2 * (1 - d) ^ 5 +
      58332 * d ^ 3 * (1 - d) ^ 4 + 48117 * d ^ 4 * (1 - d) ^ 3 + 23544 * d ^ 5 * (1 - d) ^ 2 +
      6331 * d ^ 6 * (1 - d) + 722 * d ^ 7 := by unfold AX; ring
  rw [hB]; positivity

lemma mb_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < mb d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : mb d = 30 * (1 - d) ^ 3 + 81 * d * (1 - d) ^ 2 + 69 * d ^ 2 * (1 - d) +
      19 * d ^ 3 := by unfold mb; ring
  rw [hB]; positivity

lemma dgNum_neg {d : ℝ} (hd0 : 3 / 4 < d) (hd1 : d < 1) : dgNum d < 0 := by
  set u := 4 * d - 3
  set v := 4 * (1 - d)
  have hu : 0 < u := by simp only [u]; linarith
  have hv : 0 < v := by simp only [v]; linarith
  have hB : -262144 * dgNum d =
      93356172 * v ^ 9 + 1320376680 * u * v ^ 8 + 6945151392 * u ^ 2 * v ^ 7 +
      19531099584 * u ^ 3 * v ^ 6 + 33515479296 * u ^ 4 * v ^ 5 + 37027292160 * u ^ 5 * v ^ 4 +
      26595274752 * u ^ 6 * v ^ 3 + 12048826368 * u ^ 7 * v ^ 2 + 3136946176 * u ^ 8 * v +
      358612992 * u ^ 9 := by
    simp only [u, v, dgNum, AX, BX, nb, mb]; ring
  have hpos : 0 < -262144 * dgNum d := by rw [hB]; positivity
  linarith

lemma g_eq_quad (a d h : ℝ) :
    piSSI a d h - piLL a d =
      ((2 - d) ^ 2 * AX d * h ^ 2 - 2 * a * (1 - d) * BX d * h + 2 * a ^ 2 * (1 - d) * CX d) /
        (2 * (1 - d) * (1 + d) * D d ^ 2) - piLL a d := by
  unfold piSSI Xc AX BX CX; ring

lemma convex_g (a d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    ConvexOn ℝ Set.univ (fun h => piSSI a d h - piLL a d) := by
  have hD := D_pos hd0 hd1
  have hAX := AX_pos hd0 hd1
  have h1m : 0 < 1 - d := by linarith
  have h1p : 0 < 1 + d := by linarith
  have h2m : 0 < 2 - d := by linarith
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv => ?_⟩
  simp only [smul_eq_mul]
  rw [g_eq_quad a d _, g_eq_quad a d _, g_eq_quad a d _]
  have hv' : v = 1 - u := by linarith
  have hdiff : u * (((2 - d) ^ 2 * AX d * x ^ 2 - 2 * a * (1 - d) * BX d * x +
        2 * a ^ 2 * (1 - d) * CX d) / (2 * (1 - d) * (1 + d) * D d ^ 2) - piLL a d) +
      v * (((2 - d) ^ 2 * AX d * y ^ 2 - 2 * a * (1 - d) * BX d * y +
        2 * a ^ 2 * (1 - d) * CX d) / (2 * (1 - d) * (1 + d) * D d ^ 2) - piLL a d) -
      (((2 - d) ^ 2 * AX d * (u * x + v * y) ^ 2 - 2 * a * (1 - d) * BX d * (u * x + v * y) +
        2 * a ^ 2 * (1 - d) * CX d) / (2 * (1 - d) * (1 + d) * D d ^ 2) - piLL a d) =
      (2 - d) ^ 2 * AX d * u * v * (x - y) ^ 2 / (2 * (1 - d) * (1 + d) * D d ^ 2) := by
    rw [hv']; ring
  have hnn : 0 ≤ (2 - d) ^ 2 * AX d * u * v * (x - y) ^ 2 / (2 * (1 - d) * (1 + d) * D d ^ 2) := by
    positivity
  linarith

lemma hasDerivAt_g (a d h : ℝ) :
    HasDerivAt (fun x => piSSI a d x - piLL a d)
      (((2 - d) ^ 2 * AX d * h - a * (1 - d) * BX d) / ((1 - d) * (1 + d) * D d ^ 2)) h := by
  have heq : (fun x => piSSI a d x - piLL a d) =
      (fun x => ((2 - d) ^ 2 * AX d * x ^ 2 - 2 * a * (1 - d) * BX d * x +
        2 * a ^ 2 * (1 - d) * CX d) / (2 * (1 - d) * (1 + d) * D d ^ 2) - piLL a d) :=
    funext (fun x => g_eq_quad a d x)
  rw [heq]
  have h1 := (((hasDerivAt_pow 2 h).const_mul ((2 - d) ^ 2 * AX d)).sub
    ((hasDerivAt_id h).const_mul (2 * a * (1 - d) * BX d))).add
    (hasDerivAt_const h (2 * a ^ 2 * (1 - d) * CX d))
  exact ((h1.div_const (2 * (1 - d) * (1 + d) * D d ^ 2)).sub_const (piLL a d)).congr_deriv (by
    rw [show (2 : ℝ) * (1 - d) * (1 + d) * D d ^ 2 = 2 * ((1 - d) * (1 + d) * D d ^ 2) by ring,
      div_mul_eq_div_div]; ring)

lemma deriv_g_at_hbarSS (a d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    deriv (fun h => piSSI a d h - piLL a d) (hbarSS a d) =
      a * dgNum d / ((1 + d) * D d ^ 2 * mb d) := by
  rw [(hasDerivAt_g a d (hbarSS a d)).deriv]
  have h1m : 1 - d ≠ 0 := by linarith
  have h1p : 1 + d ≠ 0 := by linarith
  have h2m : 2 - d ≠ 0 := by linarith
  have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
  have hmb : mb d ≠ 0 := (mb_pos hd0 hd1).ne'
  unfold hbarSS dgNum
  have hnb : (30 - d * (9 + d)) = nb d := rfl
  have hmb' : (30 - d * (9 + d * (3 - d))) = mb d := rfl
  rw [hnb, hmb']
  field_simp

lemma g_at_hbarSS_pos {a d : ℝ} (ha : 0 < a) (hdpos : 0 < d) (hd1 : d < 1) :
    0 < piSSI a d (hbarSS a d) - piLL a d := by
  have h1m : 0 < 1 - d := by linarith
  have h1p : 0 < 1 + d := by linarith
  have h2m : 0 < 2 - d := by linarith
  have hD : 0 < D d := D_pos hdpos.le hd1
  have hmb : 0 < mb d := mb_pos hdpos.le hd1
  have hid : piSSI a d (hbarSS a d) - piLL a d =
      a ^ 2 * d ^ 2 * (1 - d) *
        (60 * (1 - d) ^ 3 + 162 * d * (1 - d) ^ 2 + 139 * d ^ 2 * (1 - d) + 38 * d ^ 3) /
        (2 * (1 + d) * (2 - d) ^ 2 * mb d ^ 2) := by
    have h1mne : 1 - d ≠ 0 := h1m.ne'
    have h1pne : 1 + d ≠ 0 := h1p.ne'
    have h2mne : 2 - d ≠ 0 := h2m.ne'
    have hDne : D d ≠ 0 := hD.ne'
    have hmbne : mb d ≠ 0 := hmb.ne'
    unfold piSSI Xc piLL hbarSS
    have hmb' : (30 - d * (9 + d * (3 - d))) = mb d := rfl
    rw [hmb']
    field_simp
    unfold D mb; ring
  rw [hid]
  positivity

lemma tendsto_deriv_g_hbarSS (a : ℝ) :
    Tendsto (fun d => deriv (fun h => piSSI a d h - piLL a d) (hbarSS a d)) (𝓝[<] 1)
      (𝓝 (-a / 36)) := by
  have hlim : Tendsto (fun d : ℝ => a * dgNum d / ((1 + d) * D d ^ 2 * mb d)) (𝓝 1)
      (𝓝 (-a / 36)) := by
    have hval : a * dgNum 1 / ((1 + 1) * D 1 ^ 2 * mb 1) = -a / 36 := by
      unfold dgNum AX BX nb mb D; ring
    rw [← hval]
    have hden_ne : (1 + (1 : ℝ)) * D 1 ^ 2 * mb 1 ≠ 0 := by unfold D mb; norm_num
    have hcont : ContinuousAt (fun d : ℝ => a * dgNum d / ((1 + d) * D d ^ 2 * mb d)) 1 := by
      unfold dgNum AX BX nb mb D
      exact ContinuousAt.div (by fun_prop) (by fun_prop) hden_ne
    exact hcont.tendsto
  have hlim_left : Tendsto (fun d : ℝ => a * dgNum d / ((1 + d) * D d ^ 2 * mb d)) (𝓝[<] 1)
      (𝓝 (-a / 36)) :=
    hlim.mono_left nhdsWithin_le_nhds
  refine hlim_left.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with d hd
  exact (deriv_g_at_hbarSS a d hd.1.le hd.2).symm

end LongShortSI.ResellerAux

theorem solution :
    ∃ d2 : ℝ, 0 < d2 ∧ d2 < 1 ∧ ∀ a : ℝ, 0 < a →
      (∀ d, 0 ≤ d → d < 1 →
        ConvexOn ℝ Set.univ (fun h => piSSI a d h - piLL a d) ∧ hSSI a d ≤ hbarSS a d) ∧
      Tendsto (fun d => deriv (fun h => piSSI a d h - piLL a d) (hbarSS a d)) (𝓝[<] 1)
        (𝓝 (-a / 36)) ∧
      (∀ d, d2 < d → d < 1 → ∀ h, 0 ≤ h → h < hSSI a d → piLL a d < piSSI a d h) := by
  open LongShortSI.ResellerAux in
  refine ⟨3 / 4, by norm_num, by norm_num, fun a ha => ⟨?_, tendsto_deriv_g_hbarSS a, ?_⟩⟩
  · intro d hd0 hd1
    have hthr := ssi_threshold a d ha hd0 hd1
    exact ⟨convex_g a d hd0 hd1, hthr.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro d hd0 hd1 h _hh0 hhSSI
    have hd_nonneg : 0 ≤ d := by linarith
    have hd_pos : 0 < d := by linarith
    have hthr := ssi_threshold a d ha hd_nonneg hd1
    have hlt_hbar : h < hbarSS a d := lt_of_lt_of_le hhSSI hthr.2.2.2.2.2.2.2.2.2.2.1
    have hD := D_pos hd_nonneg hd1
    have hAX := AX_pos hd_nonneg hd1
    have hmb := mb_pos hd_nonneg hd1
    have h1m : 0 < 1 - d := by linarith
    have h1p : 0 < 1 + d := by linarith
    have h2m : 0 < 2 - d := by linarith
    have hghb := g_at_hbarSS_pos ha hd_pos hd1
    have hdgn := dgNum_neg hd0 hd1
    have hdval : deriv (fun x => piSSI a d x - piLL a d) (hbarSS a d) < 0 := by
      rw [deriv_g_at_hbarSS a d hd_nonneg hd1]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha hdgn) (by positivity)
    have hderiv_eq := (hasDerivAt_g a d (hbarSS a d)).deriv
    set h0 := hbarSS a d
    have htaylor : (piSSI a d h - piLL a d) - (piSSI a d h0 - piLL a d) =
        deriv (fun x => piSSI a d x - piLL a d) h0 * (h - h0) +
          (2 - d) ^ 2 * AX d * (h - h0) ^ 2 / (2 * (1 - d) * (1 + d) * D d ^ 2) := by
      rw [g_eq_quad a d h, g_eq_quad a d h0, hderiv_eq]
      field_simp [h1m.ne', h1p.ne', hD.ne']
      ring
    have hsq : 0 ≤ (2 - d) ^ 2 * AX d * (h - h0) ^ 2 / (2 * (1 - d) * (1 + d) * D d ^ 2) := by
      positivity
    have hlin : 0 < deriv (fun x => piSSI a d x - piLL a d) h0 * (h - h0) :=
      mul_pos_of_neg_of_neg hdval (by linarith)
    linarith
