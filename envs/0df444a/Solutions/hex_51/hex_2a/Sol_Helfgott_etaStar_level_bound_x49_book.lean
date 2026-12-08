-- Prove2me | solution 1 for Helfgott.etaStar_level_bound_x49_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T16:29:32.532232+00:00
-- url     : https://prove2.me/submissions/ba30bcf5-22b4-4773-bf5d-0f8955ddcbf3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Theorems.hex_e5.hex_60.Thm_Helfgott_etaStar_le_of_pointwise_Ici_book
import Theorems.hex_2a.hex_49.Thm_Helfgott_etaTwo_pointwise_level_book
import Theorems.hex_68.hex_a7.Thm_Helfgott_gxbook_hfunbook_scale_le_book
import Theorems.hex_ff.hex_d8.Thm_Helfgott_etaStar_ghat_level_integral_pair_book
set_option maxHeartbeats 2000000
open MeasureTheory Real Set Filter
open scoped BigOperators Classical Topology

namespace Helfgott

theorem phi_nonneg (t : ℝ) : 0 ≤ phi t := by unfold phi; positivity

theorem integrable_phi : Integrable phi := by
  have := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 2) (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [phi, Real.rpow_two]
  rw [show -t ^ 2 / 2 = -(1 / 2 : ℝ) * t ^ 2 by ring]

theorem exp_nine_le_y {y : ℝ} (hy : 1e25 ≤ y) : rexp 9 ≤ y := by
  have h1 : rexp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he9 : rexp 9 ≤ 1e25 := by
    have h2 : rexp 9 = (rexp 1) ^ 9 := by
      have := Real.exp_nat_mul (x := (1:ℝ)) (n := 9)
      simpa using this
    rw [h2]
    have h3 : (rexp 1) ^ 9 ≤ (2.7182818286) ^ 9 := pow_le_pow_left₀ (by positivity) h1.le 9
    have h4 : (2.7182818286 : ℝ) ^ 9 ≤ 1e25 := by norm_num
    linarith
  linarith

theorem hfunbook_nonneg {z : ℝ} (hz : 1 ≤ z) : 0 ≤ hfunbook z := by
  unfold hfunbook
  have h1 : 0 ≤ Real.log z := Real.log_nonneg hz
  have h4 : (0:ℝ) ≤ Real.log z ^ (3 / 2 : ℝ) := Real.rpow_nonneg h1 _
  have h2 : (0:ℝ) ≤ z ^ (-1 / 6 : ℝ) := Real.rpow_nonneg (by positivity) _
  have h3 : (0:ℝ) ≤ z ^ (-1 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hA : 0 ≤ 0.276 * z ^ (-1 / 6 : ℝ) * Real.log z ^ (3 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) h2) h4
  have hB : 0 ≤ 1234 * z ^ (-1 / 3 : ℝ) * Real.log z :=
    mul_nonneg (mul_nonneg (by norm_num) h3) h1
  linarith

theorem hfunbook_mul_self {z : ℝ} (hz : 0 < z) :
    0.276 * z ^ (5 / 6 : ℝ) * Real.log z ^ (3 / 2 : ℝ) + 1234 * z ^ (2 / 3 : ℝ) * Real.log z
      = z * hfunbook z := by
  have h1 : z ^ (5 / 6 : ℝ) = z * z ^ (-1 / 6 : ℝ) := by
    rw [show (5:ℝ)/6 = 1 + (-1/6) by norm_num, Real.rpow_add hz, Real.rpow_one]
  have h2 : z ^ (2 / 3 : ℝ) = z * z ^ (-1 / 3 : ℝ) := by
    rw [show (2:ℝ)/3 = 1 + (-1/3) by norm_num, Real.rpow_add hz, Real.rpow_one]
  rw [h1, h2]
  unfold hfunbook
  ring

theorem etaStar_level_bound_x49_book (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (r₂ : ℕ) (h150 : 150000 < r₂)
    (hrange : (r₂ : ℝ) ≤ (x / 49) ^ (1 / 3 : ℝ) / 6)
    (hxy : 2.16e20 * (r₂ : ℝ) ≤ 670 * (x / 49)) :
    (∀ n : ℕ, 150000 ≤ n → n ≤ r₂ → ∀ α ∉ majorArcs 8 n (x / 49),
        ‖coordinatedExpSum etaStar x α‖ ≤ (x / 49) * ghatYbook (x / 49) (n : ℝ)) := by
  intro n hn1 hn2 α hα
  set y := x / 49 with hyy
  have hx0 : 0 < x := by nlinarith [hx]
  have hy0 : 0 < y := by rw [hyy]; positivity
  have hy25 : 1e25 ≤ y := by rw [hyy]; nlinarith [hx]
  have h9 : rexp 9 ≤ y := exp_nine_le_y hy25
  have hnpos : 0 < n := by omega
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast hnpos
  have hn670 : (670:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 670 ≤ n by omega)
  have hnr : (n:ℝ) ≤ (r₂:ℝ) := by exact_mod_cast hn2
  have hy13 : (n:ℝ) ≤ y ^ (1 / 3 : ℝ) / 6 := by linarith
  set w₀ := 670 / (n : ℝ) with hw₀def
  have hw₀ : 0 < w₀ := by rw [hw₀def]; positivity
  have hw₀1 : w₀ ≤ 1 := by
    rw [hw₀def, div_le_one hn0]; linarith
  have hw₀n : w₀ * (n : ℝ) = 670 := by rw [hw₀def]; field_simp
  have h216 : 2.16e20 * (n : ℝ) ≤ 670 * y := by nlinarith [hxy, hnr]
  have hw₀y : 2.16e20 ≤ w₀ * y := by
    rw [hw₀def, div_mul_eq_mul_div, le_div_iff₀ hn0]
    exact h216
  set M := max (gxbook y (n : ℝ)) (hfunbook y) with hMdef
  have hM0 : 0 ≤ M := (hfunbook_nonneg (by linarith : (1:ℝ) ≤ y)).trans (le_max_right _ _)
  set G : ℝ → ℝ := fun w => M * max 1 (1 / w) with hGdef
  have hpw : ∀ w ∈ Set.Ici w₀,
      ‖coordinatedExpSum etaTwo (w * (x / 49)) α‖ ≤ G w * (w * (x / 49)) := by
    intro w (hw : w₀ ≤ w)
    have hw0 : 0 < w := lt_of_lt_of_le hw₀ hw
    have hz : 2.16e20 ≤ w * y := hw₀y.trans (mul_le_mul_of_nonneg_right hw hy0.le)
    have hlow : 670 ≤ min 1 w * (n : ℝ) := by
      have h1 : w₀ ≤ min 1 w := le_min hw₀1 hw
      have := mul_le_mul_of_nonneg_right h1 hn0.le
      rw [hw₀n] at this
      exact this
    have hnn : (0:ℝ) ≤ max 1 (1 / w) := le_max_of_le_left zero_le_one
    have hG1 : min 1 w * (n : ℝ) ≤ (w * y) ^ (1 / 3 : ℝ) / 6 →
        gxbook (w * y) (min 1 w * (n : ℝ)) ≤ G w := by
      intro hc
      have hsc := (gxbook_hfunbook_scale_le_book y (n:ℝ) w hy0 h9 hw0 hlow hy13).1
      have hstep : gxbook (w * y) (min 1 w * (n:ℝ)) ≤ M * max 1 (1 / w) :=
        hsc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
      simpa [hGdef] using hstep
    have hG2 : 0.276 * (w * y) ^ (5 / 6 : ℝ) * Real.log (w * y) ^ (3 / 2 : ℝ) +
        1234 * (w * y) ^ (2 / 3 : ℝ) * Real.log (w * y) ≤ G w * (w * y) := by
      have hz0 : 0 < w * y := by positivity
      rw [hfunbook_mul_self hz0]
      have hsc2 := (gxbook_hfunbook_scale_le_book y (n:ℝ) w hy0 h9 hw0 hlow hy13).2
      have hle : hfunbook (w * y) ≤ M * max 1 (1 / w) :=
        hsc2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)
      calc (w * y) * hfunbook (w * y) ≤ (w * y) * (M * max 1 (1 / w)) :=
            mul_le_mul_of_nonneg_left hle hz0.le
        _ = G w * (w * y) := by rw [hGdef]; ring
    have hres := etaTwo_pointwise_level_book y w (G w) n α hy0 hα hw0 hz hlow hG1 hG2
    exact hres
  have hphi : Measurable phi := by unfold phi; fun_prop
  have hmeasG : AEStronglyMeasurable (fun w : ℝ => G w * phi w)
      (volume.restrict (Set.Ici w₀)) :=
    ((measurable_const.mul (measurable_const.max
      (measurable_const.div measurable_id))).mul hphi).aestronglyMeasurable
  have hbase : Integrable (fun w : ℝ => M * max 1 (1 / w₀) * phi w)
      (volume.restrict (Set.Ici w₀)) :=
    (integrable_phi.const_mul (M * max 1 (1 / w₀))).integrableOn
  have hae : ∀ᵐ w ∂(volume.restrict (Set.Ici w₀)),
      ‖G w * phi w‖ ≤ M * max 1 (1 / w₀) * phi w := by
    refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun w (hw : w₀ ≤ w) => ?_)
    have hm1 : |max 1 (1 / w)| = max 1 (1 / w) :=
      abs_of_nonneg (le_max_of_le_left zero_le_one)
    have hGw : G w = M * max 1 (1 / w) := by rw [hGdef]
    have hbig : |G w * phi w| = M * max 1 (1 / w) * phi w := by
      rw [hGw, abs_mul, abs_mul, abs_of_nonneg (phi_nonneg w), abs_of_nonneg hM0, hm1]
    rw [Real.norm_eq_abs, hbig]
    have hmono : max 1 (1 / w) ≤ max 1 (1 / w₀) :=
      max_le_max le_rfl (one_div_le_one_div_of_le hw₀ hw)
    have hphi0 : 0 ≤ phi w := phi_nonneg w
    have hA : M * max 1 (1 / w) ≤ M * max 1 (1 / w₀) := mul_le_mul_of_nonneg_left hmono hM0
    exact mul_le_mul_of_nonneg_right hA hphi0
  have hGi : IntegrableOn (fun w => G w * phi w) (Set.Ici w₀) :=
    Integrable.mono' hbase hmeasG hae
  have key := etaStar_le_of_pointwise_Ici_book x w₀ G α hx0 hw₀ hpw hGi
  obtain ⟨hI1, hI2⟩ := etaStar_ghat_level_integral_pair_book w₀ hw₀ hw₀1
  have heq : (∫ w in Set.Ici w₀, G w * phi w)
      = M * ∫ w in Set.Ici w₀, max 1 (1 / w) * phi w := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun w _ => ?_
    rw [hGdef]
    ring
  have h1' : M * (∫ w in Set.Ici w₀, max 1 (1 / w) * phi w) ≤ M * 1.398 :=
    mul_le_mul_of_nonneg_left hI1 hM0
  have hsum : (∫ w in Set.Ici w₀, G w * phi w) + 17 * ∫ w in Set.Ioo 0 w₀, phi w
      ≤ 1.398 * M + 17 * w₀ ^ 3 / 3 := by
    rw [heq]
    have h2' : M * 1.398 = 1.398 * M := by ring
    linarith [h1', hI2, h2']
  have key' : ‖coordinatedExpSum etaStar x α‖
      ≤ y * (1.398 * M + 17 * w₀ ^ 3 / 3) := by
    refine key.trans ?_
    rw [show y = x / 49 from hyy]
    exact mul_le_mul_of_nonneg_left hsum hy0.le
  show ‖coordinatedExpSum etaStar x α‖ ≤ (x / 49) * ghatYbook (x / 49) (n : ℝ)
  have hghat : ghatYbook y (n : ℝ) = 1.398 * M + 17 * w₀ ^ 3 / 3 := by
    unfold ghatYbook
    rw [← hw₀def, ← hMdef]
  rw [show (x / 49 : ℝ) = y from hyy.symm, hghat]
  exact key'

end Helfgott
open Helfgott

theorem solution (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (r₂ : ℕ) (h150 : 150000 < r₂)
    (hrange : (r₂ : ℝ) ≤ (x / 49) ^ (1 / 3 : ℝ) / 6)
    (hxy : 2.16e20 * (r₂ : ℝ) ≤ 670 * (x / 49)) :
    (∀ n : ℕ, 150000 ≤ n → n ≤ r₂ → ∀ α ∉ majorArcs 8 n (x / 49),
        ‖coordinatedExpSum etaStar x α‖ ≤ (x / 49) * ghatYbook (x / 49) (n : ℝ)) :=
  Helfgott.etaStar_level_bound_x49_book x hx r₂ h150 hrange hxy
