-- Prove2me | solution 1 for PINNConvergence.expected_loss_le_of_covering
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:01:54.457611+00:00
-- url     : https://prove2.me/submissions/35880176-d262-4196-a4db-4ed1d42204c3

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PINNConvergence_Basic

open MeasureTheory Filter Topology

namespace PINNConvergence

theorem _root_.solution {d : ℕ} (hd : 2 ≤ d) (U Gam : Set (Rd d))
    (μr μb : Measure (Rd d)) (cr Cr cb Cb : ℝ) (hA : DataDistAssumption U Gam μr μb cr Cr cb Cb)
    (α : ℝ) (hα : 0 < α ∧ α ≤ 1) (Lop Bop : (Rd d → ℝ) → Rd d → ℝ) (f g h : Rd d → ℝ)
    (lr lb : ℝ) (hl : 0 ≤ lr ∧ 0 ≤ lb)
    (hLh : holderConst α U (Lop h) < ⊤) (hBh : holderConst α Gam (Bop h) < ⊤)
    (hf : holderConst α U f < ⊤) (hg : holderConst α Gam g < ⊤)
    {mr mb : ℕ} (hmr : 1 ≤ mr) (hmb : 1 ≤ mb) (xr : Fin mr → Rd d) (xb : Fin mb → Rd d)
    (hxr : ∀ i, xr i ∈ U) (hxb : ∀ j, xb j ∈ Gam) (er eb : ℝ) (her : 0 < er) (heb : 0 < eb)
    (hcovr : ∀ x ∈ U, ∃ i, ‖x - xr i‖ ≤ er) (hcovb : ∀ x ∈ Gam, ∃ j, ‖x - xb j‖ ≤ eb) :
    let Cm := 3 * max (Cr * mr * er ^ d) (Cb * mb * eb ^ (d - 1))
    pinnLossExp Lop Bop f g lr lb μr μb h ≤
      ENNReal.ofReal (Cm * (pinnLossEmp Lop Bop f g lr lb xr xb h +
          3 * lr * er ^ (2 * α) / Cm * (holderConst α U (Lop h)).toReal ^ 2 +
          3 * lb * eb ^ (2 * α) / Cm * (holderConst α Gam (Bop h)).toReal ^ 2) +
        3 * lr * er ^ (2 * α) * (holderConst α U f).toReal ^ 2 +
        3 * lb * eb ^ (2 * α) * (holderConst α Gam g).toReal ^ 2) := by
  classical
  rcases hA with ⟨hU,hG,-,pr,pb,⟨ρr,-,hr,-⟩,⟨ρb,-,hb,-⟩,hcr,hCr,hcb,hCb,-,-,ballr,ballb⟩
  have osc (S : Set (Rd d)) (v : Rd d → ℝ) (hv : holderConst α S v < ⊤)
      (x y : Rd d) (hx : x ∈ S) (hy : y ∈ S) (r : ℝ) (hr : ‖x-y‖ ≤ r) :
      |v x-v y| ≤ (holderConst α S v).toReal * r ^ α := by
    by_cases he : x = y
    · subst y
      simp only [sub_self, abs_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ((norm_nonneg _).trans hr) _)
    have hq : ENNReal.ofReal (‖v x-v y‖ / ‖x-y‖ ^ α) ≤ holderConst α S v :=
      le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le he le_rfl))))
    have hh := (ENNReal.toReal_mono hv.ne hq)
    rw [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)), Real.norm_eq_abs] at hh
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) _)).mp hh).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hr hα.1.le) ENNReal.toReal_nonneg)
  have single (S : Set (Rd d)) (hS : MeasurableSet S) (μ : Measure (Rd d)) [IsProbabilityMeasure μ]
      (hs : ∀ᵐ x ∂μ, x ∈ S) (v w : Rd d → ℝ) (hv : holderConst α S v < ⊤) (hw : holderConst α S w < ⊤)
      {m : ℕ} (z : Fin m → Rd d) (hz : ∀ i, z i ∈ S) (r D : ℝ) (hr : 0 < r) (hD : 0 ≤ D)
      (cov : ∀ x ∈ S, ∃ i, ‖x-z i‖ ≤ r) (mass : ∀ i, μ (Metric.closedBall (z i) r ∩ S) ≤ ENNReal.ofReal D) :
      (∫⁻ x, ENNReal.ofReal ((v x-w x)^2) ∂μ) ≤ ENNReal.ofReal
        (3*D*(∑ i, (v (z i)-w (z i))^2) + 3*r^(2*α)*((holderConst α S v).toReal^2+(holderConst α S w).toReal^2)) := by
    let A := fun i => Metric.closedBall (z i) r ∩ S
    let q := fun i => 3*(v (z i)-w (z i))^2
    let E := 3*r^(2*α)*((holderConst α S v).toReal^2+(holderConst α S w).toReal^2)
    have hE : 0 ≤ E := by dsimp [E]; positivity
    have hq (i) : 0 ≤ q i := by dsimp [q]; positivity
    let F := fun i => (A i).indicator (fun _ => ENNReal.ofReal (q i))
    have hm i : MeasurableSet (A i) := Metric.isClosed_closedBall.measurableSet.inter hS
    have hF i : Measurable (F i) := measurable_const.indicator (hm i)
    have point : ∀ᵐ x ∂μ, ENNReal.ofReal ((v x-w x)^2) ≤ (∑ i, F i x) + ENNReal.ofReal E := by
      filter_upwards [hs] with x hx
      obtain ⟨i, hi⟩ := cov x hx
      have ho := osc S v hv x (z i) hx (hz i) r hi
      have hp := osc S w hw x (z i) hx (hz i) r hi
      have h1 := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hr.le α))).2 ho
      have h2 := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hr.le α))).2 hp
      rw [sq_abs] at h1 h2
      have h3 : (v x-w x)^2 ≤ q i+E := by
        dsimp [q,E]
        rw [mul_comm (2:ℝ) α, Real.rpow_mul hr.le, Real.rpow_two]
        nlinarith [sq_nonneg ((v x-v (z i))-(v (z i)-w (z i))), sq_nonneg ((v x-v (z i))+(w x-w (z i))), sq_nonneg ((v (z i)-w (z i))+(w x-w (z i)))]
      have hin : x ∈ A i := ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hi,hx⟩
      calc
        _ ≤ ENNReal.ofReal (q i+E) := ENNReal.ofReal_le_ofReal h3
        _ = F i x + ENNReal.ofReal E := by simp [F, hin, ENNReal.ofReal_add (hq i) hE]
        _ ≤ _ := add_le_add_left (Finset.single_le_sum (fun j _ => (bot_le : 0 ≤ F j x)) (Finset.mem_univ i)) _
    calc
      _ ≤ _ := lintegral_mono_ae point
      _ = (∑ i, ENNReal.ofReal (q i) * μ (A i)) + ENNReal.ofReal E := by
        rw [lintegral_add_left (Finset.measurable_fun_sum _ fun i _ => hF i), lintegral_finsetSum _ fun i _ => hF i]
        simp [F, lintegral_indicator (hm _)]
      _ ≤ (∑ i, ENNReal.ofReal (q i) * ENNReal.ofReal D) + ENNReal.ofReal E := by gcongr with i; exact mass i
      _ = _ := by
        simp_rw [← ENNReal.ofReal_mul (hq _)]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hq i) hD), ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => mul_nonneg (hq i) hD) hE]
        congr 1
        simp [q,E,Finset.mul_sum, mul_comm, mul_assoc, mul_left_comm]
  have sr : ∀ᵐ x ∂μr, x ∈ U := hr ▸ (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hU.1.2.1.measurableSet)
  have sb : ∀ᵐ x ∂μb, x ∈ Gam := hb ▸ (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hG.measurableSet)
  obtain ⟨hlr,hlb⟩ := hl
  have R := single U hU.1.2.1.measurableSet μr sr _ _ hLh hf xr hxr er (Cr*er^d) her (by positivity) hcovr (fun i => ballr er her _ (hxr i))
  have B := single Gam hG.measurableSet μb sb _ _ hBh hg xb hxb eb (Cb*eb^(d-1)) heb (by positivity) hcovb (fun i => ballb eb heb _ (hxb i))
  dsimp only
  unfold pinnLossExp
  apply (add_le_add (mul_le_mul_right R _) (mul_le_mul_right B _)).trans
  rw [← ENNReal.ofReal_mul hlr, ← ENNReal.ofReal_mul hlb, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold pinnLossEmp
  let C := 3 * max (Cr * mr * er ^ d) (Cb * mb * eb ^ (d-1))
  have mrp : (0:ℝ) < mr := by exact_mod_cast (by omega : 0 < mr)
  have mbp : (0:ℝ) < mb := by exact_mod_cast (by omega : 0 < mb)
  have hrC : 3*(Cr*mr*er^d) ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have hbC : 3*(Cb*mb*eb^(d-1)) ≤ C := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have Cp : 0 < C := lt_of_lt_of_le (by positivity) hrC
  change _ ≤ C * (_ + _ / C * _ + _ / C * _) + _ + _
  have t := mul_le_mul_of_nonneg_right hrC (show 0 ≤ lr / mr * ∑ i, (Lop h (xr i)-f (xr i))^2 by positivity)
  have s := mul_le_mul_of_nonneg_right hbC (show 0 ≤ lb / mb * ∑ i, (Bop h (xb i)-g (xb i))^2 by positivity)
  field_simp [Cp.ne',mrp.ne',mbp.ne'] at t s ⊢ <;> nlinarith

end PINNConvergence
