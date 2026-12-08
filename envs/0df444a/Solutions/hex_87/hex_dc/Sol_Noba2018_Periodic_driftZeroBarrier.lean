-- Prove2me | solution 1 for Noba2018.Periodic.driftZeroBarrier
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:21:36.225761+00:00
-- url     : https://prove2.me/submissions/e2783995-8869-4ad0-98b5-4d94ac3d9294

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option autoImplicit false

private theorem expSegment (k : ℝ) (hk : k ≠ 0) (b : ℝ) :
    (∫ y in (0:ℝ)..b, Real.exp (k*y)) = (Real.exp (k*b)-1)/k := by
  have hd (y : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (k*z)/k) (Real.exp (k*y)) y := by
    have H := (((hasDerivAt_id y).const_mul k).exp).div_const k
    simpa [id_eq, mul_div_cancel_right₀ _ hk] using H
  have Hc : Continuous (fun z : ℝ => Real.exp (k*z)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (Hc.intervalIntegrable 0 b)]
  simp [sub_div]

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r) (hc : 0 < L.c)
    (W : ℝ → ℝ)
    (hW : ∀ x ≥ 0, W x = Real.exp ((q/L.c)*x)/L.c)
    (hθ : phi L (q+r) = (q+r)/L.c)
    (hroot : L.ψ (phi L (q+r)) = q+r) :
    candidate L q r W = 0 := by
  let c := L.c
  let a := q/c
  let d := (q+r)/c
  let k := -(r/c)
  have hc' : c ≠ 0 := hc.ne'
  have hk : k ≠ 0 := neg_ne_zero.2 (div_ne_zero hr.ne' hc')
  have hkadd : d+k = a := by dsimp [d,k,a]; ring
  have hZ (b : ℝ) (hb : 0 ≤ b) : Ztilt L q r W b = Real.exp (a*b) := by
    have hI : (∫ y in (0:ℝ)..b, Real.exp (d*(b-y))*W y) =
        (Real.exp (d*b)-Real.exp (a*b))/r := by
      calc
        _ = (Real.exp (d*b)/c)*(∫ y in (0:ℝ)..b, Real.exp (k*y)) := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro y hy
          rw [uIcc_of_le hb] at hy
          change Real.exp (d*(b-y))*W y = Real.exp (d*b)/c*Real.exp (k*y)
          rw [hW y hy.1]
          change Real.exp (d*(b-y)) * (Real.exp (a*y)/c) =
            Real.exp (d*b)/c * Real.exp (k*y)
          have he : Real.exp (d*(b-y))*Real.exp (a*y) =
              Real.exp (d*b)*Real.exp (k*y) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            rw [← hkadd]
            ring
          simpa only [mul_div_assoc, div_mul_eq_mul_div] using
            congrArg (fun z : ℝ => z/c) he
        _ = _ := by
          rw [expSegment k hk b]
          have he : Real.exp (d*b)*Real.exp (k*b) = Real.exp (a*b) := by
            rw [← Real.exp_add, ← add_mul, hkadd]
          rw [← he]
          dsimp [k]
          field_simp [hc',hr.ne']
          ring
    unfold Ztilt AvramDividend.Penalty2015.exponentialScale
    rw [if_neg (not_lt.mpr hb), hroot, hθ]
    change Real.exp (d*b)+(q-(q+r))*(∫ y in (0:ℝ)..b, Real.exp (d*(b-y))*W y) =
      Real.exp (a*b)
    rw [hI]
    field_simp [hr.ne']
    ring
  have hneg (b : ℝ) (hb : 0 < b) : h L q r W b < 0 := by
    have hD : HasDerivAt (fun x : ℝ => Real.exp (a*x)/c) (a*Real.exp (a*b)/c) b := by
      simpa [id_eq, mul_comm] using (((hasDerivAt_id b).const_mul a).exp).div_const c
    have hEq : W =ᶠ[𝓝 b] (fun x : ℝ => Real.exp (a*x)/c) := by
      filter_upwards [Ioi_mem_nhds hb] with x hx
      exact hW x hx.le
    have hDw := (hD.congr_of_eventuallyEq hEq).deriv
    have hGb : g L q r W b = q * (Real.exp (a*b)/c) := by
      unfold g
      rw [hZ b hb.le, hW b hb.le, hθ]
      change d*Real.exp (a*b)-r*(Real.exp (a*b)/c)=_
      dsimp [d]
      ring
    unfold h
    rw [hDw,hGb,hθ]
    apply mul_neg_of_pos_of_neg (Real.exp_pos _)
    change r*(a*Real.exp (a*b)/c)-d*(q*(Real.exp (a*b)/c)) < 0
    have he : r*(a*Real.exp (a*b)/c)-d*(q*(Real.exp (a*b)/c)) =
        -(q^2*Real.exp (a*b))/c^2 := by
      dsimp [a,d]
      field_simp [hc']
      ring
    rw [he]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (sq_pos_of_pos hq) (Real.exp_pos _)))
      (sq_pos_of_pos hc)
  unfold candidate
  have hg : IsGreatest (insert (0:ℝ) {b : ℝ | 0 < b ∧ 0 ≤ h L q r W b}) 0 := by
    refine ⟨mem_insert _ _,?_⟩
    rintro z (rfl | ⟨hz,hz'⟩)
    · exact le_rfl
    · exact False.elim ((not_le_of_gt (hneg z hz)) hz')
  exact hg.csSup_eq

#print axioms solution
