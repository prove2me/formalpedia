-- Prove2me | solution 1 for Kyprianou.Ch05.karamataZeroReverseFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:30:22.19692+00:00
-- url     : https://prove2.me/submissions/18e414b8-f5bf-4c71-838e-761e419fb985

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Theorems.hex_8d.hex_92.Thm_Kyprianou_Ch05_exponentialTailIntegralBound
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch05_positiveLaplaceAntitoneSupported
import Theorems.hex_dc.hex_0c.Thm_Kyprianou_Ch05_finiteLaplaceCompactMass
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.Algebra.Order.Field
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
import Theorems.hex_80.hex_a6.Thm_Kyprianou_Ch05_laplaceReverseZeroFiniteMeasureRatio

open MeasureTheory Filter Set Kyprianou.Ch05
open scoped ENNReal NNReal Topology
set_option autoImplicit false

/-- The contribution above one is exponentially negligible relative to the
Laplace transform of a measure restricted to at most one, provided a
positive mass lies below one half. -/
private theorem laplaceTruncAux (U : Measure ℝ) (s : ℝ) (hs : 0 < s)
    (hS : U (Iio 0) = 0) (hF : positiveLaplace U s < ⊤)
    (hM : 0 < (U (Icc 0 (1/2 : ℝ))).toReal) :
    Tendsto (fun t : ℝ =>
      (positiveLaplace U t).toReal /
      (positiveLaplace (U.restrict (Iic 1)) t).toReal) atTop (nhds 1) := by
  let V := U.restrict (Iic (1 : ℝ))
  let m := (U (Icc 0 (1/2 : ℝ))).toReal
  let A := (positiveLaplace U s).toReal
  have hAf : 0 ≤ A := ENNReal.toReal_nonneg
  have hm : 0 < m := hM
  have hlim : Tendsto (fun t : ℝ => 1 + A / m * Real.exp (s - t/2))
      atTop (nhds 1) := by
    have ht : Tendsto (fun t : ℝ => s - t/2) atTop atBot := by
      apply tendsto_atBot.mpr
      intro b
      filter_upwards [eventually_ge_atTop (2*(s-b))] with t ht
      linarith
    have h := (Real.tendsto_exp_atBot.comp ht).const_mul (A/m)
    simpa using h.const_add 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop s] with t ht
    have hUt : positiveLaplace U t < ⊤ :=
      (positiveLaplaceAntitoneSupported U hS ht).trans_lt hF
    have hVt : positiveLaplace V t < ⊤ := by
      apply lt_of_le_of_lt _ hUt
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    have hlow : ENNReal.ofReal (Real.exp (-t/2)) * U (Icc 0 (1/2 : ℝ)) ≤
        positiveLaplace V t := by
      calc
        _ = ∫⁻ z in Icc 0 (1/2 : ℝ), ENNReal.ofReal (Real.exp (-t/2)) ∂U := by
          simp
        _ ≤ ∫⁻ z in Icc 0 (1/2 : ℝ), ENNReal.ofReal (Real.exp (-t*z)) ∂U := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hz.2, le_trans hs.le ht]))
        _ ≤ positiveLaplace V t := lintegral_mono_set (fun z hz => le_trans hz.2 (by norm_num))
    have hpos : 0 < (positiveLaplace V t).toReal := by
      have h := ENNReal.toReal_mono hVt.ne hlow
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h
      exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hm) h
    apply (le_div_iff₀ hpos).mpr
    simpa only [one_mul] using ENNReal.toReal_mono hUt.ne
      (show positiveLaplace V t ≤ positiveLaplace U t from
        lintegral_mono' Measure.restrict_le_self le_rfl)
  · filter_upwards [eventually_ge_atTop s] with t ht
    have hUt : positiveLaplace U t < ⊤ :=
      (positiveLaplaceAntitoneSupported U hS ht).trans_lt hF
    have hVt : positiveLaplace V t < ⊤ :=
      lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) hUt
    let T := ∫⁻ z in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (-t*z)) ∂U
    have hsplit : positiveLaplace V t + T = positiveLaplace U t := by
      simpa [positiveLaplace, V, T, compl_Iic] using
        (lintegral_add_compl (μ := U) (fun z : ℝ => ENNReal.ofReal (Real.exp (-t*z)))
          (measurableSet_Iic : MeasurableSet (Iic (1 : ℝ))))
    have hT : T < ⊤ := lt_of_le_of_lt (le_iff_exists_add.mpr ⟨positiveLaplace V t,
      by simpa [add_comm] using hsplit.symm⟩) hUt
    have hlow : Real.exp (-t/2)*m ≤ (positiveLaplace V t).toReal := by
      have h : ENNReal.ofReal (Real.exp (-t/2)) * U (Icc 0 (1/2 : ℝ)) ≤ positiveLaplace V t := by
        calc
          _ = ∫⁻ z in Icc 0 (1/2 : ℝ), ENNReal.ofReal (Real.exp (-t/2)) ∂U := by simp
          _ ≤ ∫⁻ z in Icc 0 (1/2 : ℝ), ENNReal.ofReal (Real.exp (-t*z)) ∂U := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hz.2, le_trans hs.le ht]))
          _ ≤ positiveLaplace V t := lintegral_mono_set (fun z hz => le_trans hz.2 (by norm_num))
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), m] using
        ENNReal.toReal_mono hVt.ne h
    have hpos : 0 < (positiveLaplace V t).toReal :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) hm) hlow
    have htail : T.toReal ≤ Real.exp (s-t)*A := by
      have h := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (by simp) hF.ne)
        (exponentialTailIntegralBound U t s 1 ht)
      simpa [T, A, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), sub_eq_add_neg,
        add_comm] using h
    rw [← hsplit, ENNReal.toReal_add hVt.ne hT.ne]
    apply (div_le_iff₀ hpos).mpr
    have he : Real.exp (s-t/2)*Real.exp (-t/2) = Real.exp (s-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have haux : A/m*Real.exp (s-t/2)*(Real.exp (-t/2)*m) = Real.exp (s-t)*A := by
      calc
        _ = (A/m*m)*(Real.exp (s-t/2)*Real.exp (-t/2)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hm.ne', he]; ring
    have hmul := mul_le_mul_of_nonneg_left hlow
      (mul_nonneg (div_nonneg hAf hm.le) (Real.exp_nonneg (s-t/2)))
    rw [haux] at hmul
    linarith

/-- Convert the normalised cumulative asymptotic into regular variation,
including the index-zero case. -/
private theorem cumulativeRVAtZeroAux (F L : ℝ → ℝ) (rho : ℝ) (hr : 0 ≤ rho)
    (hL : SlowlyVaryingAtZero L)
    (h : Tendsto (fun x => F x / (x ^ rho * L x / Real.Gamma (1+rho)))
      (nhdsWithin (0:ℝ) (Ioi 0)) (nhds 1)) :
    (∀ᶠ x in nhdsWithin (0:ℝ) (Ioi 0), 0 < F x) ∧
    (∀ y : ℝ, 0 < y → Tendsto (fun x => F (x*y) / F x)
      (nhdsWithin (0:ℝ) (Ioi 0)) (nhds (y^rho))) := by
  let l := nhdsWithin (0:ℝ) (Ioi 0)
  let D := fun x : ℝ => x ^ rho * L x / Real.Gamma (1+rho)
  have he : ∀ᶠ x in l, 0 < x := self_mem_nhdsWithin
  have hG : 0 < Real.Gamma (1+rho) := Real.Gamma_pos_of_pos (by linarith)
  have hp (x : ℝ) (hx : 0 < x) : 0 < D x :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hx _) (hL.1 x hx)) hG
  have hpos : ∀ᶠ x in l, 0 < F x := by
    filter_upwards [he, h.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx hh
    exact (div_pos_iff.mp hh).elim (fun hp => hp.1)
      (fun hn => False.elim ((not_lt_of_ge (hp x hx).le) hn.2))
  refine ⟨hpos, ?_⟩
  intro y hy
  have hscale : Tendsto (fun x : ℝ => x*y) l l := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id l (nhds 0)).mul_const y
    · filter_upwards [he] with x hx
      exact mul_pos hx hy
  have hscaled := h.comp hscale
  have hslow : Tendsto (fun x : ℝ => L (x*y)/L x) l (nhds 1) := by
    simpa [mul_comm, Real.rpow_zero] using hL.2 y hy
  have hD : Tendsto (fun x : ℝ => y^rho * (L (x*y)/L x)) l (nhds (y^rho)) := by
    simpa using hslow.const_mul (y^rho)
  have H := (hscaled.div h (by norm_num : (1:ℝ) ≠ 0)).mul hD
  apply Tendsto.congr' _ (show Tendsto
    (fun x : ℝ => ((F (x*y)/D (x*y))/(F x/D x)) * (y^rho * (L (x*y)/L x)))
    l (nhds (y^rho)) from by simpa [D, Function.comp_def] using H)
  filter_upwards [he, hpos] with x hx hfx
  have hDx := hp x hx
  have hDxy := hp (x*y) (mul_pos hx hy)
  dsimp [D]
  rw [Real.mul_rpow hx.le hy.le]
  field_simp [ne_of_gt hG, ne_of_gt (hL.1 x hx), ne_of_gt (hL.1 (x*y) (mul_pos hx hy)),
    ne_of_gt (Real.rpow_pos_of_pos hx rho), ne_of_gt (Real.rpow_pos_of_pos hy rho), ne_of_gt hfx]


/-- The zero-endpoint Abelian implication with one finite Laplace transform.
Truncate above one, use the proved finite-measure ratio, and remove the
truncation using the exponentially small tail. -/
theorem solution
    (U : Measure Real) (L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtZero L) (hRho : 0 ≤ rho)
    (hSupport : U (Iio 0) = 0)
    (hFinite : ∀ t : Real, 0 < t → positiveLaplace U t ≠ ⊤) :
    Tendsto (fun x : Real => (cumulativePotential U x).toReal /
      (x ^ rho * L x / Real.Gamma (1 + rho)))
      (nhdsWithin (0 : Real) (Ioi 0)) (nhds 1) →
    Tendsto (fun theta : Real => (positiveLaplace U theta).toReal /
      (theta ^ (-rho) * L (1 / theta))) atTop (nhds 1) := by
  intro h
  let l := nhdsWithin (0:ℝ) (Ioi 0)
  let V := U.restrict (Iic (1:ℝ))
  have hf : positiveLaplace U 1 < ⊤ := lt_top_iff_ne_top.mpr (hFinite 1 (by norm_num))
  have hfin := finiteLaplaceCompactMass U 1 (by norm_num) hf
  have hUic : U (Iic (1:ℝ)) = U (Icc (0:ℝ) 1) := by
    apply measure_congr
    have hAE : ∀ᵐ z ∂U, 0 ≤ z := by
      rw [ae_iff]
      simp only [not_le]
      exact hSupport
    filter_upwards [hAE] with z hz
    apply propext
    change z ≤ 1 ↔ 0 ≤ z ∧ z ≤ 1
    simp [hz]
  have hVfin : V univ < ⊤ := by
    simp only [V, Measure.restrict_apply_univ, hUic]
    exact hfin 1
  have hVs : V (Iio 0) = 0 := by
    exact le_antisymm ((Measure.restrict_le_self (s := Iic 1)) _ |>.trans_eq hSupport) bot_le
  have hEq (x : ℝ) (hx : x ≤ 1) :
      cumulativePotential V x = cumulativePotential U x := by
    change (U.restrict (Iic 1)) (Icc 0 x) = U (Icc 0 x)
    have hsub : Icc (0:ℝ) x ⊆ Iic (1:ℝ) := fun _ hz => le_trans hz.2 hx
    rw [Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr hsub]
  have hle : ∀ᶠ x in l, x ≤ 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id l (nhds 0)).eventually
      (Iic_mem_nhds (by norm_num : (0:ℝ) < 1))
  have hV : Tendsto (fun x : ℝ => (cumulativePotential V x).toReal /
      (x^rho*L x / Real.Gamma (1+rho))) l (nhds 1) := by
    apply h.congr'
    filter_upwards [hle] with x hx
    rw [hEq x hx]
  obtain ⟨hpos, hratio⟩ := cumulativeRVAtZeroAux
    (fun x => (cumulativePotential V x).toReal) L rho hRho hL hV
  have hvr := laplaceReverseZeroFiniteMeasureRatio V rho hRho hVs hVfin hpos hratio
  have hm : 0 < (U (Icc 0 (1/2:ℝ))).toReal := by
    have hsmall : ∀ᶠ x in l, x ≤ 1/2 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id l (nhds 0)).eventually
        (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2))
    have hh : ∀ᶠ x in l, 0 < (V (Icc 0 x)).toReal ∧ x ≤ 1/2 := hpos.and hsmall
    obtain ⟨x,hx,hxl⟩ := hh.exists
    have hxl' : x ≤ 1 := by linarith
    change 0 < (cumulativePotential V x).toReal at hx
    rw [hEq x hxl'] at hx
    exact hx.trans_le (ENNReal.toReal_mono (hfin _).ne
      (measure_mono (Icc_subset_Icc_right hxl)))
  have htr := laplaceTruncAux U 1 (by norm_num) hSupport hf hm
  have hInv : Tendsto (fun t : ℝ => 1/t) atTop l := by
    simpa only [one_div] using tendsto_inv_atTop_nhdsGT_zero
  have hq := hvr.comp hInv
  have hc := hV.comp hInv
  have hG : 0 < Real.Gamma (1+rho) := Real.Gamma_pos_of_pos (by linarith)
  have hlimprod := ((htr.mul hq).mul hc).div_const (Real.Gamma (1+rho))
  simp only [one_mul, mul_one, div_self hG.ne'] at hlimprod
  apply hlimprod.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ), hInv.eventually hpos,
    htr.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht hp htrp
  have ht' : 0 < 1/t := one_div_pos.mpr ht
  have hVpos : (positiveLaplace V t).toReal ≠ 0 := by
    intro hzero
    change 0 < (positiveLaplace U t).toReal / (positiveLaplace V t).toReal at htrp
    rw [hzero, div_zero] at htrp
    exact lt_irrefl _ htrp
  have hp' : (cumulativePotential V (1/t)).toReal ≠ 0 := ne_of_gt hp
  have hD : t^(-rho) * L (1/t) ≠ 0 :=
    mul_ne_zero (ne_of_gt (Real.rpow_pos_of_pos ht _)) (ne_of_gt (hL.1 _ ht'))
  simp only [Function.comp_apply, one_div, inv_inv, Real.inv_rpow ht.le,
    ← Real.rpow_neg ht.le]
  change (((positiveLaplace U t).toReal / (positiveLaplace V t).toReal) *
    ((positiveLaplace V t).toReal / (cumulativePotential V t⁻¹).toReal) *
    ((cumulativePotential V t⁻¹).toReal / (t^(-rho)*L t⁻¹ / Real.Gamma (1+rho)))) /
    Real.Gamma (1+rho) = _
  field_simp [hVpos, hp', hD, hG.ne', ne_of_gt (hL.1 t⁻¹ (inv_pos.mpr ht)),
    ne_of_gt (Real.rpow_pos_of_pos ht (-rho))]
