-- Prove2me | solution 1 for Kyprianou.Ch07.allTimeInfimumLaplaceLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:24:03.801252+00:00
-- url     : https://prove2.me/submissions/c2f8be17-31d4-45cb-82c1-9283d01ea7e1

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_3b.hex_ff.Thm_AvramDividend_Classical_levy_path_bddBelow_finite_horizon
import Theorems.hex_e8.hex_b2.Thm_Kyprianou_Ch04_runningInfimumExpRewardProperties
import Theorems.hex_b3.hex_ee.Thm_Kyprianou_Ch04_lowerBoundIffPositiveInfimumReward
import Theorems.hex_98.hex_c3.Thm_Kyprianou_Ch04_boundedAntitoneRewardIntegralLimit
import Theorems.hex_c4.hex_f5.Thm_Kyprianou_Ch04_limitingDrawdown_LaplaceTransform
import Theorems.hex_84.hex_70.Thm_Kyprianou_Ch04_fixedHorizonSignedExtremaLaplaceEquality
open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Classical

/-- The limiting infimum transform retains the zero weight of unbounded paths. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (L : SpectrallyNegativeLevy P F)
    (hNot : ¬ ∀ᵐ w ∂P, Antitone (fun t : NNReal => L.X t w))
    (beta : ℝ) (hb : 0 < beta) :
    (∫ w, if BddBelow (range (fun t : NNReal => L.X t w))
      then Real.exp (beta * sInf (range (fun t : NNReal => L.X t w))) else 0 ∂P) =
      max 0 (sInf ((fun theta : ℝ => L.ψ theta / theta) '' Ioi 0)) * beta / L.ψ beta := by
  classical
  let _ : IsProbabilityMeasure P := L.isProbability
  let g : NNReal × Omega → ℝ := fun z =>
    Real.exp (beta * sInf ((fun t : NNReal => L.X t z.2) '' Iic z.1))
  obtain ⟨hg,hg0,hg1,hga⟩ := Kyprianou.Ch04.runningInfimumExpRewardProperties P F L beta hb
  let a : ℕ → Omega → ℝ := fun n w => g (n,w)
  have hm (n : ℕ) : Measurable (a n) := hg.comp (measurable_const.prodMk measurable_id)
  have ha (w : Omega) : Antitone (fun n => a n w) := fun n k hnk =>
    hga w (by exact_mod_cast hnk)
  have he (w : Omega) : (⨅ n : ℕ, a n w) =
      if BddBelow (range (fun t : NNReal => L.X t w))
      then Real.exp (beta * sInf (range (fun t : NNReal => L.X t w))) else 0 := by
    let x : NNReal → ℝ := fun t => L.X t w
    have hbd (t : NNReal) : BddBelow (x '' Iic t) := by
      convert levy_path_bddBelow_finite_horizon L t w using 1
      ext y
      constructor <;> rintro ⟨s,hs,he⟩ <;> exact ⟨s,hs,he.symm⟩
    have hgb : BddBelow (range (fun n => a n w)) :=
      ⟨0,by rintro v ⟨n,rfl⟩; exact hg0 _⟩
    change (⨅ n, a n w) = if BddBelow (range x) then Real.exp (beta*sInf (range x)) else 0
    by_cases hx : BddBelow (range x)
    · rw [if_pos hx]
      have hlow : Real.exp (beta*sInf (range x)) ≤ ⨅ n, a n w := by
        apply le_ciInf
        intro n
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hb.le
        apply le_csInf (show (x '' Iic (n:NNReal)).Nonempty from ⟨x 0,0,by simp,rfl⟩)
        rintro y ⟨t,ht,rfl⟩
        exact csInf_le hx ⟨t,rfl⟩
      apply le_antisymm _ hlow
      have hpos : 0 < ⨅ n, a n w := (Real.exp_pos _).trans_le hlow
      have hlog : Real.log (⨅ n, a n w) / beta ≤ sInf (range x) := by
        apply le_csInf (range_nonempty x)
        rintro y ⟨t,rfl⟩
        obtain ⟨n,hn⟩ := exists_nat_ge t
        have h1 := ciInf_le hgb n
        have h2 : a n w ≤ Real.exp (beta*x t) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left (csInf_le (hbd _) ⟨t,hn,rfl⟩) hb.le
        have hh := Real.log_le_log hpos (h1.trans h2)
        rw [Real.log_exp] at hh
        exact (div_le_iff₀ hb).2 (by simpa [mul_comm] using hh)
      have hh := Real.exp_le_exp.mpr ((div_le_iff₀ hb).mp hlog)
      rw [Real.exp_log hpos] at hh
      simpa [mul_comm] using hh
    · rw [if_neg hx]
      have hneg : ¬ 0 < ⨅ n, a n w := by
        intro hp
        exact hx ((Kyprianou.Ch04.lowerBoundIffPositiveInfimumReward x beta hb hbd).2 hp)
      exact le_antisymm (le_of_not_gt hneg) (le_ciInf fun n => hg0 _)
  have hseq := Kyprianou.Ch04.boundedAntitoneRewardIntegralLimit P a hm
    (fun n w => hg0 _) (fun n w => hg1 _) ha
  have hlim := Kyprianou.Ch04.limitingDrawdown_LaplaceTransform P F L hNot beta hb
  have hc : Tendsto (fun n : ℕ => (n:NNReal)) atTop atTop := tendsto_natCast_atTop_atTop
  have hseq2 : Tendsto (fun n : ℕ => ∫ w, a n w ∂P) atTop
      (nhds (max 0 (sInf ((fun theta : ℝ => L.ψ theta / theta) '' Ioi 0)) * beta / L.ψ beta)) := by
    apply (hlim.comp hc).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h := Kyprianou.Ch04.fixedHorizonSignedExtremaLaplaceEquality P F L (n:NNReal)
      (by exact_mod_cast hn) beta
    change (∫ w, Real.exp (-beta * (sSup ((fun t : NNReal => L.X t w) '' Iic (n:NNReal)) - L.X n w)) ∂P) = ∫ w, a n w ∂P
    rw [← h]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by
      apply congrArg Real.exp
      ring
  rw [tendsto_nhds_unique hseq2 hseq]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => (he w).symm
