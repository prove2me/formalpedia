-- Prove2me | solution 1 for rogozinStableHeightExponentScalingLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:54:51.630174+00:00
-- url     : https://prove2.me/submissions/311d4dd6-73e4-4d80-982a-55249feb0240

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Filter Set
open scoped Topology
set_option autoImplicit false

/-- A stable exponential-supremum scaling identity and time-only power law
force the ascending ladder height's pure power at zero time discount. -/
theorem solution (κ : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (alpha rho c : ℝ)
    (ha : 0 < alpha) (hc : 0 < c)
    (hL : ∀ s : ℝ, 0 < s → 0 < L s)
    (hRatio : ∀ q l : ℝ, 0 < q → 0 < l →
      κ q l * L (l * q ^ (-(1/alpha))) = c * q ^ rho)
    (hBoundary : ∀ l : ℝ, 0 < l →
      Tendsto (fun q => κ q l) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (κ 0 l))) :
    ∀ l : ℝ, 0 < l → κ 0 l = l ^ (alpha*rho) * κ 0 1 := by
  intro l hl
  let r := l ^ alpha
  have hr : 0 < r := Real.rpow_pos_of_pos hl _
  let m := l ^ (alpha*rho)
  have hm : 0 < m := Real.rpow_pos_of_pos hl _
  have hHom (q : ℝ) (hq : 0 < q) : κ q l = m * κ (q/r) 1 := by
    have hqr : 0 < q/r := div_pos hq hr
    have hrp : r ^ (-(1/alpha)) = l⁻¹ := by
      unfold r
      rw [← Real.rpow_mul hl.le, show alpha * (-(1/alpha)) = -(1:ℝ) by
        field_simp [ha.ne'], Real.rpow_neg_one]
    have hArg : (q/r) ^ (-(1/alpha)) = l * q ^ (-(1/alpha)) := by
      rw [Real.div_rpow hq.le hr.le,hrp]
      field_simp [hl.ne']
      <;> ring
    have hrm : r ^ rho = m := by
      unfold r m
      rw [Real.rpow_mul hl.le]
    have he1 := hRatio q l hq hl
    have he2 := hRatio (q/r) 1 hqr (by norm_num)
    rw [one_mul,hArg,Real.div_rpow hq.le hr.le,hrm] at he2
    have mulH : 0 < L (l * q ^ (-(1 / alpha))) :=
      hL _ (mul_pos hl (Real.rpow_pos_of_pos hq _))
    apply mul_right_cancel₀ mulH.ne'
    calc
      κ q l * L (l * q ^ (-(1 / alpha))) = c * q ^ rho := he1
      _ = m * (c * (q ^ rho / m)) := by field_simp [hm.ne']
      _ = (m * κ (q/r) 1) * L (l * q ^ (-(1 / alpha))) := by rw [← he2]; ring
  have hMap : Tendsto (fun q : ℝ => q/r) (𝓝[Ioi (0:ℝ)] 0) (𝓝[Ioi (0:ℝ)] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have ht : ContinuousAt (fun q : ℝ => q/r) (0:ℝ) := continuousAt_id.div_const r
      have he := ht.tendsto.mono_left (show 𝓝[Ioi (0:ℝ)] 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)
      simpa only [zero_div] using he
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact div_pos hq hr
  have hR : Tendsto (fun q => m * κ (q/r) 1) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (m * κ 0 1)) := tendsto_const_nhds.mul ((hBoundary 1 (by norm_num)).comp hMap)
  have hF : (fun q => κ q l) =ᶠ[𝓝[Ioi (0:ℝ)] 0] (fun q => m * κ (q/r) 1) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact hHom q hq
  have hNe : (𝓝[Ioi (0:ℝ)] 0).NeBot := by
    first | infer_instance | exact nhdsGT_neBot _
  exact tendsto_nhds_unique (hBoundary l hl) (hR.congr' hF.symm)
