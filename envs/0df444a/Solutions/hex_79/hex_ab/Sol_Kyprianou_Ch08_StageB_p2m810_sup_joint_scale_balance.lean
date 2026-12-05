-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m810_sup_joint_scale_balance
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:43:35.180934+00:00
-- url     : https://prove2.me/submissions/2655593b-7ad2-486b-8e05-d17e8df51584
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Theorems.hex_3c.hex_a6.Thm_Kyprianou_Ch08_StageB_p2m810_sup_discounted_record_integral
import Theorems.hex_5f.hex_92.Thm_Kyprianou_Ch08_StageB_tilted_Z_right_secant_ratio_limit
import Theorems.hex_17.hex_f7.Thm_Kyprianou_Ch08_StageB_p2m810_sup_impulse_renewal
import Theorems.hex_7b.hex_63.Thm_Kyprianou_Ch08_StageB_p2m810_sup_impulse_convergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem solution :
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
      (W : ℝ → ℝ → ℝ),
      IsFullMomentLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
      HasSourceScaleFamily ψ W →
      ∀ (q θ x a : ℝ), 0 ≤ q → 0 < a → 0 ≤ x → x ≤ a →
      Integrable (fun ω => Real.exp (θ * D.X 1 ω)) P →
      derivWithin (W q) (Ici a) a ≠ 0 →
      let p := q - ψ θ
      let V := tiltedScale θ (W q)
      let Zv := Zscale p V
      (∫ ω, reflectedSupJointPayoff D.X q θ x a ω ∂P) =
        Real.exp (-θ*x) * Zv (a-x) -
          (p * V a + θ * Zv a) *
          (∫ l in Ioi x, ∫ ω, if tauPlus D.X l ω < reflectedSupExit D.X x a ω
          then discountedAt q (tauPlus D.X l ω) else 0 ∂P) := by
  intro Ω mΩ P iP D ψ W hψ hW q θ x a hq ha hx hxa hθ hd p V Zv
  let G := generalisedZ p θ (W q)
  let B := fun n => a + supImpulseSpacing n
  have hstep (n : ℕ) : 0 < supImpulseSpacing n := by
    unfold supImpulseSpacing
    positivity
  have hstep0 : Tendsto supImpulseSpacing atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hB : Tendsto B atTop (𝓝[>] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall (fun n => ?_)⟩
    · simpa [B] using tendsto_const_nhds.add hstep0
    · exact lt_add_of_pos_right a (hstep n)
  have hWc : ContinuousOn (W q) (Ici (0 : ℝ)) := (hW q hq).2.2.2.1
  obtain ⟨hsec, hnz⟩ := tilted_Z_right_secant_ratio_limit (W q) a θ p ha hWc hd
  change Tendsto (fun b => (G b - G a) / (W q b - W q a)) (𝓝[>] a)
    (𝓝 (Real.exp (θ * a) * (p * V a + θ * Zv a) / derivWithin (W q) (Ici a) a)) at hsec
  have hcoarse := (p2m810_sup_impulse_renewal Ω P D ψ W hψ hW 0 θ x a 1
    le_rfl ha hx hxa zero_lt_one hθ).1
  have hconv := p2m810_sup_impulse_convergence Ω P D q θ x a hq ha hx hxa hcoarse
  have hl := ((tendsto_const_nhds (x := G (a - x))).sub ((hsec.comp hB).const_mul (W q (a - x)))).const_mul
    (Real.exp (-θ * a))
  have hlim :
      Tendsto (fun n => ∫ ω, supImpulsePayoff D.X q θ x a (supImpulseSpacing n) ω ∂P)
        atTop (𝓝 (Real.exp (-θ * a) * (G (a - x) -
          W q (a - x) * (Real.exp (θ * a) * (p * V a + θ * Zv a) /
            derivWithin (W q) (Ici a) a)))) := by
    apply hl.congr'
    filter_upwards [hB.eventually hnz] with n hn
    exact ((p2m810_sup_impulse_renewal Ω P D ψ W hψ hW q θ x a (supImpulseSpacing n)
      hq ha hx hxa (hstep n) hθ).2 hn).symm
  have he := tendsto_nhds_unique hconv hlim
  rw [he, p2m810_sup_discounted_record_integral Ω P D ψ W hψ.1 hW q x a hq ha hx hxa hd]
  have hE0 : Real.exp (-θ * a) * Real.exp (θ * a) = 1 := by
    rw [← Real.exp_add, show -θ * a + θ * a = 0 by ring, Real.exp_zero]
  have hE1 : Real.exp (-θ * a) * Real.exp (θ * (a - x)) = Real.exp (-θ * x) := by
    rw [← Real.exp_add, show -θ * a + θ * (a - x) = -θ * x by ring]
  change Real.exp (-θ * a) * (Real.exp (θ * (a - x)) * Zv (a - x) -
      W q (a - x) * (Real.exp (θ * a) * (p * V a + θ * Zv a) /
        derivWithin (W q) (Ici a) a)) = _
  calc
    _ = (Real.exp (-θ * a) * Real.exp (θ * (a - x))) * Zv (a - x) -
        (Real.exp (-θ * a) * Real.exp (θ * a)) *
          ((p * V a + θ * Zv a) * (W q (a - x) / derivWithin (W q) (Ici a) a)) := by ring
    _ = _ := by rw [hE0, hE1, one_mul]
