-- Prove2me | solution 1 for SYK.CLT.Setting.scaledQuadraticGaussianLp_clt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:39:42.91775+00:00
-- url     : https://prove2.me/submissions/81f5f334-a1e3-414c-bb66-8edcd4c74f2a

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_9a.hex_f0.Def_SYK_CLT_Chaos_HigherChaosRemainder
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Definitions.hex_c2.hex_52.Def_SYK_CLT_Chaos_SecondChaos
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_39.hex_ef.Def_SYK_CLT_Chaos_ZeroChaos
public import Definitions.hex_66.hex_4e.Def_SYK_CLT_Quadratic_GaussianQuadraticCLT
public import Definitions.hex_07.hex_23.Def_SYK_Probability_DistributionTransfer
public import Definitions.hex_ea.hex_79.Def_SYK_CLT_Limit_QuadraticBridge
public import Theorems.hex_10.hex_fb.Thm_SYK_CLT_Setting_quadraticGaussianLp_clt
public import Theorems.hex_48.hex_d0.Thm_SYK_CLT_Setting_secondChaosScaledCoefficient_tendsto
public import Theorems.hex_1c.hex_51.Thm_SYK_Probability_tendstoInDistribution_mul_coeff


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace
open SYK.GaussianChaos SYK.Probability
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (hFE : AnnealedInput q S) (β : ℝ) (_hβ : β ≠ 0) :
    TendstoInDistribution
      (fun n (g : InteractionIndex (S.N n) q → ℝ) =>
        (S.fluctuationScale n *
          (β * deriv (fun b => Real.log (S.meanZ b n)) β /
            Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ)))) *
          (quadraticGaussianLp (InteractionIndex (S.N n) q) g))
      atTop
      (fun x : ℝ =>
        (β * deriv hFE.ℓ β * Real.sqrt ((q.factorial : ℝ) / 2)) * x)
      (fun n => gaussianCouplings (InteractionIndex (S.N n) q))
      (gaussianReal 0 1) := by
  exact tendstoInDistribution_mul_coeff
    (fun n => gaussianCouplings (InteractionIndex (S.N n) q))
    (gaussianReal 0 1)
    (fun n => (quadraticGaussianLp (InteractionIndex (S.N n) q) :
      (InteractionIndex (S.N n) q → ℝ) → ℝ))
    (fun x : ℝ => x) S.quadraticGaussianLp_clt
    (fun n => S.fluctuationScale n *
      (β * deriv (fun b => Real.log (S.meanZ b n)) β /
        Real.sqrt (2 * (Nat.choose (S.N n) q : ℝ))))
    (β * deriv hFE.ℓ β * Real.sqrt ((q.factorial : ℝ) / 2))
    (S.secondChaosScaledCoefficient_tendsto hFE β)
end Setting
end SYK.CLT
