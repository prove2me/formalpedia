-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.analyticOnNhd_shiftCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:08:51.169714+00:00
-- url     : https://prove2.me/submissions/ed11c0b3-42ea-4230-b7c9-96d363b573b7

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
import Theorems.hex_13.hex_b9.Thm_GroundTheory_Automorphic_Sobolev_analyticOnNhd_coord
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {Ω : Set 𝔼} {c : 𝔼 → 𝔼} (hc : AnalyticOnNhd ℝ c Ω) (m : ℕ)
    {a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ} (ha : ∀ k J, AnalyticOnNhd ℝ (a k J) Ω) :
    ∀ (k : ℕ) (J : Fin k → Fin n), AnalyticOnNhd ℝ (shiftCoeff c m a k J) Ω
  | 0, J => by
      have e : shiftCoeff c m a 0 J = fun _ => 0 := by funext x; simp [shiftCoeff]
      rw [e]; exact analyticOnNhd_const
  | k + 1, J => by
      by_cases hk : k ≤ m
      · have e : shiftCoeff c m a (k + 1) J =
            fun x => ((c x (J 0) : ℝ) : ℂ) * a k (Fin.tail J) x := by
          funext x; simp [shiftCoeff, hk]
        rw [e]; exact (analyticOnNhd_coord hc (J 0)).mul (ha k _)
      · have e : shiftCoeff c m a (k + 1) J = fun _ => 0 := by funext x; simp [shiftCoeff, hk]
        rw [e]; exact analyticOnNhd_const
end GroundTheory.Automorphic.Sobolev
