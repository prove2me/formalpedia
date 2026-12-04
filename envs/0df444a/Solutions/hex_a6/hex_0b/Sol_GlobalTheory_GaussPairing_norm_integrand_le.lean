-- Prove2me | solution 1 for GlobalTheory.GaussPairing.norm_integrand_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:09:17.287764+00:00
-- url     : https://prove2.me/submissions/abcd2dc6-2035-4b63-ab91-89fdcf573f01

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianPairingIntegralContDiffNeZeroDiag
import Theorems.hex_9b.hex_bb.Thm_GlobalTheory_GaussPairing_prod_norm_nonneg
import Theorems.hex_94.hex_3b.Thm_GlobalTheory_GaussPairing_norm_diagProd_le
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.GaussPairing
open Metric Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
omit [MeasurableSpace V] [BorelSpace V]
namespace GlobalTheory.GaussPairing
theorem _root_.solution {B : V →L[ℝ] V →L[ℝ] ℂ} {ε : ℝ} (hB : ∀ x, (B x x).re ≤ -(ε * ‖x‖ ^ 2))
    (ys : List (V →L[ℝ] V →L[ℝ] ℂ)) (x : V) :
    ‖Complex.exp (B x x) * diagProd ys x‖ ≤
      (ys.map (‖·‖)).prod * (‖x‖ ^ (2 * ys.length) * Real.exp (-ε * ‖x‖ ^ 2)) := by
  rw [norm_mul, Complex.norm_exp]
  have h0 := prod_norm_nonneg ys
  calc Real.exp (B x x).re * ‖diagProd ys x‖
      ≤ Real.exp (-ε * ‖x‖ ^ 2) * ((ys.map (‖·‖)).prod * ‖x‖ ^ (2 * ys.length)) :=
        mul_le_mul (Real.exp_le_exp.2 (by linarith [hB x])) (norm_diagProd_le ys x) (norm_nonneg _)
          (Real.exp_pos _).le
    _ = _ := by ring
end GlobalTheory.GaussPairing
