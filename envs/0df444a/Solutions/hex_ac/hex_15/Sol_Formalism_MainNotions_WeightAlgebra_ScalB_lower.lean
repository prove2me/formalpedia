-- Prove2me | solution 1 for Formalism.MainNotions.WeightAlgebra.ScalB.lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:26:03.3237+00:00
-- url     : https://prove2.me/submissions/7c81f7e6-c386-4abf-a484-e40f73099322

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightAlgebra
open Formalism.BasicNotions NumberField IsDedekindDomain
attribute [instance] PJ.rF PJ.aF PJ.aFO PJ.stF
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
variable {j : ℕ}
namespace Formalism.MainNotions.WeightAlgebra
namespace ScalB
theorem _root_.solution {large₂ : SizeData₂ D} {X : PJ D B P j} {C1 A1 : ℝ} {S : Scal B} {ka wL wF : WeightFamilies.Wt D j} {T : ℕ}
    (h : ScalB large₂ X C1 A1 S ka wL wF T) (hq : 0 < qq D) (σ : B.KO →+* ℂ) :
    1 ≤ ‖σ (S.sW : B.KO)‖ ∧ (qq D : ℝ) ^ ((DF wL : ℝ) / 2) ≤ ‖σ (S.sW : B.KO)‖ := by
  obtain ⟨hW, -, -, -, hl, -⟩ := h
  obtain ⟨h1, h2⟩ := hl σ
  have hne : (S.sW : B.KO) ≠ 0 := by exact_mod_cast hW
  have hpos : 0 < ‖σ (S.sW : B.KO)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hne)
  refine ⟨?_, ?_⟩
  · by_contra hc
    push_neg at hc
    have := Real.log_neg hpos hc
    linarith
  · have hq' : (0 : ℝ) < (qq D : ℝ) := by exact_mod_cast hq
    rw [Real.rpow_def_of_pos hq']
    calc Real.exp (Real.log (qq D : ℝ) * ((DF wL : ℝ) / 2))
        ≤ Real.exp (Real.log ‖σ (S.sW : B.KO)‖) := by
          apply Real.exp_le_exp.mpr
          rw [mul_comm]
          exact h2
      _ = ‖σ (S.sW : B.KO)‖ := Real.exp_log hpos
end ScalB
end Formalism.MainNotions.WeightAlgebra
