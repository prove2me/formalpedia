-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WuDec.localRepresentationL2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:22:17.076163+00:00
-- url     : https://prove2.me/submissions/960a6341-45c5-405d-8110-66df67b3cae5

import Mathlib
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_9e.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TensInt
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
import Definitions.hex_c0.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LintegralFinProd
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Theorems.hex_a3.hex_4c.Thm_Formalism_L2_SG_Pf_WuDec_mul_mem_Sloc
import Theorems.hex_1f.hex_6f.Thm_Formalism_L2_SG_Pf_WuDec_norm_Wloc_inv
import Theorems.hex_3d.hex_f5.Thm_Formalism_L2_SG_Pf_WuDec_Nloc_sub
import Theorems.hex_6e.hex_65.Thm_Formalism_L2_SG_Pf_WuDec_Hloc_sub
import Theorems.hex_dc.hex_9b.Thm_Formalism_L2_SG_Pf_WuDec_enorm_Wu
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WuDec
open Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
open Classical
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.WuDec
theorem _root_.solution {μS νl : ∀ v, Measure (Formalism.REAL.UJ (X.B.I.ε v))} {C : ℝ≥0∞} (hQ : QuotWit X u μS νl C)
    (v : InfinitePlace X.B.I.F) :
    ∫⁻ y, ‖X.Wloc u v y‖ₑ ^ 2 ∂(νl v) ≠ 0 ∧ ∫⁻ y, ‖X.Wloc u v y‖ₑ ^ 2 ∂(νl v) ≠ ⊤ := by
  obtain ⟨hC0, hCt, _, hprod⟩ := hQ
  have hinv : ∀ w, ∀ m ∈ Nloc X u w, ∀ h ∈ Hloc X u w, ∀ x,
      ‖X.Wloc u w (m * h * x)‖ₑ ^ 2 = ‖X.Wloc u w x‖ₑ ^ 2 := by
    intro w m hm h hh x
    have hs : m * h ∈ Sloc X u w := mul_mem_Sloc X u w (Nloc_sub X u w hm) (Hloc_sub X u w hh)
    rw [← enorm_norm (X.Wloc u w (m * h * x)), norm_Wloc_inv X u w hs, enorm_norm]
  have h1 := hprod (fun w y => ‖X.Wloc u w y‖ₑ ^ 2) (fun w => ((X.Wloc_cont u w).enorm.measurable.pow_const 2))
    hinv
  have h2 : ∫⁻ x, ∏ w, ‖X.Wloc u w (x w)‖ₑ ^ 2 ∂(X.nuQ u) = 1 := by
    rw [← (X.Wu_spec u).2.2.2.2]
    refine lintegral_congr fun x => ?_
    rw [enorm_Wu, Finset.prod_pow]
  rw [h2] at h1
  set P := ∏ w, ∫⁻ y, ‖X.Wloc u w y‖ₑ ^ 2 ∂(νl w) with hPdef
  have hP0 : P ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; exact zero_ne_one h1.symm
  have hPt : P ≠ ⊤ := by
    intro h; rw [h, ENNReal.mul_top hC0] at h1; exact ENNReal.top_ne_one h1.symm
  have hne : ∀ w, ∫⁻ y, ‖X.Wloc u w y‖ₑ ^ 2 ∂(νl w) ≠ 0 := fun w =>
    (Finset.prod_ne_zero_iff.1 hP0) w (Finset.mem_univ w)
  refine ⟨hne v, fun htop => hPt ?_⟩
  rw [hPdef, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), htop]
  exact ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun w _ => hne w)
end Formalism.L2.SG.Pf.WuDec
