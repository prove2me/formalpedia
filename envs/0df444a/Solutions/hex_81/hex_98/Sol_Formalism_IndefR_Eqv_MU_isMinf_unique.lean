-- Prove2me | solution 1 for Formalism.IndefR.Eqv.MU.isMinf_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:28:38.220148+00:00
-- url     : https://prove2.me/submissions/c21890a6-5e39-4ebd-9ad8-66ea5770cfed

import Definitions.hex_97.hex_7c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_HaarDensityNeZero
import Definitions.hex_e4.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarScaling_MapEqSelfOfIterate
import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MinfLev
import Definitions.hex_6a.hex_78.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_MinfUniqueP
import Definitions.hex_01.hex_cf.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasUpq
import Theorems.hex_b1.hex_a2.Thm_Formalism_IndefR_Eqv_MU_omegaLeb_unique
import Theorems.hex_fd.hex_a8.Thm_Formalism_IndefR_Eqv_minfDensity_ne_top
import Theorems.hex_02.hex_e1.Thm_Formalism_IndefR_Eqv_minfDensity_ne_zero
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Formalism.BasicNotions
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.MU
namespace Formalism.IndefR.Eqv.MU
theorem _root_.solution {p q : ℕ} {m m' : Measure (UpqT p q)} (h : Lev.IsMinf m) (h' : Lev.IsMinf m') : m' = m := by
  obtain ⟨hm, lam, hlam, hl⟩ := h
  obtain ⟨hm', lam', hlam', hl'⟩ := h'
  rw [omegaLeb_unique hlam hlam'] at hl'
  set k := Measure.haarScalarFactor m' m
  have hs : m' = (k : ENNReal) • m := by
    rw [← ENNReal.smul_def]; exact Measure.isMulLeftInvariant_eq_smul m' m
  have h2 := ENNReal.Tendsto.const_mul hl (Or.inr (ENNReal.coe_ne_top (r := k)))
  have h3 : Tendsto (fun r : ℝ => m' {g | ∃ X ∈ ballU p q r, UpqT.mat g =
      NormedSpace.exp (X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)} / lam (ballU p q r)) (𝓝[>] 0)
      (𝓝 ((k : ENNReal) * Formalism.L2.Theta.minfDensity (p + q))) := by
    refine h2.congr fun r => ?_
    rw [hs, Measure.smul_apply, smul_eq_mul, mul_div_assoc]
  have e := tendsto_nhds_unique hl' h3
  have hk : (k : ENNReal) = 1 :=
    (ENNReal.mul_left_inj (minfDensity_ne_zero (p + q)) (minfDensity_ne_top (p + q))).mp
      (e.symm.trans (one_mul _).symm)
  rw [hs, hk, one_smul]
end Formalism.IndefR.Eqv.MU
