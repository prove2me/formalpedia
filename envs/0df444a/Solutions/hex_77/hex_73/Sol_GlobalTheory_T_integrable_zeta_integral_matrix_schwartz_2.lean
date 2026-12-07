-- Prove2me | solution 2 for GlobalTheory.T.integrable_zeta_integral_matrix_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:12:17.035609+00:00
-- url     : https://prove2.me/submissions/952c2cb8-7e6b-4015-9cfd-da29f32485d3

import Mathlib
import Definitions.hex_ce.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableZetaIntegralMatrixSchwartz
import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_7b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableZetaIntegralMatrixSchwartzStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_47.hex_6e.Thm_GlobalTheory_GJIntegrable_integrable_gjIntegrand
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (n : ℕ) (ν : kˣ →* ℂˣ) (z : ℂ), IsSmU ν → (n : ℝ) - 1 < z.re →
    ∀ φ ∈ SB (Matrix (Fin n) (Fin n) k), Integrable (fun g : GL (Fin n) k => φ g.val * (ν (gdet g) : ℂ) * apow (gdet g) z) (haarVol (KO k (Fin n))) := by
  first | exact @GlobalTheory.GJIntegrable.integrable_gjIntegrand | exact GlobalTheory.GJIntegrable.integrable_gjIntegrand | (intros; apply GlobalTheory.GJIntegrable.integrable_gjIntegrand <;> assumption)
end _root_.GlobalTheory.T
