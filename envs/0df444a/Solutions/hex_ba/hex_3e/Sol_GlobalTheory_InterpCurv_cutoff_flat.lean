-- Prove2me | solution 1 for GlobalTheory.InterpCurv.cutoff_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:33:25.184245+00:00
-- url     : https://prove2.me/submissions/9d4e2761-2e23-42c0-b0cb-8ee9078df5ee

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
import Definitions.hex_42.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightProfileDerivFormulaStatement
import Definitions.hex_ff.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffDerivBoundStatement
import Definitions.hex_d4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticDerivBoundsStatement
import Definitions.hex_cc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightProfileDerivBoundsStatement
import Definitions.hex_c2.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogRadiusDelNormBoundStatement
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticParameterBoundsOfDensityStatement
import Definitions.hex_7c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricGradientFormBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpCurv
namespace GlobalTheory.InterpCurv
theorem _root_.solution {χ : ℝ → ℝ} (hχ : IsCutoff χ) {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2) :
    χ y = 1 ∧ deriv χ y = 0 ∧ deriv (deriv χ) y = 0 := by
  have hev : χ =ᶠ[𝓝 y] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds hy0 hy2] with x hx
    exact hχ.eq_one x ⟨hx.1.le, hx.2.le⟩
  have hd : deriv χ =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hev.eventually_nhds] with x hx
    have hx' : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := hx
    rw [hx'.deriv_eq, deriv_const]
  exact ⟨hev.self_of_nhds, by rw [hev.deriv_eq, deriv_const], by rw [hd.deriv_eq, deriv_const]⟩
end GlobalTheory.InterpCurv
