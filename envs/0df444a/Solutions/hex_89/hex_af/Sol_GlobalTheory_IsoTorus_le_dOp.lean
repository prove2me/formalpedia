-- Prove2me | solution 1 for GlobalTheory.IsoTorus.le_dOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:50:57.173218+00:00
-- url     : https://prove2.me/submissions/4d802a0b-9157-4430-b0c7-87ffed6358ce

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.IsoTorus
variable {n : ℕ}
namespace GlobalTheory.IsoTorus
theorem _root_.solution {g P : Matrix (Fin n) (Fin n) ℂ} {s : ℝ} (hP : P ≠ 0)
    (h : g * P = Complex.exp s • P ∨ P * g = Complex.exp s • P) : s ≤ dOp g := by
  have hPn : 0 < ‖P‖ := norm_pos_iff.mpr hP
  have he : ‖Complex.exp (s : ℂ)‖ = Real.exp s := by rw [Complex.norm_exp, Complex.ofReal_re]
  have key : Real.exp s * ‖P‖ ≤ ‖g‖ * ‖P‖ := by
    rcases h with h | h
    · calc Real.exp s * ‖P‖ = ‖Complex.exp (s : ℂ) • P‖ := by rw [norm_smul, he]
        _ = ‖g * P‖ := by rw [h]
        _ ≤ ‖g‖ * ‖P‖ := norm_mul_le _ _
    · calc Real.exp s * ‖P‖ = ‖Complex.exp (s : ℂ) • P‖ := by rw [norm_smul, he]
        _ = ‖P * g‖ := by rw [h]
        _ ≤ ‖P‖ * ‖g‖ := norm_mul_le _ _
        _ = ‖g‖ * ‖P‖ := mul_comm _ _
  have hle : Real.exp s ≤ ‖g‖ := le_of_mul_le_mul_right key hPn
  have hg : 0 < ‖g‖ := lt_of_lt_of_le (Real.exp_pos s) hle
  show s ≤ Real.log ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin g)‖
  exact (Real.le_log_iff_exp_le hg).mpr hle
end GlobalTheory.IsoTorus
