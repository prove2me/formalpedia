-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:17:49.752176+00:00
-- url     : https://prove2.me/submissions/cd6b6a65-242d-42f9-af50-8ed97f20f691

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.HeightsOnQuotientLemmas
theorem _root_.solution (a b a' b' : ℝ) (z : P) (hw : (a : ℂ) * z.1 + b ≠ 0) (hw' : (a' : ℂ) * z.1 + b' ≠ 0) :
    |z.1.im| / ‖(a : ℂ) * z.1 + b‖ ^ 2 * (|z.1.im| / ‖(a' : ℂ) * z.1 + b'‖ ^ 2) * (a * b' - b * a') ^ 2 ≤ 1 := by
  have key : |z.1.im| * |a * b' - b * a'| ≤ ‖(a : ℂ) * z.1 + b‖ * ‖(a' : ℂ) * z.1 + b'‖ := by
    have e : (((a : ℂ) * z.1 + b) * conj ((a' : ℂ) * z.1 + b')).im = (a * b' - b * a') * z.1.im := by
      simp [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    calc |z.1.im| * |a * b' - b * a'| = |(((a : ℂ) * z.1 + b) * conj ((a' : ℂ) * z.1 + b')).im| := by
          rw [e, abs_mul, mul_comm]
      _ ≤ ‖((a : ℂ) * z.1 + b) * conj ((a' : ℂ) * z.1 + b')‖ := Complex.abs_im_le_norm _
      _ = _ := by rw [norm_mul, Complex.norm_conj]
  have p1 := norm_pos_iff.2 hw
  have p2 := norm_pos_iff.2 hw'
  have k2 := pow_le_pow_left₀ (by positivity) key 2
  rw [← sq_abs (a * b' - b * a'), div_mul_div_comm, div_mul_eq_mul_div, div_le_one (by positivity)]
  calc |z.1.im| * |z.1.im| * |a * b' - b * a'| ^ 2 = (|z.1.im| * |a * b' - b * a'|) ^ 2 := by ring
    _ ≤ (‖(a : ℂ) * z.1 + b‖ * ‖(a' : ℂ) * z.1 + b'‖) ^ 2 := k2
    _ = _ := by ring
end UpperTheory.Esk.HeightsOnQuotientLemmas
