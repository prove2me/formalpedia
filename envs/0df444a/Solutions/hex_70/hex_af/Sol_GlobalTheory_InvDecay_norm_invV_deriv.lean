-- Prove2me | solution 1 for GlobalTheory.InvDecay.norm_invV_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:53:12.382214+00:00
-- url     : https://prove2.me/submissions/a4b9b8d1-39ba-4add-b1af-24fb16f07f86

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrandPeriodic
import Definitions.hex_0c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseAdelicThetaTransformRapidDecay

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.InvDecay
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.InvDecay
theorem _root_.solution {N : ℕ} [Invertible (2 : AF F)] {ψ : AddChar (AF F) ℂ} {lam : InfinitePlace F → ℝ}
    {ν : Measure (AF F)} {𝓓 : Set (Fin N → AF F)} {f f' : VA F N → ℂ}
    (l : Fin N) (w₀ : {w : InfinitePlace F // w.IsReal}) (z : Fin N → AF F)
    (h : invV ψ ν 𝓓 f' z =
      (((2 * Real.pi * (lam w₀.1 * rc w₀ (fstA F (z l)))) : ℝ) * Complex.I) * invV ψ ν 𝓓 f z) :
    ‖invV ψ ν 𝓓 f' z‖ = 2 * Real.pi * |lam w₀.1| * |rc w₀ (fstA F (z l))| * ‖invV ψ ν 𝓓 f z‖ := by
  rw [h, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_mul]
  ring
end GlobalTheory.InvDecay
