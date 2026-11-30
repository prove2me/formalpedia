-- Prove2me | solution 1 for PI.UnitaryCorollaryDerivatives.pb_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:02:47.765052+00:00
-- url     : https://prove2.me/submissions/420bb08f-d0f0-4b43-9454-cc1a422460b6

import Definitions.hex_9c.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_PolyBA
import Definitions.hex_52.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_PolyBB
import Theorems.hex_30.hex_e2.Thm_PI_UnitaryCorollaryDerivatives_pb_var
import Theorems.hex_6c.hex_92.Thm_PI_UnitaryCorollaryDerivatives_pb_pow
import Theorems.hex_fb.hex_d1.Thm_PI_UnitaryCorollaryDerivatives_pb_prod
import Theorems.hex_08.hex_96.Thm_PI_UnitaryCorollaryDerivatives_pb_sum
import Theorems.hex_64.hex_02.Thm_PI_UnitaryCorollaryDerivatives_pb_const
import Theorems.hex_d5.hex_1a.Thm_PI_UnitaryCorollaryDerivatives_pb_mono
import Theorems.hex_fc.hex_c2.Thm_PI_UnitaryCorollaryDerivatives_pb_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open PI PI.UnitaryCorollaryDerivatives
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.BetaSesquilinearity
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace PI.UnitaryCorollaryDerivatives
theorem _root_.solution {κ : ℕ} {P : B.Mat k r → ℂ} (hP : IsPolyDeg κ P) : PG (κ : ℝ) P := by
  obtain ⟨q, hq, hPq⟩ := hP
  have hfun : P = fun g => ∑ d ∈ q.support, q.coeff d * ∏ i ∈ d.support, pbVar g i ^ d i := by
    funext g
    rw [hPq g, MvPolynomial.eval_eq]
    rfl
  rw [hfun]
  refine pb_sum q.support (fun d g => q.coeff d * ∏ i ∈ d.support, pbVar g i ^ d i) (fun d hd => ?_)
  have h1 : PG (∑ i ∈ d.support, ((d i : ℕ) : ℝ) * 1) (fun g => ∏ i ∈ d.support, pbVar g i ^ d i) :=
    pb_prod d.support (fun i => ((d i : ℕ) : ℝ) * 1) (fun i g => pbVar g i ^ d i)
      (fun i _ => pb_pow (pb_var i) (d i))
  have h0 : PG 0 (fun _ : B.Mat k r => q.coeff d) := pb_const _
  have h2 := pb_mul h0 h1
  refine pb_mono h2 ?_
  have hdeg : (d.sum fun _ e => e) ≤ κ := (MvPolynomial.le_totalDegree hd).trans hq
  have hs : (∑ i ∈ d.support, ((d i : ℕ) : ℝ) * 1) = ((d.sum fun _ e => e : ℕ) : ℝ) := by
    simp [Finsupp.sum]
  rw [zero_add, hs]
  exact_mod_cast hdeg
end PI.UnitaryCorollaryDerivatives
