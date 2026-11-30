-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.key_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:06:53.116584+00:00
-- url     : https://prove2.me/submissions/dbbac0c0-36f6-4d6f-93a9-b14b38285b74

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
theorem _root_.solution {A B X K a : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hX : 1 ≤ X) (hK : 0 < K) (ha : 0 ≤ a)
    (h : X ≤ K * (A * B)) :
    A ^ (-a) * B ^ (-a) ≤ K ^ (a / 2) * (A ^ (-(a / 2)) * X ^ (-(a / 2))) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hX0 : 0 < X := by linarith
  have eA : A ^ (-a) = A ^ (-(a / 2)) * A ^ (-(a / 2)) := by rw [← Real.rpow_add hA0]; ring_nf
  have eB : B ^ (-a) = B ^ (-(a / 2)) * B ^ (-(a / 2)) := by rw [← Real.rpow_add hB0]; ring_nf
  have eAB : (A * B) ^ (-(a / 2)) = A ^ (-(a / 2)) * B ^ (-(a / 2)) := Real.mul_rpow hA0.le hB0.le
  have h1 : B ^ (-(a / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hB (by linarith)
  have h2 : (A * B) ^ (-(a / 2)) ≤ (X / K) ^ (-(a / 2)) :=
    Real.rpow_le_rpow_of_nonpos (div_pos hX0 hK) (by rw [div_le_iff₀ hK]; linarith) (by linarith)
  have h3 : (X / K) ^ (-(a / 2)) = K ^ (a / 2) * X ^ (-(a / 2)) := by
    rw [Real.div_rpow hX0.le hK.le, Real.rpow_neg hK.le, div_inv_eq_mul, mul_comm]
  have hpA : 0 ≤ A ^ (-(a / 2)) := Real.rpow_nonneg hA0.le _
  have hpB : 0 ≤ B ^ (-(a / 2)) := Real.rpow_nonneg hB0.le _
  calc A ^ (-a) * B ^ (-a) = A ^ (-(a / 2)) * (A * B) ^ (-(a / 2)) * B ^ (-(a / 2)) := by
        rw [eA, eB, eAB]; ring
    _ ≤ A ^ (-(a / 2)) * (A * B) ^ (-(a / 2)) * 1 := by
        gcongr
    _ ≤ A ^ (-(a / 2)) * (X / K) ^ (-(a / 2)) := by rw [mul_one]; gcongr
    _ = K ^ (a / 2) * (A ^ (-(a / 2)) * X ^ (-(a / 2))) := by rw [h3]; ring
end ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
