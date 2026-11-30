-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cu_Act_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:16:19.917336+00:00
-- url     : https://prove2.me/submissions/f4527503-8e54-4360-96c1-d4b97c90b54e

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_97.hex_c0.Thm_Formalism_MainNotions_BridgeLemma_one_le_autInst_f
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
attribute [instance] cu_NObj.sN cu_NObj.sNf
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) {t c S : ℝ} (hc : 0 < c) (ht : c * Real.exp (-(1 / (X.I.f : ℝ)) * S) ≤ t) :
    cu.Act X t ≤ cu.Act X c * Real.exp (2 * (X.I.n : ℝ) ^ 2 * S) ^ 2 := by
  have hf : (0 : ℝ) < (X.I.f : ℝ) := by exact_mod_cast one_le_autInst_f X.I
  set u : ℝ := Real.exp (-(1 / (X.I.f : ℝ)) * S) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hcu : 0 < c * u := mul_pos hc hu0
  have h1 : 3 * Real.sqrt (X.I.n : ℝ) / t ^ 2 ≤ 3 * Real.sqrt (X.I.n : ℝ) / c ^ 2 * (1 / u ^ 2) := by
    have e : 3 * Real.sqrt (X.I.n : ℝ) / c ^ 2 * (1 / u ^ 2) = 3 * Real.sqrt (X.I.n : ℝ) / (c * u) ^ 2 := by
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_left₀ hcu.le ht 2
  unfold cu.Act
  refine le_trans (pow_le_pow_left₀ (by have := lt_of_lt_of_le hcu ht; positivity) h1 _) ?_
  rw [mul_pow]
  refine le_of_eq ?_
  congr 1
  rw [hu, one_div, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp
end Formalism.MainNotions.LeviCoordinates
