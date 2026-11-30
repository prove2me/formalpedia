-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.b_two_v_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:28:03.708862+00:00
-- url     : https://prove2.me/submissions/f61ab77f-94b8-46c6-9ea5-dc79a3339992

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_00.hex_8a.Thm_Formalism_MainNotions_flipTwoThree_b_one_le_f
import Theorems.hex_61.hex_6a.Thm_Formalism_MainNotions_flipTwoThree_b_finrank_host
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : D7) : (2 * D.host.v) ^ (2 * D.R.f) = |(discr D.host.E : ℝ)| := by
  have h : (0 : ℝ) ≤ |(discr D.host.E : ℝ)| := abs_nonneg _
  have hf : ((2 * D.R.f : ℕ) : ℝ) ≠ 0 := by
    have := b_one_le_f D
    exact_mod_cast (by omega : 2 * D.R.f ≠ 0)
  unfold Host.v Host.rdE
  rw [b_finrank_host, mul_div_cancel₀ _ (two_ne_zero), ← Real.rpow_natCast, ← Real.rpow_mul h,
    one_div_mul_cancel hf, Real.rpow_one]
end Formalism.MainNotions.flipTwoThree
