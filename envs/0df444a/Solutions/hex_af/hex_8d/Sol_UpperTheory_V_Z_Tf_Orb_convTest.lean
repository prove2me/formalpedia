-- Prove2me | solution 1 for UpperTheory.V.Z.Tf.Orb.convTest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:28:47.941117+00:00
-- url     : https://prove2.me/submissions/b9f1685a-75fe-4889-ad12-11fffdf8c41d

import Definitions.hex_4b.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_QuotFubini
import Definitions.hex_4c.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_ConvTest

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology PositivityTheory.Rg.Tf.Loc UpperTheory.V.Z.Tf.Orb
namespace UpperTheory.V.Z.Tf.Orb
theorem _root_.solution :
    UpperTheory.V.Z.Tf.Orb.ConvTest := by
  intro G _ _ _ _ _ _ _ _ μ hμ a b a1 a2 b1 b2
  constructor
  · have h : conv μ a b = fun x => ∫ y in tsupport a, a y * b (y⁻¹ * x) ∂μ := by
      funext x
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    rw [h]
    haveI : FirstCountableTopology G := inferInstance
    exact continuous_parametric_integral_of_continuous (by fun_prop) a2
  · refine HasCompactSupport.intro (a2.isCompact.mul b2.isCompact) fun x hx => ?_
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    by_contra hne
    exact hx ⟨y, subset_tsupport _ (left_ne_zero_of_mul hne), y⁻¹ * x, subset_tsupport _ (right_ne_zero_of_mul hne), by simp⟩
end UpperTheory.V.Z.Tf.Orb
