-- Prove2me | solution 1 for UpperTheory.V.Z.IntegralApplyAeEq.scalSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:24:53.488559+00:00
-- url     : https://prove2.me/submissions/a833f10e-bf94-47f8-a572-a822c3773fbe

import Definitions.hex_ff.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_Carries
import Definitions.hex_99.hex_fd.Def_GroundTheory_AutomorphicForms_TraceNormComp
import Definitions.hex_d8.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_ConvSpec
import Definitions.hex_09.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_KvSpec
import Definitions.hex_78.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_SvSpec
import Definitions.hex_b6.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_AvSpec
import Definitions.hex_bd.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_ScalSpec
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_ee.hex_9a.Thm_UpperTheory_V_Z_IntegralApplyAeEq_avSpec
import Theorems.hex_ff.hex_6f.Thm_UpperTheory_V_Z_IntegralApplyAeEq_convSpec
import Theorems.hex_f8.hex_eb.Thm_UpperTheory_V_Z_IntegralApplyAeEq_kvSpec
import Theorems.hex_fe.hex_6d.Thm_UpperTheory_V_Z_IntegralApplyAeEq_svSpec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic PositivityTheory.Rg.Tf.IntegralApplyAeEq Set Filter Topology UpperTheory.V.Z.IntegralApplyAeEq
open scoped InnerProductSpace FourierTransform ComplexConjugate
namespace UpperTheory.V.Z.IntegralApplyAeEq
theorem _root_.solution :
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V] (φ : ℝ → ℂ), Continuous φ → HasCompactSupport φ → Ker (scal V φ) ∧ (shF V).av φ = conv (scal V φ) ∧ kv (scal V φ) = sv V fun x => φ (-x) := by
  intro V _ _ _ _ φ h1 h2
  have hk : Ker (scal V φ) := ⟨h1.smul continuous_const, h2.smul_right (f' := fun _ => ContinuousLinearMap.id ℂ V)⟩
  refine ⟨hk, ?_, ?_⟩
  · ext1 u
    rw [(((avSpec (shF V)).2.2.2 φ (h1.integrable_of_hasCompactSupport h2)).1 u).2, (convSpec _ hk u).2.2]
    refine integral_congr_ae (Eventually.of_forall fun t => Lp.ext ?_)
    filter_upwards [Lp.coeFn_smul (φ t) (sh V t u), (scal V φ t).coeFn_compLpL (sh V t u)] with x a b
    rw [b]; exact a
  · ext1 e
    have hm : MemLp (fun x => φ (-x)) 2 volume :=
      (h1.comp continuous_neg).memLp_of_hasCompactSupport (h2.comp_homeomorph (Homeomorph.neg ℝ))
    refine Lp.ext ?_
    filter_upwards [((kvSpec _ hk).1 e).1, ((svSpec (V := V)).1 _ hm e).1] with x a b
    rw [a, b]; rfl
end UpperTheory.V.Z.IntegralApplyAeEq
