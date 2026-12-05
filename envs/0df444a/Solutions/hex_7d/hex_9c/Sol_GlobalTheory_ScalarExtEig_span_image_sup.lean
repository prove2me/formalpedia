-- Prove2me | solution 1 for GlobalTheory.ScalarExtEig.span_image_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:52:14.078006+00:00
-- url     : https://prove2.me/submissions/dec66054-ea33-4812-94d3-12ebb15087e4

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_5e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigAtInfRangeNeBotOfMemSpan
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanImageMaxGenEigenspace
import Theorems.hex_60.hex_88.Thm_GlobalTheory_ScalarExtEig_span_image_span
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Col
open GlobalTheory GlobalTheory.ScalarExtEig
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W]
  {σ : K →+* ℂ} (j : V →ₛₗ[σ] W)
namespace GlobalTheory.ScalarExtEig
theorem _root_.solution (U U' : Submodule K V) :
    Submodule.span ℂ (j '' ((U ⊔ U' : Submodule K V) : Set V))
      = Submodule.span ℂ (j '' (U : Set V)) ⊔ Submodule.span ℂ (j '' (U' : Set V)) := by
  rw [← Submodule.span_eq U, ← Submodule.span_eq U', ← Submodule.span_union, span_image_span,
    Set.image_union, Submodule.span_union, span_image_span, span_image_span]
end GlobalTheory.ScalarExtEig
