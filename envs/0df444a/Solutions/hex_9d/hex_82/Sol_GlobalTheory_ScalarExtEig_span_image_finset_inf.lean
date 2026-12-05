-- Prove2me | solution 1 for GlobalTheory.ScalarExtEig.span_image_finset_inf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:27:43.652515+00:00
-- url     : https://prove2.me/submissions/708f38d7-0294-48fd-a3a7-7c90fcdc228c

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_5e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigAtInfRangeNeBotOfMemSpan
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanImageMaxGenEigenspace
import Theorems.hex_aa.hex_2c.Thm_GlobalTheory_ScalarExtEig_span_image_inf
import Theorems.hex_82.hex_f1.Thm_GlobalTheory_ScalarExtEig_span_image_top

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
variable {ι : Type} [Finite ι] (b : Module.Basis ι K V)
theorem solution (hli : LinearIndependent ℂ (fun k => j (b k)))
    (hsp : Submodule.span ℂ (Set.range fun k => j (b k)) = ⊤) {I : Type} (U : I → Submodule K V)
    (F : Finset I) :
    Submodule.span ℂ (j '' ((F.inf U : Submodule K V) : Set V))
      = F.inf (fun i => Submodule.span ℂ (j '' (U i : Set V))) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.inf_empty]; exact span_image_top j b hsp
  | insert i F hi ih => rw [Finset.inf_insert, Finset.inf_insert, span_image_inf j b hli hsp, ih]
