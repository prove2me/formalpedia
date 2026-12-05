-- Prove2me | solution 1 for GlobalTheory.ScalarExtEig.span_image_inf
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:25:44.263254+00:00
-- url     : https://prove2.me/submissions/e4605527-0db0-4083-a2bd-703d2fd5da7d

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_5e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigAtInfRangeNeBotOfMemSpan
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanImageMaxGenEigenspace
import Theorems.hex_63.hex_fe.Thm_GlobalTheory_ScalarExtEig_finiteDimensional_W
import Theorems.hex_06.hex_a0.Thm_GlobalTheory_ScalarExtEig_finiteDimensional_of_basis
import Theorems.hex_7f.hex_79.Thm_GlobalTheory_ScalarExtEig_finrank_span_image
import Theorems.hex_46.hex_80.Thm_GlobalTheory_ScalarExtEig_span_image_mono
import Theorems.hex_7d.hex_9c.Thm_GlobalTheory_ScalarExtEig_span_image_sup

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
    (hsp : Submodule.span ℂ (Set.range fun k => j (b k)) = ⊤) (U U' : Submodule K V) :
    Submodule.span ℂ (j '' ((U ⊓ U' : Submodule K V) : Set V))
      = Submodule.span ℂ (j '' (U : Set V)) ⊓ Submodule.span ℂ (j '' (U' : Set V)) := by
  haveI := finiteDimensional_of_basis b
  haveI := finiteDimensional_W j b hli hsp
  refine Submodule.eq_of_le_of_finrank_eq
    (le_inf (span_image_mono j inf_le_left) (span_image_mono j inf_le_right)) ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U U'
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ (j '' (U : Set V)))
    (Submodule.span ℂ (j '' (U' : Set V)))
  rw [← span_image_sup] at h2
  simp only [finrank_span_image j b hli hsp] at h2 ⊢
  omega
