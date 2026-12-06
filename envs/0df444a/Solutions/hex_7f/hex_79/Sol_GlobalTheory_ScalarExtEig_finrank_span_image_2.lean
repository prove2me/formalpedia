-- Prove2me | solution 2 for GlobalTheory.ScalarExtEig.finrank_span_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:45:54.491384+00:00
-- url     : https://prove2.me/submissions/fe0ee494-8fbc-4fa3-9534-ded106cd8dce

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_5e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigAtInfRangeNeBotOfMemSpan
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanImageMaxGenEigenspace
import Theorems.hex_60.hex_88.Thm_GlobalTheory_ScalarExtEig_span_image_span
import Theorems.hex_06.hex_a0.Thm_GlobalTheory_ScalarExtEig_finiteDimensional_of_basis
import Theorems.hex_c9.hex_f5.Thm_GlobalTheory_ScalarExtEig_linearIndependent_comp
import Theorems.hex_31.hex_49.Thm_Formalism_DivisionValues_StepBAux_span_image
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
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
variable {ι : Type} [Finite ι] (b : Module.Basis ι K V)
namespace GlobalTheory.ScalarExtEig
theorem _root_.solution (hli : LinearIndependent ℂ (fun k => j (b k)))
    (hsp : Submodule.span ℂ (Set.range fun k => j (b k)) = ⊤) (U : Submodule K V) :
    Module.finrank ℂ (Submodule.span ℂ (j '' (U : Set V))) = Module.finrank K U := by
  haveI := finiteDimensional_of_basis b
  let bU := Module.finBasis K U
  have hu : LinearIndependent K (fun i => (bU i : V)) :=
    bU.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hspan : Submodule.span K (Set.range fun i => (bU i : V)) = U := by
    have : (Set.range fun i => (bU i : V)) = U.subtype '' Set.range bU := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, bU.span_eq, Submodule.map_subtype_top]
  have h2 : Submodule.span ℂ (j '' (U : Set V))
      = Submodule.span ℂ (Set.range fun i => j (bU i : V)) := by
    conv_lhs => rw [← hspan]
    rw [span_image_span, ← Set.range_comp]; rfl
  rw [h2, finrank_span_eq_card (linearIndependent_comp j b hli hsp hu), Fintype.card_fin]
end GlobalTheory.ScalarExtEig
