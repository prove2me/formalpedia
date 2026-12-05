-- Prove2me | solution 1 for GlobalTheory.ScalarExtEig.span_image_ker
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:02:40.713978+00:00
-- url     : https://prove2.me/submissions/d85b711d-1625-473d-acf3-fad5e5eab096

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_5e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigAtInfRangeNeBotOfMemSpan
import Definitions.hex_22.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanImageMaxGenEigenspace
import Theorems.hex_63.hex_fe.Thm_GlobalTheory_ScalarExtEig_finiteDimensional_W
import Theorems.hex_06.hex_a0.Thm_GlobalTheory_ScalarExtEig_finiteDimensional_of_basis
import Theorems.hex_7d.hex_af.Thm_GlobalTheory_ScalarExtEig_finrank_W
import Theorems.hex_7f.hex_79.Thm_GlobalTheory_ScalarExtEig_finrank_span_image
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
    (hsp : Submodule.span ℂ (Set.range fun k => j (b k)) = ⊤) (f : Module.End K V)
    (fC : Module.End ℂ W) (hf : ∀ v, j (f v) = fC (j v)) :
    Submodule.span ℂ (j '' (LinearMap.ker f : Set V)) = LinearMap.ker fC := by
  haveI := finiteDimensional_of_basis b
  haveI := finiteDimensional_W j b hli hsp
  have hle : Submodule.span ℂ (j '' (LinearMap.ker f : Set V)) ≤ LinearMap.ker fC := by
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker] at hv ⊢
    rw [← hf, hv, map_zero]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hr : LinearMap.range fC = Submodule.span ℂ (j '' (LinearMap.range f : Set V)) := by
    rw [LinearMap.range_eq_map, ← span_image_top j b hsp, Submodule.map_span, LinearMap.range_eq_map,
      Submodule.map_coe, Set.image_image, Set.image_image]
    simp_rw [hf]
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker fC
  rw [hr, finrank_span_image j b hli hsp, finrank_W j b hli hsp] at h2
  rw [finrank_span_image j b hli hsp]
  omega
