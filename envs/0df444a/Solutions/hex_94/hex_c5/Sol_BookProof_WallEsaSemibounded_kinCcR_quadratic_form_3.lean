-- Prove2me | solution 3 for BookProof.WallEsaSemibounded.kinCcR_quadratic_form
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-20T10:51:36.239768+00:00
-- url     : https://prove2.me/submissions/3cf8024e-7ddb-4c51-b276-b40a219fd8fb

-- Generated from ChapterWallEsaSemibounded.lean — solution of BookProof.WallEsaSemibounded.kinCcR_quadratic_form
import Mathlib
import Definitions.hex_56.hex_16.Def_ChapterWallEsaSemibounded
import Theorems.hex_67.hex_82.Thm_BookProof_WallEsaSemibounded_integral_conj_neg_deriv2_mul
import Theorems.hex_75.hex_d4.Thm_BookProof_ScalaronWallEsa_kinOpR_apply
import Theorems.hex_3f.hex_af.Thm_BookProof_StrichartzWave_inner_toLp_left
import Theorems.hex_e8.hex_71.Thm_BookProof_StrichartzWave_opL2_apply
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Theorems.hex_b1.hex_cd.Thm_BookProof_ScalaronEsa_ccEquiv_coe
open BookProof.WallEsaSemibounded











open MeasureTheory SchwartzMap
open BookProof.FarisLavine BookProof.StrichartzWave BookProof.ScalaronEsa
open BookProof.ScalaronWallEsa

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

set_option maxHeartbeats 1000000 in
theorem solution (f : ccSchwartz ℝ) :
    (inner ℂ (kinCcR (ccEquiv ℝ f))
        ((ccEquiv ℝ f : ccDomain ℝ) : Lp ℂ 2 (volume : Measure ℝ)) : ℂ)
      = ((∫ x, ‖deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by

  have hincl : Submodule.inclusion (ccDomain_le_schwartzDomain (E := ℝ)) (ccEquiv ℝ f)
      = schwartzEquiv ℝ (f : 𝓢(ℝ, ℂ)) := Subtype.ext rfl
  have hkin : kinCcR (ccEquiv ℝ f)
      = (kinOpR (f : 𝓢(ℝ, ℂ))).toLp 2 (volume : Measure ℝ) := by
    simp only [kinCcR, LinearMap.coe_comp, Function.comp_apply, hincl, opL2_apply]
  rw [hkin, ccEquiv_coe, inner_toLp_left]
  rw [show (∫ x, (starRingEnd ℂ) ((kinOpR (f : 𝓢(ℝ, ℂ))) x)
        * ((f : 𝓢(ℝ, ℂ)).toLp 2 (volume : Measure ℝ) : ℝ → ℂ) x)
      = ∫ x, (starRingEnd ℂ) (-deriv (deriv ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) x)
          * ((f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) x from ?_]
  · exact integral_conj_neg_deriv2_mul _ ((f : 𝓢(ℝ, ℂ)).smooth 2) f.2
  refine integral_congr_ae ?_
  filter_upwards [(f : 𝓢(ℝ, ℂ)).coeFn_toLp 2 (volume : Measure ℝ)] with x hx
  rw [hx, kinOpR_apply]
