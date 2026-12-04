-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_norm_le_of_mem_cuspForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:56:39.213656+00:00
-- url     : https://prove2.me/submissions/9dea0670-028f-4914-a284-217b1c0e94cc

import Mathlib
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_f1.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusReduction
import Definitions.hex_7a.hex_7b.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsSiegel
import Theorems.hex_b4.hex_48.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_norm_le_height_pow_neg_siegel
import Theorems.hex_59.hex_33.Thm_GroundTheory_Automorphic_Reduction_exists_siegelSet
import Theorems.hex_74.hex_96.Thm_GroundTheory_Automorphic_Reduction_rationalGL_le_normOneGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {φ : AdelicGLn.AdelicGL K n → ℂ}
    (hφ : φ ∈ cuspForms K n) : ∃ C : ℝ, ∀ x ∈ Reduction.normOneGL K n, ‖φ x‖ ≤ C := by
  obtain ⟨ω, hω, hωB, t, ht, hsieg⟩ := Reduction.exists_siegelSet (K := K) n
  obtain ⟨C, hC⟩ := exists_norm_le_height_pow_neg_siegel hφ hω hωB ht 0
  refine ⟨C, fun x hx => ?_⟩
  obtain ⟨γ, hγ⟩ := hsieg x
  obtain ⟨b, hb, a, ⟨ρ, hρ, hs, rfl⟩, kk, hkk, hxe⟩ := hγ
  have hγx : AdelicGLn.diagonal K n γ * x ∈ Reduction.normOneGL K n :=
    mul_mem (Reduction.rationalGL_le_normOneGL ⟨γ, rfl⟩) hx
  have h := hC b hb ρ hρ hs kk hkk _ hγx hxe
  rwa [pow_zero, inv_one, mul_one, hφ.1.isLeftInvariant γ x] at h
end GroundTheory.Automorphic.CuspidalSpectrum
