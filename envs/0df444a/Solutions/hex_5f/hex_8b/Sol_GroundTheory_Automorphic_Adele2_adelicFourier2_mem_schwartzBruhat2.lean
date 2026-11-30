-- Prove2me | solution 1 for GroundTheory.Automorphic.Adele2.adelicFourier2_mem_schwartzBruhat2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:50:52.684078+00:00
-- url     : https://prove2.me/submissions/1877dcfe-3015-4dd5-be58-30f77015f776

import Mathlib
import Definitions.hex_01.hex_be.Def_GroundTheory_AutomorphicForms_GL2_SummableNormIffAndTsumEqCoset2
import Definitions.hex_36.hex_e7.Def_GroundTheory_AutomorphicForms_GL2_ExistsForallAddEqOfMemFiniteSchwartzBruhat2
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Theorems.hex_8c.hex_f3.Thm_GroundTheory_Automorphic_Adele2_schwartzBruhatTensor2_mem
import Theorems.hex_26.hex_55.Thm_GroundTheory_Automorphic_Adele2_integrable_of_mem_schwartzBruhat2
import Theorems.hex_60.hex_09.Thm_GroundTheory_Automorphic_Adele2_adelicFourier2_add
import Theorems.hex_5f.hex_89.Thm_GroundTheory_Automorphic_Adele2_adelicFourier2_smul
import Theorems.hex_a8.hex_36.Thm_GroundTheory_Automorphic_Adele2_adelicFourier2_zero
import Theorems.hex_fe.hex_ee.Thm_GroundTheory_Automorphic_Adele2_adelicFourier2_schwartzBruhatTensor2
import Theorems.hex_dc.hex_2a.Thm_GroundTheory_Automorphic_Adele2_finiteFourier2_mem
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open GroundTheory.Global NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Filter
  Matrix
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.Adele2
theorem _root_.solution {F : (Fin 2 → 𝔸[K]) → ℂ}
    (hF : F ∈ schwartzBruhat2 K) : adelicFourier2 K F ∈ schwartzBruhat2 K := by
  induction hF using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨φ, g, hg, rfl⟩ := hG
    rw [adelicFourier2_schwartzBruhatTensor2]
    exact schwartzBruhatTensor2_mem _ (finiteFourier2_mem hg)
  | zero => rw [adelicFourier2_zero]; exact zero_mem _
  | add G H hG hH ihG ihH =>
    rw [adelicFourier2_add (integrable_of_mem_schwartzBruhat2 hG)
      (integrable_of_mem_schwartzBruhat2 hH)]
    exact add_mem ihG ihH
  | smul c G _ ih =>
    rw [adelicFourier2_smul]
    exact Submodule.smul_mem _ c ih
end GroundTheory.Automorphic.Adele2
