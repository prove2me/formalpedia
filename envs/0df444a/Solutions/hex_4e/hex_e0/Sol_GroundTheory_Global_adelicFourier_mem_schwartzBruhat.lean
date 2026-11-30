-- Prove2me | solution 1 for GroundTheory.Global.adelicFourier_mem_schwartzBruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:08:59.126918+00:00
-- url     : https://prove2.me/submissions/0b214bda-f55e-4bcd-ac00-66446f090686

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Theorems.hex_9d.hex_a5.Thm_GroundTheory_Global_schwartzBruhatTensor_mem
import Theorems.hex_e8.hex_22.Thm_GroundTheory_Global_integrable_of_mem_schwartzBruhat
import Theorems.hex_a9.hex_51.Thm_GroundTheory_Global_adelicFourier_add
import Theorems.hex_74.hex_a0.Thm_GroundTheory_Global_adelicFourier_smul
import Theorems.hex_47.hex_c5.Thm_GroundTheory_Global_adelicFourier_zero
import Theorems.hex_0f.hex_fb.Thm_GroundTheory_Global_adelicFourier_schwartzBruhatTensor
import Theorems.hex_f0.hex_e9.Thm_GroundTheory_Global_finiteFourier_mem_finiteSchwartzBruhat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Filter
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K) :
    adelicFourier K F ∈ schwartzBruhat K := by
  induction hF using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨φ, g, hg, rfl⟩ := hG
    rw [adelicFourier_schwartzBruhatTensor]
    exact schwartzBruhatTensor_mem _ (finiteFourier_mem_finiteSchwartzBruhat hg)
  | zero => rw [adelicFourier_zero]; exact zero_mem _
  | add G H hG hH ihG ihH =>
    rw [adelicFourier_add (integrable_of_mem_schwartzBruhat hG)
      (integrable_of_mem_schwartzBruhat hH)]
    exact add_mem ihG ihH
  | smul c G _ ih =>
    rw [adelicFourier_smul]
    exact Submodule.smul_mem _ c ih
end GroundTheory.Global
