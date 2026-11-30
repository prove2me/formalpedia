-- Prove2me | solution 1 for GroundTheory.Automorphic.GJMatrix.schwartzBruhatPi_eq_cosetSpanPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:29:59.388278+00:00
-- url     : https://prove2.me/submissions/6f68e92c-8b26-48c6-ab50-4b1d6cfcde9d

import Mathlib
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_3f.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixInfinite
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Theorems.hex_41.hex_80.Thm_GroundTheory_Automorphic_GJMatrix_schwartzBruhatTensorPi_mem
import Theorems.hex_4a.hex_64.Thm_GroundTheory_Automorphic_GJMatrix_schwartzBruhatTensorPi_add
import Theorems.hex_e6.hex_1d.Thm_GroundTheory_Automorphic_GJMatrix_schwartzBruhatTensorPi_smul
import Theorems.hex_b0.hex_22.Thm_GroundTheory_Automorphic_GJMatrix_schwartzBruhatTensorPi_zero
import Theorems.hex_2a.hex_6d.Thm_GroundTheory_Automorphic_GJMatrix_finiteSchwartzBruhatPi_eq_span
import Theorems.hex_f0.hex_48.Thm_GroundTheory_Automorphic_GJMatrix_finiteTensor_mem
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul
import Theorems.hex_a9.hex_48.Thm_GroundTheory_Global_cosetIndicator_mem_finiteSchwartzBruhat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure
  Filter
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.GJMatrix
theorem _root_.solution : schwartzBruhatPi K ι = cosetSpanPi K ι := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨φ, g, hg, rfl⟩
    rw [finiteSchwartzBruhatPi_eq_span] at hg
    induction hg using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨⟨J, b⟩, rfl⟩ := hh
      exact Submodule.subset_span ⟨φ, J, b, rfl⟩
    | zero => rw [schwartzBruhatTensorPi_zero]; exact zero_mem _
    | add g h _ _ ihg ihh => rw [schwartzBruhatTensorPi_add]; exact add_mem ihg ihh
    | smul a g _ ih => rw [schwartzBruhatTensorPi_smul]; exact Submodule.smul_mem _ a ih
  · rintro _ ⟨φ, J, b, rfl⟩
    exact schwartzBruhatTensorPi_mem φ
      (finiteTensor_mem fun i ↦ cosetIndicator_mem_finiteSchwartzBruhat J (b i))
end GroundTheory.Automorphic.GJMatrix
