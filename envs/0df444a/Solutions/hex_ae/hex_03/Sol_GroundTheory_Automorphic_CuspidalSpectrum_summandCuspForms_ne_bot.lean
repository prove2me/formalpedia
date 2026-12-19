-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.summandCuspForms_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:33:17.055345+00:00
-- url     : https://prove2.me/submissions/2c598241-b271-481a-9246-27d363614f8a

import Mathlib
import Definitions.hex_47.hex_48.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmptyOps
import Definitions.hex_19.hex_d5.Def_GroundTheory_AutomorphicForms_MultiplicityOne_ArchTypeExists
import Definitions.hex_4a.hex_b2.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmpty
import Theorems.hex_f7.hex_f3.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_isZKFinite_of_summand
import Theorems.hex_a8.hex_85.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_cuspForm_of_isZKFinite
import Theorems.hex_02.hex_cb.Thm_GroundTheory_Automorphic_CuspidalSpectrum_toLp_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (V : Submodule ℂ (CuspL2 μ)) [CompleteSpace V]
    (hV : (cuspRepT μ).IsInvariant V) (hirr : ((cuspRepT μ).restrict V hV).IsIrreducible) :
    summandCuspForms V ≠ ⊥ := by
  obtain ⟨e, heV, he0, hZK⟩ := exists_isZKFinite_of_summand μ V hV hirr
  obtain ⟨φ, hφ, hcent⟩ := exists_cuspForm_of_isZKFinite μ e hZK
  have hφe : cuspVecL μ φ = e := toLp_injective μ hφ
  intro hbot
  have hmem : φ ∈ summandCuspForms V := ⟨hcent, show cuspVecL μ φ ∈ V by rw [hφe]; exact heV⟩
  rw [hbot, Submodule.mem_bot] at hmem
  apply he0
  rw [← hφe, hmem, map_zero]
end GroundTheory.Automorphic.CuspidalSpectrum
