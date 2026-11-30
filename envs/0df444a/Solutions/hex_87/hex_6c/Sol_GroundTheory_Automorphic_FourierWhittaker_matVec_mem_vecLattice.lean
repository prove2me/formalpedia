-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.matVec_mem_vecLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:05:19.520138+00:00
-- url     : https://prove2.me/submissions/44683a63-27a7-40c0-a398-0a18b1464a48

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Theorems.hex_e7.hex_06.Thm_GroundTheory_Automorphic_FourierWhittaker_mem_vecLattice
import Theorems.hex_2f.hex_c7.Thm_GroundTheory_Automorphic_FourierWhittaker_algebraMap_mem_vecLattice
import Theorems.hex_4a.hex_c5.Thm_GroundTheory_Automorphic_FourierWhittaker_matVec_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι]
variable {K ι}
variable [DecidableEq ι]
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (M : Matrix ι ι K) {x : ι → 𝔸[K]} (hx : x ∈ vecLattice K ι) :
    matVec M x ∈ vecLattice K ι := by
  obtain ⟨ξ, hξ⟩ := mem_vecLattice.1 hx
  rw [← hξ, matVec_algebraMap]
  exact algebraMap_mem_vecLattice _
end GroundTheory.Automorphic.FourierWhittaker
