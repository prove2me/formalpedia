-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.adelicChar_pair_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:07:23.785479+00:00
-- url     : https://prove2.me/submissions/2845acf4-bf5d-45f3-8160-ba0c3f95d831

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
import Theorems.hex_ba.hex_69.Thm_GroundTheory_Automorphic_FourierWhittaker_pair_algebraMap
import Theorems.hex_e7.hex_06.Thm_GroundTheory_Automorphic_FourierWhittaker_mem_vecLattice
import Theorems.hex_be.hex_4b.Thm_GroundTheory_Global_adelicChar_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing FourierTransform
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (ξ : ι → K) {x : ι → 𝔸[K]} (hx : x ∈ vecLattice K ι) :
    GroundTheory.Global.adelicChar K (pair ξ x) = 1 := by
  obtain ⟨η, rfl⟩ := mem_vecLattice.1 hx
  rw [pair_algebraMap, GroundTheory.Global.adelicChar_algebraMap]
end GroundTheory.Automorphic.FourierWhittaker
