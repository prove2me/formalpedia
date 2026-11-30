-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.isCompact_closure_vecDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:04:07.719486+00:00
-- url     : https://prove2.me/submissions/198c09a4-8baa-49e7-9455-ada6f4212c10

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Theorems.hex_c6.hex_0a.Thm_GroundTheory_Automorphic_FourierWhittaker_exists_isCompact_superset_vecDomain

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
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution : IsCompact (closure (vecDomain K ι)) := by
  obtain ⟨C, hC, hDC⟩ := exists_isCompact_superset_vecDomain (K := K) (ι := ι)
  exact hC.closure_of_subset hDC
end GroundTheory.Automorphic.FourierWhittaker
