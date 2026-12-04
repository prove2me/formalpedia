-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.archExp_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:10:04.210377+00:00
-- url     : https://prove2.me/submissions/742ddee1-d003-43f7-9165-659499a90319

import Mathlib
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
import Theorems.hex_a2.hex_2d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_expG_top_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {Y Z : ArchMatrix K n} (h : Commute Y Z) :
    archExp (Y + Z) = archExp Y * archExp Z := by
  rw [archExp, expG_top_add h, map_mul]
  rfl
end GroundTheory.Automorphic.CuspidalSpectrum
