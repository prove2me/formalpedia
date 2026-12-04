-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.UnfoldGL.measurePreserving_conjUnip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:33:13.329605+00:00
-- url     : https://prove2.me/submissions/88682879-72c4-48a7-991f-f7b3bc5885a3

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
import Definitions.hex_b6.hex_62.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldRank
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_ef.hex_c2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldSetup
import Theorems.hex_89.hex_87.Thm_GroundTheory_Automorphic_GJGlobal_UnfoldGL_conjUnip_mem_unipLattice
import Theorems.hex_74.hex_e4.Thm_GroundTheory_Automorphic_AutomorphicForm_isAddFundamentalDomain_unipFundamentalDomain
import Theorems.hex_fa.hex_34.Thm_GroundTheory_Automorphic_AutomorphicForm_measurableSet_unipFundamentalDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function NumberField
open scoped ENNReal NNReal NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.UnfoldGL
open Reduction AutomorphicForm RightCosetSpace RankDecomp CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal.UnfoldGL
theorem _root_.solution {k : ℕ} {q : normOneGL K n} (hq : q ∈ parabolicOne K n k) :
    MeasurePreserving (conjUnip k q) (unipMeasure K n k) (unipMeasure K n k) :=
  measurePreserving_of_mapsTo_lattice (unipMeasure K n k) isAddFundamentalDomain_unipFundamentalDomain
    measurableSet_unipFundamentalDomain (unipMeasure_unipFundamentalDomain_ne_zero k)
    (unipMeasure_unipFundamentalDomain_ne_top k) (conjUnipEquiv hq)
    (fun _ h => conjUnip_mem_unipLattice hq h) (fun _ h => conjUnip_mem_unipLattice (inv_mem hq) h)
end GroundTheory.Automorphic.GJGlobal.UnfoldGL
