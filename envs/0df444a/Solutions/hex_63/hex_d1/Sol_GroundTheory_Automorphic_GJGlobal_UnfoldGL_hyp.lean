-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.UnfoldGL.hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:00:26.787533+00:00
-- url     : https://prove2.me/submissions/fadbc60f-1477-4697-a608-e9d2ea25a3a6

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
import Definitions.hex_b6.hex_62.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldRank
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_ef.hex_c2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldSetup
import Theorems.hex_c6.hex_45.Thm_GroundTheory_Automorphic_GJGlobal_UnfoldGL_unipOne_injective
import Theorems.hex_b1.hex_ac.Thm_GroundTheory_Automorphic_GJGlobal_UnfoldGL_conj_unipOne
import Theorems.hex_89.hex_87.Thm_GroundTheory_Automorphic_GJGlobal_UnfoldGL_conjUnip_mem_unipLattice
import Theorems.hex_70.hex_e1.Thm_GroundTheory_Automorphic_GJGlobal_UnfoldGL_measurePreserving_conjUnip
import Theorems.hex_a5.hex_0c.Thm_GroundTheory_Automorphic_GJGlobal_UnfoldGL_unipOne_mem_parabolicOne
import Theorems.hex_74.hex_e4.Thm_GroundTheory_Automorphic_AutomorphicForm_isAddFundamentalDomain_unipFundamentalDomain
import Theorems.hex_fa.hex_34.Thm_GroundTheory_Automorphic_AutomorphicForm_measurableSet_unipFundamentalDomain
import Theorems.hex_a7.hex_1d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_unipOne_add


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
theorem _root_.solution (k : ℕ) :
    Unfold.Hyp (unipMeasure K n k) (unipOne K n k) (unipLattice K n k) (unipFundamentalDomain K n k)
      (parabolicOne K n k) (fundamentalDomain (parabolicOne K n k)) (conjUnip k) where
  map_add := unipOne_add k
  injective := unipOne_injective k
  measurable := (continuous_unipOne k).measurable
  isAddFundamentalDomain := isAddFundamentalDomain_unipFundamentalDomain
  measurableSet_D := measurableSet_unipFundamentalDomain
  measurableSet_E := measurableSet_fundamentalDomain _
  existsUnique := existsUnique_smul_mem_fundamentalDomain _
  mem := fun _ hξ => unipOne_mem_parabolicOne hξ
  conj := fun _ hq Z => conj_unipOne hq Z
  mapsTo := fun _ hq _ hξ => conjUnip_mem_unipLattice hq hξ
  measurePreserving := fun _ hq => measurePreserving_conjUnip hq
end GroundTheory.Automorphic.GJGlobal.UnfoldGL
