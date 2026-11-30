-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.archMat_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:01:43.442224+00:00
-- url     : https://prove2.me/submissions/108959b9-0ed3-4412-830d-08de4d079248

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Set Filter Topology Matrix
open scoped NumberField.AdeleRing Classical
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (M : Matrix (Fin n) (Fin n) 𝔸[K]) (i j : Fin n) :
    (archMat K n M : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K)) i j =
      InfiniteAdeleRing.ringEquiv_mixedSpace K ((M i j).1) := rfl
end GroundTheory.Automorphic.CuspidalSpectrum
