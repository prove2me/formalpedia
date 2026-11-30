-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.ringEquiv_mul_ringEquiv_idele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:05:11.896005+00:00
-- url     : https://prove2.me/submissions/98e2723b-28e2-4547-ae1a-441cbc3fbf89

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
theorem _root_.solution (u v : GroundTheory.Global.IdeleGroup K) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K ((u : 𝔸[K]).1) *
        InfiniteAdeleRing.ringEquiv_mixedSpace K ((v : 𝔸[K]).1) =
      InfiniteAdeleRing.ringEquiv_mixedSpace K (((u * v : GroundTheory.Global.IdeleGroup K) : 𝔸[K]).1) := by
  rw [← map_mul]
  rfl
end GroundTheory.Automorphic.CuspidalSpectrum
