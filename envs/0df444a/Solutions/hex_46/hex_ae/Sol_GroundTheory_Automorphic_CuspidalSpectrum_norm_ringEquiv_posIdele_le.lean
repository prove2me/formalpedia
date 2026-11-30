-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.norm_ringEquiv_posIdele_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:05:46.16938+00:00
-- url     : https://prove2.me/submissions/64563a3a-5506-4452-9e26-d55664204111

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Theorems.hex_db.hex_c9.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_ringEquiv_mixedSpace_le
import Theorems.hex_f7.hex_d3.Thm_GroundTheory_Automorphic_Reduction_infiniteProj_posIdele
import Theorems.hex_8d.hex_b0.Thm_GroundTheory_Automorphic_Reduction_norm_posRealToUnits
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj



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
theorem _root_.solution {s : ℝ} (hs : 0 < s) :
    ‖InfiniteAdeleRing.ringEquiv_mixedSpace K ((posIdele (K := K) s hs : 𝔸[K]).1)‖ ≤ s := by
  refine norm_ringEquiv_mixedSpace_le fun w => ?_
  rw [← GroundTheory.Global.IdeleGroup.coe_infiniteProj, infiniteProj_posIdele, norm_posRealToUnits w hs]
end GroundTheory.Automorphic.CuspidalSpectrum
