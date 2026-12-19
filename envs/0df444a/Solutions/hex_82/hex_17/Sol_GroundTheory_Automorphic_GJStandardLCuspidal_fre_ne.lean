-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardLCuspidal.fre_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:33:08.076862+00:00
-- url     : https://prove2.me/submissions/50492b24-28a7-4111-a58b-8c7b8acf0b46

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
import Theorems.hex_c4.hex_7a.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_fre_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open AutomorphicForm AdelicGLn GLnLocal
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open Classical
namespace GroundTheory.Automorphic.GJStandardLCuspidal
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (x : GL (Fin n) (v.adicCompletion K))
    {w : HeightOneSpectrum (𝓞 K)} (hw : w ≠ v) :
    finiteRestrictedEquiv K n (localEmbedding v x) w = 1 := by
  rw [fre_pi, Pi.mulSingle_eq_of_ne hw]
end GroundTheory.Automorphic.GJStandardLCuspidal
