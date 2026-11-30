-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.finite_mulSupport_locHeight_finAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:46:55.556193+00:00
-- url     : https://prove2.me/submissions/b3246f83-7398-41e3-ba41-5457b20d3125

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Theorems.hex_86.hex_aa.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_eq_one_of_mem_integralGL
import Theorems.hex_6d.hex_31.Thm_GroundTheory_Automorphic_AdelicGLn_eventually_mem_integralGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (g : AdelicGLn.AdelicGL K n) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) => locHeight (finAt v g)).Finite := by
  have : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite, locHeight (finAt v g) = 1 :=
    (AdelicGLn.eventually_mem_integralGL K n g).mono fun v hv =>
      locHeight_eq_one_of_mem_integralGL (g := finAt v g) hv
  exact Filter.eventually_cofinite.1 this
end GroundTheory.Automorphic.AutomorphicForm
