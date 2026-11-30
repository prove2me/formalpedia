-- Prove2me | solution 1 for GroundTheory.Automorphic.AdelicGLn.finiteRestrictedEquiv_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:20:56.197075+00:00
-- url     : https://prove2.me/submissions/2f2e0e89-9331-4db1-b20f-354ba5cb8ed8

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_03.hex_05.Def_GroundTheory_AutomorphicForms_StrongApproximationSLElementary
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AdelicGLn
variable (K : Type*) [Field K] [NumberField K]
variable (n : ℕ)
variable {K n}
namespace GroundTheory.Automorphic.AdelicGLn
theorem _root_.solution (y : FiniteRestrictedGL K n) (w : HeightOneSpectrum (𝓞 K))
    (a b : Fin n) :
    ((finiteRestrictedEquiv K n).symm y : FiniteAdelicGL K n) a b w =
      (y w : GL (Fin n) (w.adicCompletion K)) a b := by
  rw [← finiteRestrictedEquiv_apply, ContinuousMulEquiv.apply_symm_apply]
end GroundTheory.Automorphic.AdelicGLn
