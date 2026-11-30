-- Prove2me | solution 1 for GroundTheory.Automorphic.AdelicGLn.rationalFiniteSL_le_finiteSL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:20:07.662497+00:00
-- url     : https://prove2.me/submissions/6bd53238-3119-4687-9707-43823e3f967b

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_03.hex_05.Def_GroundTheory_AutomorphicForms_StrongApproximationSLElementary
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Theorems.hex_49.hex_5c.Thm_GroundTheory_Automorphic_AdelicGLn_det_finiteDiagonal
import Theorems.hex_8b.hex_79.Thm_GroundTheory_Automorphic_AdelicGLn_mem_finiteSL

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
namespace GroundTheory.Automorphic.AdelicGLn
theorem _root_.solution : rationalFiniteSL K n ≤ finiteSL K n := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [mem_finiteSL, det_finiteDiagonal, MonoidHom.mem_ker.1 hγ, map_one]
end GroundTheory.Automorphic.AdelicGLn
