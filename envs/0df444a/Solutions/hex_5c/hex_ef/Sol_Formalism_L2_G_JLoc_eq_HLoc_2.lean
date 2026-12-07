-- Prove2me | solution 2 for Formalism.L2.G.JLoc_eq_HLoc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:28:03.794626+00:00
-- url     : https://prove2.me/submissions/88324921-505d-41b8-94a9-fcc974a470c6

import Definitions.hex_24.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_PsiZeroNontrivialCharacter
import Definitions.hex_1c.hex_67.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LamHLocPrinc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {N : ℕ}
theorem solution (a t : ℕ) (fixLast : Bool) (fc : ℕ) :
    JLoc F v N a t fixLast fc = HLoc F v (JBar (resV F v) N a t fixLast fc) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
