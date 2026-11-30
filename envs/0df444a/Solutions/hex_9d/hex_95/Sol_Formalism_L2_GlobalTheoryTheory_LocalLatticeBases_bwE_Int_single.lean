-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_Int_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:31:48.250184+00:00
-- url     : https://prove2.me/submissions/6e29331b-161d-4e0f-8f30-d02216863be7

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_34.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocElim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
variable (O : Subring ℂ)
variable {O} {r : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (p q : Fin r) {x : ℂ} (hx : x ∈ O) : bwE_Int O (Matrix.single p q x) := fun a b => by
  rw [Matrix.single_apply]; split_ifs
  · exact hx
  · exact O.zero_mem
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
