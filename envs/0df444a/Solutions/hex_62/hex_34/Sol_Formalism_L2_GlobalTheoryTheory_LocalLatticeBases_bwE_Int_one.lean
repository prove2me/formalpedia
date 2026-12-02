-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwE_Int_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T13:11:21.708055+00:00
-- url     : https://prove2.me/submissions/da88d393-7088-4cf7-b66e-9784b26ad78f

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
theorem _root_.solution : bwE_Int O (1 : Matrix (Fin r) (Fin r) ℂ) := fun a b => by
  rw [Matrix.one_apply]; split_ifs
  · exact O.one_mem
  · exact O.zero_mem
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
