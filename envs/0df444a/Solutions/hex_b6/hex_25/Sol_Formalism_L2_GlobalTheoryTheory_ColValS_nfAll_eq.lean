-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.nfAll_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:26:21.724101+00:00
-- url     : https://prove2.me/submissions/161aa7d4-ff8c-47a6-b3aa-c7114340e48d

import Definitions.hex_03.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_MemIffOfLocBasisG
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColInf
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_56.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_NfAllSmulSelfRe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution (lam : ι → DomWeight n) (p q : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    Formalism.MainNotions.flipTwoThree.nfAll lam p q = Formalism.L2.Forms.nfAll lam p q := rfl
end Formalism.L2.GlobalTheoryTheory.ColValS
