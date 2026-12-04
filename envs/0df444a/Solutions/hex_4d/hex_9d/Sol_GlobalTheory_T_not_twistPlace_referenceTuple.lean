-- Prove2me | solution 1 for GlobalTheory.T.not_twistPlace_referenceTuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:20:22.532323+00:00
-- url     : https://prove2.me/submissions/bda25489-39f1-49b1-b186-a6f0f4cab2ea

import Mathlib
import Definitions.hex_fd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotTwistPlaceReferenceTuple
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_c1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotTwistPlaceReferenceTupleStatement
import Theorems.hex_2a.hex_1b.Thm_GlobalTheory_Mem_Col2_TC_not_underQ_mu0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ v : HeightOneSpectrum (𝓞 B.host.F), ¬ I.UnderQ I.mu0 v := by
  first | exact @GlobalTheory.Mem.Col2.TC.not_underQ_mu0 | exact GlobalTheory.Mem.Col2.TC.not_underQ_mu0 | (intros; apply GlobalTheory.Mem.Col2.TC.not_underQ_mu0 <;> assumption)
end _root_.GlobalTheory.T
