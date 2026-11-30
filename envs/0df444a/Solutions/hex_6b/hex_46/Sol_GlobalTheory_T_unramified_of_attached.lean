-- Prove2me | solution 1 for GlobalTheory.T.unramified_of_attached
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:20:28.250986+00:00
-- url     : https://prove2.me/submissions/b259cf01-8063-496f-9f42-1c491da955bb

import Mathlib
import Definitions.hex_f1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOfAttached
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_80.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOfAttachedStatement
import Theorems.hex_91.hex_6b.Thm_GlobalTheory_TripleUnramified_unrRho_of_tripleAtt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (bkP : BlochKatoReduction.BK D) (i : D.ntw.Tw) (s : D.ntw.Sig i), TripleAtt D.naut bkP i s → UnrRho i s := by
  first | exact @GlobalTheory.TripleUnramified.unrRho_of_tripleAtt | exact GlobalTheory.TripleUnramified.unrRho_of_tripleAtt | (intros; apply GlobalTheory.TripleUnramified.unrRho_of_tripleAtt <;> assumption)
end _root_.GlobalTheory.T
