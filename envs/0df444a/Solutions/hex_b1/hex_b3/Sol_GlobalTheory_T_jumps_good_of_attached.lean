-- Prove2me | solution 1 for GlobalTheory.T.jumps_good_of_attached
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:54:36.908906+00:00
-- url     : https://prove2.me/submissions/f7b9c4b1-5cdc-4818-baaf-4e93f5bcb23f

import Mathlib
import Definitions.hex_e0.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsGoodOfAttached
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsGoodOfAttachedStatement
import Theorems.hex_92.hex_80.Thm_GlobalTheory_TripleGal_Jumps_exists_jumpsAre_goodJ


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
theorem _root_.solution : ∀ (D : D7) (bkP : BlochKatoReduction.BK D) (i : D.ntw.Tw) (s : D.ntw.Sig i), TripleAtt D.naut bkP i s → ∃ ι J, JumpsAre bkP i s ι J ∧ GoodJ D J := by
  first | exact @GlobalTheory.TripleGal.Jumps.exists_jumpsAre_goodJ | exact GlobalTheory.TripleGal.Jumps.exists_jumpsAre_goodJ | (intros; apply GlobalTheory.TripleGal.Jumps.exists_jumpsAre_goodJ <;> assumption)
end _root_.GlobalTheory.T
