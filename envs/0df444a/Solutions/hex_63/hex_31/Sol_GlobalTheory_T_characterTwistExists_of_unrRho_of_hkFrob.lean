-- Prove2me | solution 1 for GlobalTheory.T.characterTwistExists_of_unrRho_of_hkFrob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:40:33.297132+00:00
-- url     : https://prove2.me/submissions/92674b72-a4ea-438d-9bab-9dc415224044

import Mathlib
import Definitions.hex_d7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Adm8AtOfUnramifiedHecke
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_06.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Adm8AtOfUnramifiedHeckeStatement
import Theorems.hex_e8.hex_d0.Thm_GlobalTheory_AdmFrobTriple_adm8At_of_hkFrob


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
theorem _root_.solution : ∀ (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i), UnrRho i s → HkFrob i s → characterTwistExists D.ntw D.nexp i s := by
  first | exact @GlobalTheory.AdmFrobTriple.adm8At_of_hkFrob | exact GlobalTheory.AdmFrobTriple.adm8At_of_hkFrob | (intros; apply GlobalTheory.AdmFrobTriple.adm8At_of_hkFrob <;> assumption)
end _root_.GlobalTheory.T
