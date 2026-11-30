-- Prove2me | solution 1 for GlobalTheory.AdmFrobTriple.continuous_twistCyclotomicCharacter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:41:36.616166+00:00
-- url     : https://prove2.me/submissions/bfc9df20-f477-41bb-9fb2-d972bb9fd023

import Mathlib
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_30.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Eps0UnramFrob
import Definitions.hex_d7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Adm8AtOfUnramifiedHecke
import Theorems.hex_4f.hex_e0.Thm_GlobalTheory_AdmFrobTriple_continuous_algebraMap_padicInt
import Theorems.hex_f2.hex_5f.Thm_GlobalTheory_AdmFrobTriple_l_mem
import Theorems.hex_74.hex_03.Thm_ReciprocityTheory_Gal_continuous_cycZ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.AdmFrobTriple
variable {D : D7}
namespace GlobalTheory.AdmFrobTriple
theorem _root_.solution (i : D.ntw.Tw) :
    Continuous fun g : Gen.GE D.nd => ((eps0 D.ntw i g : (D.ntw.O0 i)ˣ) : D.ntw.O0 i) :=
  (continuous_algebraMap_padicInt _ (D.ntw.twistBaseCoefficientRing_isAdic i) (l_mem i)).comp
    (Units.continuous_val.comp (continuous_cycZ D.host.E D.nd.Om (D.ntw.l i)))
end GlobalTheory.AdmFrobTriple
