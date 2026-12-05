-- Prove2me | solution 1 for GlobalTheory.T.valued_le_one_iff_of_continuous_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:49:11.231993+00:00
-- url     : https://prove2.me/submissions/1c000d41-d81c-47a7-ae33-b0805d3ceb36

import Mathlib
import Definitions.hex_bf.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLeOneIffOfContinuous
import Definitions.hex_16.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDEqSumOfAgree
import Definitions.hex_22.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLeOneIffOfContinuousStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e5.hex_8e.Thm_GlobalTheory_IsoInteg_valued_le_one_iff_of_continuous
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 E)) (i : v.adicCompletion F ≃+* w.adicCompletion E), Continuous i →
    ∀ a : v.adicCompletion F, Valued.v (i a) ≤ 1 ↔ Valued.v a ≤ 1 := by
  first | exact @GlobalTheory.IsoInteg.valued_le_one_iff_of_continuous | exact GlobalTheory.IsoInteg.valued_le_one_iff_of_continuous | (intros; apply GlobalTheory.IsoInteg.valued_le_one_iff_of_continuous <;> assumption)
end _root_.GlobalTheory.T
