-- Prove2me | solution 2 for GlobalTheory.AdicNormZpowEstimates.natCast_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:22:07.674152+00:00
-- url     : https://prove2.me/submissions/fab3c1fa-8791-42eb-a8fb-125b4039c284

import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_52.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormNatCastLe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AdicNormZpowEstimates
open IsDedekindDomain NumberField
variable {F : Type} [Field F] [NumberField F]
theorem solution (v : HeightOneSpectrum (RingOfIntegers F)) (n : ℕ) :
    (n : v.adicCompletion F)
      = FinitePlace.embedding v (algebraMap (RingOfIntegers F) F (n : RingOfIntegers F)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
