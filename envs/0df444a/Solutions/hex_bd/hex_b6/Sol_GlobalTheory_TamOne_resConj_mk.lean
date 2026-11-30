-- Prove2me | solution 1 for GlobalTheory.TamOne.resConj_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:11:29.257154+00:00
-- url     : https://prove2.me/submissions/3f7abcca-8af9-4ba2-a640-a7b78d076800

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Matrix GlobalTheory.AdelicU
open scoped TensorProduct
open GlobalTheory GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.TamOne
theorem _root_.solution (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (x : 𝓞 E) :
    resConj v (Ideal.Quotient.mk (extIdeal v) x) =
      Ideal.Quotient.mk (extIdeal v) (IsCMField.ringOfIntegersComplexConj E x) :=
  rfl
end GlobalTheory.TamOne
