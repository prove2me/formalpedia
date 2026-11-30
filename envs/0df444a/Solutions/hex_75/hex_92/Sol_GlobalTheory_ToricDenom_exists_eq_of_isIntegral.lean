-- Prove2me | solution 1 for GlobalTheory.ToricDenom.exists_eq_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:31:44.654768+00:00
-- url     : https://prove2.me/submissions/81b5d7d5-2c1e-4786-a399-aa2eb5d3b664

import Mathlib
import Definitions.hex_ee.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlacesBelowSplitCoprimeConductorOfAdmissible
import Definitions.hex_9b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_3b.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BoundedDenominatorsOfBeta
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal
open GlobalTheory GlobalTheory.ToricDenom
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {l : ℕ}
namespace GlobalTheory.ToricDenom
theorem _root_.solution {x : FractionRing O}
    (h : IsIntegral O (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O)) x)) :
    ∃ y : O, algebraMap O (FractionRing O) y = x :=
  IsIntegrallyClosed.isIntegral_iff.1
    ((isIntegral_algebraMap_iff (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O))).injective).1 h)
end GlobalTheory.ToricDenom
