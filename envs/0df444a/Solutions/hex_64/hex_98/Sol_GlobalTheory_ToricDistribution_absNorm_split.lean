-- Prove2me | solution 1 for GlobalTheory.ToricDistribution.absNorm_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:47:25.347193+00:00
-- url     : https://prove2.me/submissions/35dc2caf-76aa-401a-8e12-010e39875204

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_aa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfTwoMem
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeLEntireAndNonzeroAtOneHolds
import Definitions.hex_11.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResFinEqOneOfAway
import Theorems.hex_d5.hex_23.Thm_GlobalTheory_ToricDistribution_normV_eq
import Theorems.hex_ed.hex_52.Thm_GlobalTheory_ToricDistribution_prod_absNorm
import Theorems.hex_78.hex_4a.Thm_GlobalTheory_ToricDistribution_aboveF_under
import Theorems.hex_b8.hex_ae.Thm_GlobalTheory_AntiLAdic_normV_conjPl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions GlobalTheory.HeckeGal
open GlobalTheory.AntiRamConj GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.ToricDistribution
variable {F E Ω : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [Field Ω] [Algebra E Ω]
  [IsAlgClosure E Ω] (c : E ≃ₐ[F] E) (h2 : Module.finrank F E = 2) (hne : c ≠ 1)
  (hu : ∀ P : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 F) P.asIdeal)
include h2 hne hu
namespace GlobalTheory.ToricDistribution
theorem _root_.solution {P P' : HeightOneSpectrum (𝓞 E)} (h : ConjPl c.toRingEquiv P P') (hP : P ≠ P') :
    Ideal.absNorm P.asIdeal = Ideal.absNorm (P.under (𝓞 F)).asIdeal := by
  classical
  have e := prod_absNorm hu (P.under (𝓞 F))
  rw [aboveF_under c h2 hne h, Finset.prod_pair hP, h2, ← normV_eq P', GlobalTheory.AntiLAdic.normV_conjPl h, normV_eq,
    ← sq] at e
  exact Nat.pow_left_injective two_ne_zero e
end GlobalTheory.ToricDistribution
