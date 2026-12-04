-- Prove2me | solution 1 for GlobalTheory.ToricDistribution.resFin_eq_one_of_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:49:59.416938+00:00
-- url     : https://prove2.me/submissions/e3e8e740-7936-4cd5-bbfb-480d8c0428bd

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
import Theorems.hex_79.hex_8f.Thm_GlobalTheory_ToricDistribution_ideleMap_local
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_36.hex_1d.Thm_GlobalTheory_FrobDense_eq_one_of_away
import Theorems.hex_48.hex_75.Thm_GlobalTheory_Mem_Chr_Determ_continuous_localIdele
import Theorems.hex_ba.hex_ec.Thm_GlobalTheory_Mem_Chr_Determ_denseRange_atFin
import Theorems.hex_0c.hex_15.Thm_GlobalTheory_Mem_UnrAe_continuous_localIdele
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
namespace GlobalTheory.ToricDistribution
theorem _root_.solution (χ : HChar E) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (h : ∀ v ∉ S, ∀ k, χ.resFin v k = 1) (v : HeightOneSpectrum (𝓞 F)) (k : Fˣ) : χ.resFin v k = 1 := by
  have e : ∀ (v : HeightOneSpectrum (𝓞 F)) (k : Fˣ),
      χ.1 (ideleMap F E (Neutral.B1.localIdele F v (atFin v k))) = χ.resFin v k := fun v k => by
    rw [ideleMap_local, locF, map_prod, HChar.resFin, MonoidHom.finsetProd_apply]
    rfl
  have hc := χ.2.1.comp (continuous_ideleMap F E)
  have key := GlobalTheory.FrobDense.eq_one_of_away (χ.1.comp (ideleMap F E)) hc
    (fun k => (congrArg χ.1 (ideleMap_principalIdele F E k)).trans (χ.2.2 _)) S fun v hv x =>
      (GlobalTheory.Mem.Chr.Determ.denseRange_atFin v).induction_on
        (p := fun x => χ.1.comp (ideleMap F E) (Neutral.B1.localIdele F v x) = 1) x
        (isClosed_eq (hc.comp (GlobalTheory.Mem.UnrAe.continuous_localIdele v)) continuous_const)
        fun k => (e v k).trans (h v hv k)
  rw [← e]
  exact DFunLike.congr_fun key _
end GlobalTheory.ToricDistribution
