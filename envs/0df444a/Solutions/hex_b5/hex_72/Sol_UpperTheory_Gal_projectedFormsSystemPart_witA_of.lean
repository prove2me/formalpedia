-- Prove2me | solution 1 for UpperTheory.Gal.projectedFormsSystemPart.witA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T02:29:41.56216+00:00
-- url     : https://prove2.me/submissions/c8eeacbd-3984-46ef-8806-6067ab2809ce

import Definitions.hex_97.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_WeakOfAtt
import Definitions.hex_40.hex_ee.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_NormAbsPowUnif
import Definitions.hex_9d.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_WinUnl
import Definitions.hex_78.hex_45.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_ClassicalityIrreducibleArith
import Definitions.hex_95.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PlainTorsionPairs_IrrArithPointsAutomorphicAway
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.W UpperTheory.V.Af UpperTheory.GalN.V UpperTheory.V.Z.Win UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
open UpperTheory.V.HV (Coef)
open UpperTheory UpperTheory.Gal UpperTheory.Gal.projectedFormsSystemPart
variable {F Ω : Type} [Field F] [NumberField F] [IsCMField F] [Field Ω] [Algebra F Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}
variable {u u' : Plc (Lp F)} {ι : Qbar l ≃+* ℂ} {r : G F Ω →* GL (Fin n) (Qbar l)}
namespace UpperTheory.Gal.projectedFormsSystemPart
theorem _root_.solution (hO : UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.WinOf) (hU : UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.WinUnl) (hn : 1 ≤ n) (hu : u ≠ u') (h : WitOff u ι r) (h' : WitOff u' ι r) :
    WitA ι r := by
  refine ⟨h.1, fun π h1 h2 => ?_⟩
  obtain ⟨t, ht⟩ := hO F n hn π
  obtain ⟨a, ha⟩ := h.2 π h1 h2
  obtain ⟨b, hb⟩ := h'.2 π h1 h2
  refine ⟨t, fun v hv => ?_⟩
  by_cases e : v.under (𝓞 (Lp F)) = u
  · have k := hb v (e ▸ hu) hv
    exact ht v k.1 (hU F n π b v k)
  · have k := ha v e hv
    exact ht v k.1 (hU F n π a v k)
end UpperTheory.Gal.projectedFormsSystemPart
