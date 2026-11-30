-- Prove2me | solution 1 for GlobalTheory.FreeTwistH2.powSub_open_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:20:26.477925+00:00
-- url     : https://prove2.me/submissions/f5006038-b669-4180-aafd-e5be0510bdd0

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_e6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousTwoCocycleMultipleOfFundamental
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisible
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_7e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCocyclesQuotientPowSmulModuleStatement
import Definitions.hex_33.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteOfPadicCoeffStatement
import Definitions.hex_89.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntRingHomContinuousOfPadicCoeffStatement
import Definitions.hex_0a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CycEqImageStatement
import Definitions.hex_6c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoCocycleMemCoboundariesOfModUniformizerPowStatement
import Definitions.hex_18.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoCocycleFundamentalMultipleModPowStatement
import Definitions.hex_18.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalTwoCocycleMultipleNotCoboundaryStatement
import Definitions.hex_51.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGeneratorH2Twist
import Theorems.hex_ab.hex_fc.Thm_GlobalTheory_FreeTwistH2_powSub_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2 GlobalTheory.LocDualInt
noncomputable section
open GlobalTheory GlobalTheory.FreeTwistH2
namespace GlobalTheory.FreeTwistH2
theorem _root_.solution {p : ℕ} {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [TopologicalSpace O] (hO : PadicCoeff p O) {ϖ : O} (hϖ : Irreducible ϖ) :
    (∀ n : ℕ, IsOpen ((powSub (M := O) ϖ n : Submodule O O) : Set O)) ∧
      ∀ U ∈ nhds (0 : O), ∃ n : ℕ, ((powSub (M := O) ϖ n : Submodule O O) : Set O) ⊆ U := by
  haveI := hO.ring
  obtain ⟨h1, h2⟩ := (isAdic_iff).1 hO.adic
  refine ⟨fun n => ?_, fun U hU => ?_⟩
  · rw [powSub_eq hϖ]; exact h1 n
  · obtain ⟨n, hn⟩ := h2 U hU
    exact ⟨n, by rw [powSub_eq hϖ]; exact hn⟩
end GlobalTheory.FreeTwistH2
