-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.WdRestrict.IsFSS.transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:48:55.908568+00:00
-- url     : https://prove2.me/submissions/2b400f51-92aa-45b1-89fe-246b1a37c824

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_16.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_WdRestrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
open scoped Pointwise Topology
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.WdRestrict
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W']
namespace PositivityTheory.Pf1.CLGD.WdRestrict
namespace IsFSS
theorem _root_.solution {ρ : Representation ℂ ↥(Weil h) W} {N : End ℂ W} {a : WDRep h W} (ha : IsFSS ρ N a)
    (e : W ≃ₗ[ℂ] W') {ρ' : Representation ℂ ↥(Weil h) W'} {N' : End ℂ W'}
    (hρ : ∀ σ, ρ' σ = e.conjAlgEquiv ℂ (ρ σ)) (hN : N' = e.conjAlgEquiv ℂ N) : IsFSS ρ' N' (a.transport e) := by
  obtain ⟨u, hN0, hu, huN, huρ, hρa⟩ := ha
  let c : End ℂ W ≃ₐ[ℂ] End ℂ W' := e.conjAlgEquiv ℂ
  refine ⟨Units.map (c : End ℂ W →* End ℂ W') u, ?_, ?_, ?_, ?_, ?_⟩
  · show c a.N = N'
    rw [hN0, hN]
  · have := hu.map c
    rwa [map_sub, map_one] at this
  · rw [hN]
    exact huN.map c
  · intro σ
    rw [hρ]
    exact (huρ σ).map c
  · intro σ
    rw [hρ, hρa σ, map_mul, ← map_zpow]
    rfl
end IsFSS
end PositivityTheory.Pf1.CLGD.WdRestrict
