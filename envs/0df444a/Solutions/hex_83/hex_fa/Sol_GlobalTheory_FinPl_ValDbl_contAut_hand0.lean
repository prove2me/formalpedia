-- Prove2me | solution 1 for GlobalTheory.FinPl.ValDbl.contAut_hand0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-11T04:58:55.454293+00:00
-- url     : https://prove2.me/submissions/4b169785-d99a-4753-832c-bc3143b2a36f

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_d0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleUnfoldingStepAtGluedFinitePlaceStatement
import Definitions.hex_f8.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceBaseVacuumDatumExistsUniqueStatement
import Definitions.hex_fa.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamifiedOperatorsBijectiveAtPlacesStatement
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalTrilinearFormUnique
import Definitions.hex_4c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamifiedOperatorBijectiveFiniteTranslationCombinStatement
import Definitions.hex_b6.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiHandOffAutomorphicStatement
import Definitions.hex_98.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLevelStepFourierJacobiPeriodLinkStatement
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClopenIsCompactMapsPair
import Definitions.hex_e3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDataDistinctPlacesCommuteStatement
import Definitions.hex_69.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OverAllExists
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_54.hex_87.Thm_GlobalTheory_T_bessel_level_step_fourierJacobi_period_link
import Theorems.hex_21.hex_15.Thm_GlobalTheory_T_fourierJacobiHandOff_automorphic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.ValDbl
variable {D : D7}
namespace GlobalTheory.FinPl.ValDbl
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {σ : ℕ} {B : BesLev D (σ + 1)} {J : JacLev D (σ + 1)} {B' : BesLev D σ}
    (s₁ : StepBF ψ B J) (s₂ : StepFB ψ J B') (l : Link B B'.L B'.ζ) (vL : VolM D B'.L.rank J.W₀.rank) {φ : GA D B.A → ℂ}
    {Ξ₁ : WO B.V₀ J.W₀ → ℂ} {Ξ₂ : WO J.W₀ B'.V₀ → ℂ} (hφ : IsContAut B.A φ) (h₁ : IsThetaFunO ψ B.V₀ J.W₀ Ξ₁)
    (h₂ : IsThetaFunO ψ J.W₀ B'.V₀ Ξ₂) : IsContAut B'.A (hand0 s₁ s₂ l vL φ Ξ₁ Ξ₂) :=
  GlobalTheory.T.fourierJacobiHandOff_automorphic D ψ σ J B' s₂ vL _ Ξ₂ (GlobalTheory.T.bessel_level_step_fourierJacobi_period_link D ψ (σ + 1) B J s₁ B'.L B'.ζ B'.line l φ Ξ₁ hφ h₁).1 h₂
end GlobalTheory.FinPl.ValDbl
