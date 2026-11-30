-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CsStages.jhMult_relJacD_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:38:26.916247+00:00
-- url     : https://prove2.me/submissions/f2ecf813-80b0-45a8-ba00-6f4104cf9ea5

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientOfEquiv
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetModuleInStagesRefinedBlocks
import Definitions.hex_ca.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelativeJacquetPiExteriorTensorEquivNormalized
import Definitions.hex_a9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientRelativeJacquetBlockLevi
import Definitions.hex_86.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PiExteriorTensorFlattenedIndexEquivNested
import Definitions.hex_88.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicModulusSqrtCharRefinedBlocksInStages
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinSigmaFinEquivSymmStrictMonoToLex
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Definitions.hex_18.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JhMultMulLeOfSteps
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_e1.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityTransitiveLe
import Theorems.hex_b1.hex_27.Thm_GlobalTheory_JacStagesExact_relJacMap_injective
import Theorems.hex_d1.hex_b3.Thm_GlobalTheory_JacStagesExact_relJacMap_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos GlobalTheory.JacStages
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CsStages
open GlobalTheory.JacStagesExact
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {s : ℕ} {d t : Fin s → ℕ} {d' : ∀ a, Fin (t a) → ℕ} (e' : ∀ a, (Σ b, Fin (d' a b)) ≃ Fin (d a))
  {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
namespace GlobalTheory.CompanionTheory.CsStages
theorem _root_.solution {σ : Representation ℂ (Levi k fun a => Fin (d a)) V}
    {ρ : Representation ℂ (Levi k fun a => Fin (d a)) W} (hρ : IsSmooth ρ) (φ : σ.Equiv ρ)
    (τ : Representation ℂ (∀ a, Levi k fun b => Fin (d' a b)) U) :
    jhMult τ (relJacD e' σ) = jhMult τ (relJacD e' ρ) := by
  have hinj := relJacMap_injective e' hρ φ.toIntertwiningMap φ.injective
  have hsur := relJacMap_surjective e' φ.toIntertwiningMap φ.surjective
  exact jhMult_congr_right τ (Representation.Equiv.mk
    (LinearEquiv.ofBijective (relJacMap e' φ.toIntertwiningMap).toLinearMap ⟨hinj, hsur⟩)
    (relJacMap e' φ.toIntertwiningMap).isIntertwining')
end GlobalTheory.CompanionTheory.CsStages
