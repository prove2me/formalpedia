-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GKClosure.isGKSub_kFinVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:32:14.172076+00:00
-- url     : https://prove2.me/submissions/be395fee-38b5-48e6-8a47-73e8b69b1e9d

import Mathlib
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsAdmissibleSubOfFiniteDimensional
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerOfKFiniteVectors
import Definitions.hex_b2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectors
import Definitions.hex_9d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsUnitaryRepStableConjSkewAdjoint
import Definitions.hex_c2.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_KFiniteVectorsIrreducibleUnitaryUnitaryGroupPQ
import Definitions.hex_59.hex_fa.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_LocalPointData
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_5b.hex_6d.Def_Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_GelfandCentralHolds
import Definitions.hex_35.hex_af.Def_Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_PCDense
import Definitions.hex_95.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_InfinitesimalEquivalenceUnitaryGroupPQ
import Theorems.hex_08.hex_fc.Thm_CompanionTheory_D_gk_HC_K_finite_smooth_vectors
import Theorems.hex_db.hex_c5.Thm_CompanionTheory_D_gk_HC_smoothVec_of_smD_A
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_68.hex_e4.Thm_GlobalTheory_CompanionTheory_KFinLink_isLieStable_of
import Theorems.hex_7b.hex_dc.Thm_GlobalTheory_GKModule_isKStableOn_kFinVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GKClosure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
variable [CompleteSpace H]
namespace GlobalTheory.CompanionTheory.GKClosure
theorem _root_.solution (hU : IsURepOn (UJset ε) ρ) (hI : IsIrredOn (UJset ε) ρ) :
    IsGKSub ε ρ (kFinVec ε ρ) := by
  obtain ⟨h1, -⟩ := CompanionTheory.D.gk.HC.K_finite_smooth_vectors n ε H ρ hU hI
  exact ⟨fun v hv => CompanionTheory.D.gk.HC.smoothVec_of_smD_A (h1 v hv), fun v hv => hv, isKStableOn_kFinVec ε ρ,
    fun X hX v hv => GlobalTheory.CompanionTheory.KFinLink.isLieStable_of hU hI X hX v hv⟩
end GlobalTheory.CompanionTheory.GKClosure
