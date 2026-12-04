-- Prove2me | solution 1 for P2M_GlobalTheory_GKPort_Closure_finiteDimensional_kIso__e8d8cf492987
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:40:08.27163+00:00
-- url     : https://prove2.me/submissions/3d6858e2-5bcb-47f7-9105-aa1b6b325128

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIrrKSubOfIsKTypeOf
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsAdmissibleSubOfFiniteDimensional
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerOfKFiniteVectors
import Definitions.hex_b2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectors
import Definitions.hex_9d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsUnitaryRepStableConjSkewAdjoint
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_4a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitesimalEquivalenceUnitaryGroupPQ
import Theorems.hex_4b.hex_d8.Thm_GlobalTheory_GKPort_KFinLink_isAdmissible_of
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_6c.hex_3b.Thm_GlobalTheory_GKModule_mem_UJset_of_mem_Kset
import Theorems.hex_5f.hex_ba.Thm_GlobalTheory_KFinVec_isIrrKSub_of_isKTypeOf
import Theorems.hex_e7.hex_95.Thm_GlobalTheory_KFinVec_range_le_kIsotypic
import Theorems.hex_99.hex_15.Thm_GlobalTheory_T_maxCompact_irreducible_has_highest_weight_and_iso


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
open GlobalTheory GlobalTheory.GKPort GlobalTheory.GKPort.Closure
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H}
variable [CompleteSpace H]
namespace GlobalTheory.GKPort.Closure
theorem _root_.solution (hU : IsURepOn (UJset ε) ρ) (hI : IsIrredOn (UJset ε) ρ) (Λ : Fin n → ℝ) :
    FiniteDimensional ℂ (GlobalTheory.KFinDual.kIso ε ρ Λ) := by
  by_cases hex : ∃ S₀ : Submodule ℂ H, IsKTypeOf ε ρ Λ S₀
  · obtain ⟨S₀, hS₀⟩ := hex
    have hfd := GlobalTheory.GKPort.KFinLink.isAdmissible_of hU hI S₀ (GlobalTheory.KFinVec.isIrrKSub_of_isKTypeOf hS₀)
    refine Submodule.finiteDimensional_of_le (sSup_le fun S hS => ?_ : _ ≤ GlobalTheory.KFinVec.kIsotypic ε ρ S₀)
    obtain ⟨B, hB, hBS⟩ := (GlobalTheory.T.maxCompact_irreducible_has_highest_weight_and_iso n ε H ρ hU.1 hU.2.2 fun k hk =>
      hU.2.1 k (mem_UJset_of_mem_Kset hk)).2 Λ S₀ S hS₀ hS
    have hT : GlobalTheory.KFinVec.IsKMapFrom ε ρ S₀ ((B : H →ₗ[ℂ] H) ∘ₗ S₀.subtype) := fun k hk s s' hs => by
      show B s' = ρ k (B s)
      rw [hs, hB k hk]
    refine le_trans ?_ (GlobalTheory.KFinVec.range_le_kIsotypic hT)
    rw [LinearMap.range_comp, Submodule.range_subtype, hBS]
  · have : {S : Submodule ℂ H | IsKTypeOf ε ρ Λ S} = ∅ := Set.eq_empty_of_forall_notMem fun S hS => hex ⟨S, hS⟩
    unfold GlobalTheory.KFinDual.kIso
    rw [this, sSup_empty]
    infer_instance
end GlobalTheory.GKPort.Closure
