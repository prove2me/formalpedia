-- Prove2me | solution 1 for GlobalTheory.KPerp.le_of_forall_irred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:27:58.506494+00:00
-- url     : https://prove2.me/submissions/874f01cd-59c7-43e2-a142-8a1342be383c

import Mathlib
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MaxCompactIrreducibleHasHighestWeightAndIsoStatement
import Definitions.hex_d9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqLowKOfLeLowKSub
import Definitions.hex_fb.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KFiniteOrthogonalComplement
import Theorems.hex_ee.hex_2c.Thm_GlobalTheory_KPerp_isKStableOn_orthogonal
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.KPerp
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.KPerp
theorem _root_.solution (hK : ∀ k ∈ Kset ε, ∀ v, ‖ρ k v‖ = ‖v‖) (M : Submodule ℂ H) :
    ∀ (d : ℕ) (F : Submodule ℂ H), FiniteDimensional ℂ F → Module.finrank ℂ F = d → IsKStableOn ε ρ F →
      (∀ T : Submodule ℂ H, T ≤ F → T ≠ ⊥ → FiniteDimensional ℂ T → IsKStableOn ε ρ T →
        (∀ S' : Submodule ℂ H, S' ≤ T → IsKStableOn ε ρ S' → S' = ⊥ ∨ S' = T) → T ≤ M) → F ≤ M := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro F hF hd hFK hM
  by_cases hF0 : F = ⊥
  · rw [hF0]; exact bot_le

  have hex : ∃ m, ∃ T : Submodule ℂ H, T ≤ F ∧ T ≠ ⊥ ∧ IsKStableOn ε ρ T ∧ Module.finrank ℂ T = m :=
    ⟨_, F, le_rfl, hF0, hFK, rfl⟩
  classical
  obtain ⟨T, hTF, hT0, hTK, hTm⟩ := Nat.find_spec hex
  haveI : FiniteDimensional ℂ T := Submodule.finiteDimensional_of_le hTF
  have hTirr : ∀ S' : Submodule ℂ H, S' ≤ T → IsKStableOn ε ρ S' → S' = ⊥ ∨ S' = T := by
    intro S' hS' hS'K
    by_cases h0 : S' = ⊥
    · exact Or.inl h0
    right
    haveI : FiniteDimensional ℂ S' := Submodule.finiteDimensional_of_le hS'
    have hle : Module.finrank ℂ T ≤ Module.finrank ℂ S' := by
      rw [hTm]; exact Nat.find_min' hex ⟨S', hS'.trans hTF, h0, hS'K, rfl⟩
    exact Submodule.eq_of_le_of_finrank_le hS' hle
  have hTM : T ≤ M := hM T hTF hT0 inferInstance hTK hTirr

  set F' := Tᗮ ⊓ F with hF'
  have hF'K : IsKStableOn ε ρ F' := fun k hk v hv =>
    ⟨isKStableOn_orthogonal hK hTK k hk v hv.1, hFK k hk v hv.2⟩
  haveI : FiniteDimensional ℂ F' := Submodule.finiteDimensional_of_le inf_le_right
  have hlt : F' < F := by
    refine lt_of_le_of_ne inf_le_right fun h => hT0 ?_
    rw [eq_bot_iff]
    intro x hx
    have hxF' : x ∈ F' := h ▸ hTF hx
    have := Submodule.inner_right_of_mem_orthogonal hx hxF'.1
    rw [Submodule.mem_bot]
    exact inner_self_eq_zero.1 this
  have hF'M : F' ≤ M :=
    ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt hlt) F' inferInstance rfl hF'K
      fun T' hT' => hM T' (hT'.trans inf_le_right)
  have hsup : T ⊔ F' = F := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hTF
  rw [← hsup]
  exact sup_le hTM hF'M
end GlobalTheory.KPerp
