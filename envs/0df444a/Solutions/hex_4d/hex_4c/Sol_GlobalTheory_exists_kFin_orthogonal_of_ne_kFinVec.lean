-- Prove2me | solution 1 for GlobalTheory.exists_kFin_orthogonal_of_ne_kFinVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:48:38.21633+00:00
-- url     : https://prove2.me/submissions/f30bb779-8d8e-42c4-9ad1-cff135e2c556

import Mathlib
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MaxCompactIrreducibleHasHighestWeightAndIsoStatement
import Definitions.hex_d9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqLowKOfLeLowKSub
import Definitions.hex_fb.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KFiniteOrthogonalComplement
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_KPerp_le_of_forall_irred
import Theorems.hex_62.hex_ec.Thm_GlobalTheory_KPerp_starProjection_mem
import Theorems.hex_a1.hex_50.Thm_GlobalTheory_KPerp_inner_eq_zero_of_ne
import Theorems.hex_99.hex_15.Thm_GlobalTheory_T_maxCompact_irreducible_has_highest_weight_and_iso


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
open GlobalTheory.KPerp
namespace GlobalTheory
theorem _root_.solution :
    ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsAdmRep ε ρ → ∀ Z : Submodule ℂ H, Z ≤ kFinVec ε ρ →
        IsKStableOn ε ρ Z → Z ≠ kFinVec ε ρ → ∃ a : H, a ≠ 0 ∧ IsKFin ε ρ a ∧ ∀ z ∈ Z, ⟪a, z⟫_ℂ = 0 := by
  intro n ε H _ _ _ ρ hρ Z hZ hZK hne
  obtain ⟨hC, hcont, hK, hadm⟩ := hρ
  have hirr := (GlobalTheory.T.maxCompact_irreducible_has_highest_weight_and_iso n ε H ρ hC hcont hK).1
  obtain ⟨y, hy, hyZ⟩ := SetLike.not_le_iff_exists.1 fun h : kFinVec ε ρ ≤ Z => hne (le_antisymm hZ h)
  obtain ⟨F, hF, hyF, hFK⟩ := hy
  have hex : ∃ T : Submodule ℂ H, T ≤ F ∧ T ≠ ⊥ ∧ FiniteDimensional ℂ T ∧ IsKStableOn ε ρ T ∧
      (∀ S' : Submodule ℂ H, S' ≤ T → IsKStableOn ε ρ S' → S' = ⊥ ∨ S' = T) ∧ ¬ T ≤ Z := by
    by_contra hcon
    push_neg at hcon
    exact hyZ (le_of_forall_irred hK Z _ F hF rfl hFK (fun T a b c d e => hcon T a b c d e) hyF)
  obtain ⟨S, -, hS0, hSfd, hSK, hSirr, hSZ⟩ := hex
  obtain ⟨Λ, hΛ⟩ := hirr S hSfd hS0 hSK hSirr
  set U : Submodule ℂ H := sSup {S | S ≤ ⊤ ∧ IsKTypeOf ε ρ Λ S} with hUdef
  haveI hUfd : FiniteDimensional ℂ U := hadm Λ
  have hSU : S ≤ U := le_sSup ⟨le_top, hΛ⟩
  have hUK : IsKStableOn ε ρ U := by
    intro k hk v hv
    have : U ≤ U.comap (ρ k : H →ₗ[ℂ] H) :=
      sSup_le fun S' hS' x hx => show ρ k x ∈ U from le_sSup hS' (hS'.2.2.1 k hk x hx)
    exact this hv
  obtain ⟨x, hxS, hxZ⟩ := SetLike.not_le_iff_exists.1 hSZ
  set W : Submodule ℂ H := Z ⊓ U with hWdef
  haveI : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le inf_le_right
  have haW : x - W.starProjection x ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have haU : x - W.starProjection x ∈ U := U.sub_mem (hSU hxS) (starProjection_mem W x).2
  refine ⟨x - W.starProjection x, ?_, ⟨U, hUfd, haU, hUK⟩, ?_⟩
  · intro h
    have hx : x = W.starProjection x := sub_eq_zero.1 h
    exact hxZ (hx ▸ (starProjection_mem W x).1)
  · intro z hz
    obtain ⟨F', hF', hzF', hF'K⟩ := hZ hz
    have hGK : IsKStableOn ε ρ (F' ⊓ Z) := fun k hk v hv => ⟨hF'K k hk v hv.1, hZK k hk v hv.2⟩
    haveI : FiniteDimensional ℂ ↥(F' ⊓ Z) := Submodule.finiteDimensional_of_le inf_le_left
    have hle : F' ⊓ Z ≤ (ℂ ∙ (x - W.starProjection x))ᗮ := by
      refine le_of_forall_irred hK _ _ _ inferInstance rfl hGK ?_
      intro T hTG hT0 hTfd hTK hTirr t ht
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      obtain ⟨Λ', hΛ'⟩ := hirr T hTfd hT0 hTK hTirr
      by_cases hL : Λ' = Λ
      · subst hL
        have hTU : T ≤ U := le_sSup ⟨le_top, hΛ'⟩
        have htW : t ∈ W := ⟨(hTG ht).2, hTU ht⟩
        exact Submodule.inner_left_of_mem_orthogonal htW haW
      · have hUT : U ≤ Tᗮ := sSup_le fun S' hS' s hs =>
          (Submodule.mem_orthogonal T s).2 fun t' ht' => inner_eq_zero_of_ne hK hΛ' hS'.2 hL t' ht' s hs
        exact Submodule.inner_left_of_mem_orthogonal ht (hUT haU)
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle ⟨hzF', hz⟩)
end GlobalTheory
