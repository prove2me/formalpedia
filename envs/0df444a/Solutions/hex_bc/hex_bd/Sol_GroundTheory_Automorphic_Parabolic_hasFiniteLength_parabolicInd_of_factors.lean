-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.hasFiniteLength_parabolicInd_of_factors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:58:57.309768+00:00
-- url     : https://prove2.me/submissions/0950bb7e-c794-4735-92ef-810cb6a35c56

import Mathlib
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries
import Theorems.hex_da.hex_c3.Thm_GroundTheory_Automorphic_subquotientMk_surjective
import Theorems.hex_33.hex_53.Thm_GroundTheory_Automorphic_subrepInclusionOfLE_injective
import Theorems.hex_56.hex_d1.Thm_GroundTheory_Automorphic_exact_subrepInclusionOfLE_subquotientMk
import Theorems.hex_1c.hex_0a.Thm_GroundTheory_Automorphic_isIrreducible_subquotientRep
import Theorems.hex_fb.hex_99.Thm_GroundTheory_Automorphic_HasFiniteLength_exists_compositionSeries
import Theorems.hex_76.hex_b7.Thm_GroundTheory_Automorphic_hasFiniteLength_of_exact
import Theorems.hex_60.hex_c2.Thm_GroundTheory_Automorphic_Parabolic_parabolicIndMap_injective
import Theorems.hex_0f.hex_63.Thm_GroundTheory_Automorphic_Parabolic_exact_parabolicIndMap
import Theorems.hex_f7.hex_65.Thm_GroundTheory_Automorphic_Parabolic_parabolicIndMap_surjective
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_dd.hex_93.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_quotient
import Theorems.hex_5e.hex_9b.Thm_GroundTheory_Automorphic_Parabolic_subsingleton_indSpace
import Theorems.hex_bf.hex_e7.Thm_GroundTheory_Automorphic_hasFiniteLength_of_subsingleton
import Theorems.hex_59.hex_85.Thm_GroundTheory_Automorphic_hasFiniteLength_of_surjective
import Theorems.hex_6a.hex_2b.Thm_GroundTheory_Automorphic_isSmooth_subrep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Function Parabolic
universe u
open GroundTheory.Automorphic.Parabolic
open Iwasawa
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β : Fin n → ℕ} {W W' W'' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup W''] [Module ℂ W''] {σ : Representation ℂ (levi F n β) W}
  {σ' : Representation ℂ (levi F n β) W'} {σ'' : Representation ℂ (levi F n β) W''}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {W₀ : Type u} [AddCommGroup W₀] [Module ℂ W₀]
    {σ₀ : Representation ℂ (levi F n β) W₀} (hσ : IsSmooth σ₀) (hfl : HasFiniteLength σ₀)
    (H : ∀ (W' : Type u) [AddCommGroup W'] [Module ℂ W'] (ρ : Representation ℂ (levi F n β) W')
      [ρ.IsIrreducible], IsSmooth ρ → IsSubquotient ρ σ₀ → HasFiniteLength (parabolicInd F n β ρ)) :
    HasFiniteLength (parabolicInd F n β σ₀) := by
  obtain ⟨k, S, h0, hk, hcov⟩ := hfl.exists_compositionSeries
  have key : ∀ j ≤ k, HasFiniteLength (parabolicInd F n β (S j).toRepresentation) := by
    intro j hj
    induction j with
    | zero =>
      have hS0 : ∀ v, v ∈ (S 0).toSubmodule → v = 0 := fun v hv => by
        rw [h0] at hv
        exact (Submodule.mem_bot ℂ).1 hv
      have : Subsingleton (S 0).toSubmodule :=
        ⟨fun a b => Subtype.ext ((hS0 _ a.2).trans (hS0 _ b.2).symm)⟩
      have := subsingleton_indSpace (blockUpper F n β) (inflateTwist F n β (S 0).toRepresentation)
      exact hasFiniteLength_of_subsingleton
    | succ j ih =>
      have hcj := hcov j (by omega)
      have := isIrreducible_subquotientRep hcj
      exact hasFiniteLength_of_exact (parabolicIndMap (subrepInclusionOfLE hcj.le))
        (parabolicIndMap (subquotientMk (S j) (S (j + 1))))
        (parabolicIndMap_injective _ (subrepInclusionOfLE_injective hcj.le))
        (exact_parabolicIndMap _ _ (subrepInclusionOfLE_injective hcj.le)
          (exact_subrepInclusionOfLE_subquotientMk hcj.le))
        (ih (by omega))
        (H _ (subquotientRep (S j) (S (j + 1)))
          (isSmooth_quotient (isSmooth_subrep hσ _) _ _)
          ⟨S (j + 1), subquotientMk _ _, subquotientMk_surjective _ _⟩)
  refine hasFiniteLength_of_surjective (parabolicIndMap (subrepInclusion (S k)))
    (parabolicIndMap_surjective _ ⟨fun a b hab => Subtype.ext hab, fun v => ⟨⟨v, ?_⟩, rfl⟩⟩)
    (key k le_rfl)
  rw [hk]
  trivial
end GroundTheory.Automorphic.Parabolic
