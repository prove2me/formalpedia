-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.comm_of_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:51:41.224938+00:00
-- url     : https://prove2.me/submissions/d1f134bf-f35a-4635-aba1-5abe11e328f3

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution {T : Type} [Fintype T] [DecidableEq T] {A : Type} [Ring A] [Algebra ℂ A]
    (κ : (T → ℂ) →ₐ[ℂ] A) (w : A) (e : ℂ → T → ℂ)
    (hsep : ∀ ρ σ : T, ρ ≠ σ → ∃ Y, e Y ρ ≠ e Y σ) (he : ∀ Y, Commute (κ (e Y)) w) (g : T → ℂ) :
    Commute (κ g) w := by
  classical
  let S : Subalgebra ℂ (T → ℂ) :=
    { carrier := {g | Commute (κ g) w}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_mul] at *
        exact ha.mul_left hb
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *
        exact ha.add_left hb
      algebraMap_mem' := fun c => by
        simp only [Set.mem_setOf_eq, AlgHom.commutes]
        exact Algebra.commutes c w }
  have hS : ∀ g, g ∈ S ↔ Commute (κ g) w := fun g => Iff.rfl
  have hsep' : ∀ ρ σ : T, ∃ Y, ρ ≠ σ → e Y ρ ≠ e Y σ := by
    intro ρ σ
    by_cases h : ρ = σ
    · exact ⟨0, fun h' => (h' h).elim⟩
    · obtain ⟨Y, hY⟩ := hsep ρ σ h
      exact ⟨Y, fun _ => hY⟩
  choose Yf hYf using hsep'
  let F : T → T → (T → ℂ) := fun ρ σ =>
    (e (Yf ρ σ) - algebraMap ℂ (T → ℂ) (e (Yf ρ σ) σ)) * algebraMap ℂ (T → ℂ) ((e (Yf ρ σ) ρ - e (Yf ρ σ) σ)⁻¹)
  have hF : ∀ ρ σ, F ρ σ ∈ S := fun ρ σ =>
    S.mul_mem (S.sub_mem ((hS _).2 (he _)) (S.algebraMap_mem _)) (S.algebraMap_mem _)
  let δ : T → (T → ℂ) := fun ρ => ∏ σ ∈ Finset.univ.erase ρ, F ρ σ
  have hδS : ∀ ρ, δ ρ ∈ S := fun ρ => Subalgebra.prod_mem S fun σ _ => hF ρ σ
  have hδ : ∀ ρ τ, δ ρ τ = if τ = ρ then 1 else 0 := by
    intro ρ τ
    simp only [δ, F, Finset.prod_apply, Pi.mul_apply, Pi.sub_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    split_ifs with hτ
    · subst hτ
      refine Finset.prod_eq_one fun σ hσ => ?_
      have hne : τ ≠ σ := (Finset.ne_of_mem_erase hσ).symm
      exact mul_inv_cancel₀ (sub_ne_zero.2 (hYf τ σ hne))
    · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hτ, Finset.mem_univ τ⟩) (by ring)
  have hg : g = ∑ ρ, g ρ • δ ρ := by
    funext τ
    simp only [Finset.sum_apply, Pi.smul_apply, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  have : g ∈ S := by
    rw [hg]
    exact Subalgebra.sum_mem S fun ρ _ => Subalgebra.smul_mem S (hδS ρ) _
  exact this
end Formalism.FourierDecayAlt.P.NFx4.NO
