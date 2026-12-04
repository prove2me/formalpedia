-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_lift_of_isSupercuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:12:49.275156+00:00
-- url     : https://prove2.me/submissions/4e2dbf80-8bc7-4f20-89f1-b641cdf337c6

import Mathlib
import Definitions.hex_bd.hex_39.Def_GroundTheory_AutomorphicForms_CuspidalSplittingPositivity
import Definitions.hex_2c.hex_58.Def_GroundTheory_AutomorphicForms_CuspidalSplittingProjective
import Theorems.hex_f8.hex_94.Thm_GroundTheory_Automorphic_Parabolic_exists_coeffSum_eq_smul_ne_zero
import Theorems.hex_04.hex_d0.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_of_surjective
import Theorems.hex_08.hex_3e.Thm_GroundTheory_Automorphic_Parabolic_HasCentralChar_inv_mul
import Theorems.hex_9c.hex_3b.Thm_GroundTheory_Automorphic_Parabolic_map_coeffSum
import Theorems.hex_df.hex_fe.Thm_GroundTheory_Automorphic_exists_ne_zero_of_isIrreducible
import Theorems.hex_3b.hex_19.Thm_GroundTheory_Automorphic_fixedMap_surjective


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
open GroundTheory.Automorphic.Parabolic
open Function
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {V U W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (GL (Fin n) F) V}
  {ρ : Representation ℂ (GL (Fin n) F) U} {σ : Representation ℂ (GL (Fin n) F) W}
  {ω : GL (Fin n) F → ℂ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution [π.IsIrreducible] (hπ : IsSmooth π)
    (hsc : IsSupercuspidal π) (hωπ : HasCentralChar π ω) (hρ : IsSmooth ρ)
    (hωρ : HasCentralChar ρ ω) (p : Representation.IntertwiningMap ρ σ) (hp : Surjective p)
    (φ : Representation.IntertwiningMap π σ) :
    ∃ s : Representation.IntertwiningMap π ρ, p.comp s = φ := by
  obtain ⟨K, hKc, hKo, f, hf, v, hv, c, hc0, hc⟩ := exists_coeffSum_eq_smul_ne_zero hπ hsc hωπ
  obtain ⟨u₀, hu₀⟩ := exists_ne_zero_of_isIrreducible (ρ := π)
  have hω : ∀ z ∈ Subgroup.center (GL (Fin n) F), ω z⁻¹ * ω z = 1 :=
    fun z hz => hωπ.inv_mul hu₀ hz
  have hσ := isSmooth_of_surjective hρ p hp
  have hφv : φ v ∈ fixedVectors σ K := map_mem_fixedVectors π φ hv
  obtain ⟨u, hu⟩ := fixedMap_surjective hρ hσ hKc hKo hp ⟨φ v, hφv⟩
  have hpu : p (u : U) = φ v := congrArg Subtype.val hu
  refine ⟨c⁻¹ • coeffMap hπ hsc hKo hωπ hωρ hω hf u.2, ?_⟩
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun w => ?_)
  change p (c⁻¹ • coeffSum π ρ K f (u : U) w) = φ w
  rw [map_smul, map_coeffSum hπ hsc hKo hf, hpu, ← map_coeffSum hπ hsc hKo hf, hc, map_smul,
    smul_smul, inv_mul_cancel₀ hc0, one_smul]
end GroundTheory.Automorphic.Parabolic
