-- Prove2me | solution 1 for GlobalTheory.PlaneSkewIdeal.col_spec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:43:43.771083+00:00
-- url     : https://prove2.me/submissions/68dc9aca-10bf-4909-86d8-94ede6c7a254

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_25.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlacesStatement
import Definitions.hex_a1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeLt
import Theorems.hex_56.hex_9e.Thm_GlobalTheory_PlaneSkewIdeal_valued_lt_one_of_mem_splitLat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
section Lattice
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable {F}
omit [NumberField E]
end Lattice
end GlobalTheory.AdelicU
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open scoped nonZeroDivisors Matrix TensorProduct
open Formalism.L2.Host (aboveF)
noncomputable section
open GlobalTheory GlobalTheory.PlaneSkewIdeal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable {v : HeightOneSpectrum (𝓞 F)}
theorem solution {τ : E →ₐ[F] Fv F v} {L : Submodule (𝓞 E) (Fin n → E)} {β : GL (Fin n) (Fv F v)}
    (hβ : IsSplitBasis τ L β) {x : Fin n → E} {i : Fin n} (hx : ∀ r, β.1 r i = τ (x r)) :
    (∀ s : E, s • x ∈ L → Valued.v (τ s) ≤ 1) ∧
      ∀ c : Fin n → E, Valued.v (τ (x ⬝ᵥ c)) = 1 → ∃ z ∈ L, 1 ≤ Valued.v (τ (z ⬝ᵥ c)) := by
  have hcol : ∀ a : Fv F v, β.1 *ᵥ Pi.single i a = fun r => a * τ (x r) := fun a => by
    funext r
    rw [Matrix.mulVec_single, ← hx r]
    simp [mul_comm]
  refine ⟨fun s hs => ?_, fun c hc => ?_⟩
  · have h1 : β.1 *ᵥ Pi.single i (τ s) ∈ splitLat τ L := by
      rw [hcol]
      exact ⟨fun r => (1 : Fv F v) ⊗ₜ[F] (s • x) r, tmul_mem_latLoc (one_mem _) hs, funext fun r => by simp [splitVec]⟩
    have := (hβ _).2 h1 i
    rw [Pi.single_eq_same] at this
    exact this
  · by_contra hcon
    push Not at hcon
    have h1 : β.1 *ᵥ Pi.single i 1 ∈ splitLat τ L := (hβ _).1 fun j => by
      by_cases e : j = i
      · subst e; simp
      · simp [e]
    have h2 := valued_lt_one_of_mem_splitLat τ L c hcon h1
    rw [hcol] at h2
    have e : ((fun r => 1 * τ (x r)) ⬝ᵥ fun i => τ (c i)) = τ (x ⬝ᵥ c) := by simp [dotProduct]
    rw [e, hc] at h2
    exact lt_irrefl _ h2
