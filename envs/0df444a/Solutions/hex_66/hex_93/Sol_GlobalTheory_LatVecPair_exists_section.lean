-- Prove2me | solution 1 for GlobalTheory.LatVecPair.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:27:49.3432+00:00
-- url     : https://prove2.me/submissions/2f3758f6-7692-481f-8896-42f31860c6c7

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Theorems.hex_8e.hex_59.Thm_GlobalTheory_LatVecPair_exists_extend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatVecPair
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LatVecPair
theorem _root_.solution {k : ℕ} (Λ : Submodule (𝓞 E) (Fin (k + 1) → E)) (L : Submodule (𝓞 E) (Fin k → E))
    (hL : Submodule.IsLattice E L) (h : ∀ z, z ∈ L ↔ ∃ y ∈ Λ, Fin.tail y = z) :
    ∃ f : (Fin k → E) →ₗ[E] E, ∀ z ∈ L, (Fin.cons (f z) z : Fin (k + 1) → E) ∈ Λ := by
  let T : Λ →ₗ[𝓞 E] L :=
    { toFun := fun y => ⟨Fin.tail (y : Fin (k + 1) → E), (h _).mpr ⟨y, y.2, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hT : Function.Surjective T := by
    rintro ⟨z, hz⟩
    obtain ⟨y, hy, rfl⟩ := (h z).mp hz
    exact ⟨⟨y, hy⟩, rfl⟩
  have : Module.Finite (𝓞 E) L := Module.Finite.iff_fg.mpr hL.fg
  have : Module.FinitePresentation (𝓞 E) L := Module.finitePresentation_of_finite _ _
  have : Module.Projective (𝓞 E) L := Module.Flat.projective_of_finitePresentation
  obtain ⟨s, hs⟩ := Module.projective_lifting_property T LinearMap.id hT
  let l : L →ₗ[𝓞 E] E :=
    (LinearMap.proj (R := 𝓞 E) (φ := fun _ : Fin (k + 1) => E) 0).comp (Λ.subtype.comp s)
  obtain ⟨f, hf⟩ := exists_extend L hL l
  refine ⟨f, fun z hz => ?_⟩
  have hsz : T (s ⟨z, hz⟩) = ⟨z, hz⟩ := LinearMap.congr_fun hs ⟨z, hz⟩
  have e1 : f z = ((s ⟨z, hz⟩ : Λ) : Fin (k + 1) → E) 0 := hf ⟨z, hz⟩
  have e2 : Fin.tail ((s ⟨z, hz⟩ : Λ) : Fin (k + 1) → E) = z := congrArg Subtype.val hsz
  have := Fin.cons_self_tail ((s ⟨z, hz⟩ : Λ) : Fin (k + 1) → E)
  rw [e2, ← e1] at this
  rw [this]
  exact (s ⟨z, hz⟩).2
end GlobalTheory.LatVecPair
