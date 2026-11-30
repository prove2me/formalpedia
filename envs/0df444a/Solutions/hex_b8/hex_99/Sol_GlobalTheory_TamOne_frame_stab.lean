-- Prove2me | solution 1 for GlobalTheory.TamOne.frame_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:06:26.397046+00:00
-- url     : https://prove2.me/submissions/6a02cc13-c8bb-4afe-826d-fd15aedfbcdc

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_af.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryConjugateTransposeJ
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOne
variable {A : Type} [CommRing A] {r : ℕ}
variable (S : Subring A) (P : (Fin r → A) → Prop) (h : GL (Fin r) A)
variable (I : Ideal S) (Q : (Fin r → A) → Prop)
namespace GlobalTheory.TamOne
theorem _root_.solution (hP : ∀ z, P z ↔ ∀ i, ((h⁻¹).1 *ᵥ z) i ∈ S) (σ : A →+* A) (hσ : ∀ a ∈ S, σ a ∈ S)
    (M : Matrix (Fin r) (Fin r) A) (hMS : ∀ i j, M i j ∈ S) (hM : Formalism.UG.cT σ M * M = 1) (y : Fin r → A) :
    P y ↔ P ((h.1 * M * (h⁻¹).1) *ᵥ y) := by
  have key : ∀ N : Matrix (Fin r) (Fin r) A, (∀ i j, N i j ∈ S) → ∀ w : Fin r → A, (∀ i, w i ∈ S) →
      ∀ i, (N *ᵥ w) i ∈ S := fun N hN w hw i => show ∑ j, N i j * w j ∈ S from Subring.sum_mem _ fun j _ => S.mul_mem (hN i j) (hw j)
  rw [hP, hP, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
    ← Matrix.mulVec_mulVec]
  constructor
  · exact key M hMS _
  · intro hw
    have e : (h⁻¹).1 *ᵥ y = Formalism.UG.cT σ M *ᵥ (M *ᵥ ((h⁻¹).1 *ᵥ y)) := by
      rw [Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
    rw [e]
    exact key _ (fun i j => hσ _ (hMS j i)) _ hw
end GlobalTheory.TamOne
