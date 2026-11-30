-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.mem_span_of_mem_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:50:32.959962+00:00
-- url     : https://prove2.me/submissions/67ab2b0b-2c85-4564-8451-83d186634fa8

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]
namespace GlobalTheory.ZM.FormsFamily
theorem _root_.solution {B : Type} [CommRing B] (φ : R →+* B) (I : Ideal (MvPolynomial σ R))
    {F : MvPolynomial σ B} (hF : F ∈ I.map (map φ)) : F ∈ Submodule.span B (map φ '' (I : Set (MvPolynomial σ R))) := by
  have hX : ∀ (i : σ), ∀ G ∈ Submodule.span B (map φ '' (I : Set (MvPolynomial σ R))),
      X i * G ∈ Submodule.span B (map φ '' (I : Set (MvPolynomial σ R))) := by
    intro i G hG
    induction hG using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      exact Submodule.subset_span ⟨X i * y, I.mul_mem_left _ hy, by simp⟩
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  have hm : ∀ (a : MvPolynomial σ B), ∀ G ∈ Submodule.span B (map φ '' (I : Set (MvPolynomial σ R))),
      a * G ∈ Submodule.span B (map φ '' (I : Set (MvPolynomial σ R))) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C b => intro G hG; rw [C_mul']; exact Submodule.smul_mem _ _ hG
    | add p q hp hq => intro G hG; rw [add_mul]; exact add_mem (hp G hG) (hq G hG)
    | mul_X p i hp => intro G hG; rw [mul_assoc]; exact hp _ (hX i G hG)
  induction hF using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => simp
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact hm a x hx
end GlobalTheory.ZM.FormsFamily
