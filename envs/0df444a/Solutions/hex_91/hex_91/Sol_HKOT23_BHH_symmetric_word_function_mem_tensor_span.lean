-- Prove2me | solution 1 for HKOT23.BHH.symmetric_word_function_mem_tensor_span
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:40.265001+00:00
-- url     : https://prove2.me/submissions/a83c262b-5fe5-4af7-9b29-6e5619e71681

import Definitions.hex_1f.hex_a0.Def_HKOT23Verified_HKOT23SymmetricTensorSpan
import Mathlib
import Theorems.hex_13.hex_dc.Thm_HKOT23_BHH_wordMultiplicity_eq_iff_permutation
import Theorems.hex_0b.hex_dc.Thm_HKOT23_BHH_word_multiplicity_indicator_mem_tensor_span
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {K : Type*}
    [Fintype K] [DecidableEq K] (r : ℕ) (f : (Fin r → K) → ℂ)
    (hsym : ∀ (π : Equiv.Perm (Fin r)) (w : Fin r → K),f (w ∘ π)=f w) :
    f ∈ Submodule.span ℂ (Set.range (fun x : K → ℂ => fun w : Fin r → K => ∏ i,x (w i))) := by
  classical
  let S := Finset.univ.image (HKOT23.BHH.wordMultiplicity (K := K) (r := r))
  let value := fun a : S => f (Classical.choose (Finset.mem_image.mp a.property))
  have hconst (w v : Fin r → K) (h : HKOT23.BHH.wordMultiplicity w=HKOT23.BHH.wordMultiplicity v) : f w=f v := by
    obtain ⟨π,hπ⟩ := (HKOT23.BHH.wordMultiplicity_eq_iff_permutation w v).mp h
    rw [← hπ]
    exact hsym π v
  have hdecomp : f=∑ a : S,value a •
      (fun w : Fin r → K => if HKOT23.BHH.wordMultiplicity w=a.val then (1:ℂ) else 0) := by
    funext w
    let a : S := ⟨HKOT23.BHH.wordMultiplicity w,Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩
    have htest (b : S) : HKOT23.BHH.wordMultiplicity w=b.val ↔ b=a := by
      constructor
      · intro h
        exact Subtype.ext h.symm
      · intro h
        exact congrArg Subtype.val h.symm
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,htest,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    apply hconst
    exact (Classical.choose_spec (Finset.mem_image.mp a.property)).2.symm
  rw [hdecomp]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.smul_mem
  exact HKOT23.BHH.word_multiplicity_indicator_mem_tensor_span r a.val
