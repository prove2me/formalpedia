-- Prove2me | solution 1 for Formalism.L2.Col.glm_InJ_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T10:09:28.952504+00:00
-- url     : https://prove2.me/submissions/cf6ea1ed-c344-4cdb-8adf-81bd3dcab9b4

import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_9c.hex_a7.Def_Formalism_LocalToGlobal_HermitianForms_PsiZeroNontrivialCharacter
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Theorems.hex_88.hex_f3.Thm_Formalism_L2_Col_glm_mem_uniUT
import Theorems.hex_bf.hex_85.Thm_Formalism_L2_Col_glm_mem_fixCol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Forms (blkOf entN InJ blkMat)
variable {κ k' : Type} [CommRing κ] [Field k'] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {a t j : ℕ} (ht : 0 < t) (hn : n = a + j * t + 1) (fc : ℕ) (M : GL (Fin n) κ) :
    glmInJ a t fc true (M : Matrix (Fin n) (Fin n) κ) ↔
      M ∈ (uniUT n κ a (List.replicate j t) ⊓ fixCol n κ (a + j * t)) ⊓ fixCol n κ fc := by
  rw [Subgroup.mem_inf, Subgroup.mem_inf, glm_mem_uniUT ht (le_of_eq hn), glm_mem_fixCol, glm_mem_fixCol]
  unfold glmInJ
  have hblk : ∀ x y : Fin n, (y : ℕ) = a + j * t → x ≠ y → blkOf a t x < blkOf a t y := by
    intro x y hy hxy
    have hxl := x.isLt
    have hne : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
    have hx : (x : ℕ) < a + j * t := by omega
    have hyb : blkOf a t y = a + j := by
      unfold blkOf
      rw [if_neg (show ¬ (y : ℕ) < a by omega), show (y : ℕ) - a = j * t by omega, Nat.mul_div_cancel _ ht]
    rw [hyb]
    unfold blkOf
    split_ifs with h
    · omega
    · have h2 : ((x : ℕ) - a) / t < j := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      omega
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, fun x y hy => (h4 rfl x y (by omega)).1⟩, h3⟩
  · rintro ⟨⟨⟨h1, h2⟩, h5⟩, h3⟩
    refine ⟨h1, h2, h3, fun _ x y hy => ⟨h5 x y (by omega), ?_⟩⟩
    by_cases hxy : x = y
    · subst hxy
      exact h5 x x (by omega)
    · rw [if_neg hxy]
      exact h1 y x (hblk x y (by omega) hxy)
end Formalism.L2.Col
