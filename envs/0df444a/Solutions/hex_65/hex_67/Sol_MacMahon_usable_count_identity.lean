-- Prove2me | solution 1 for MacMahon.usable_count_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:14:42.178122+00:00
-- url     : https://prove2.me/submissions/96eb59cd-4aba-4989-b7eb-e4795bd6de42

module
public import Definitions.hex_5b.hex_f9.Def_MacMahon_Counting
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
public import Theorems.hex_37.hex_0a.Thm_MacMahon_usable_rule


set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace MacMahon
theorem _root_.solution (a : Inventory) (hz : DiagonalZero a)
    (i j : Label) (hij : i ≠ j) :
    usableCount a (i,j) + row a i + col a j + a (j,i) = total a + 2*a (i,j) := by
  unfold usableCount
  simp_rw [usable_rule i j hij]
  simp only [DiagonalZero, Fin.forall_fin_succ] at hz
  fin_cases i <;> fin_cases j <;>
    (dsimp only at *; have s3 : (Fin.succ 2 : Label) = 3 := rfl; have s4 : ((Fin.succ 2).succ : Label) = 4 := rfl; have s5 : ((Fin.succ 2).succ.succ : Label) = 5 := rfl; have h0 : ∀ h, (⟨0, h⟩ : Label) = 0 := fun _ => rfl; have h1 : ∀ h, (⟨1, h⟩ : Label) = 1 := fun _ => rfl; have h2 : ∀ h, (⟨2, h⟩ : Label) = 2 := fun _ => rfl; have h3 : ∀ h, (⟨3, h⟩ : Label) = 3 := fun _ => rfl; have h4 : ∀ h, (⟨4, h⟩ : Label) = 4 := fun _ => rfl; have h5 : ∀ h, (⟨5, h⟩ : Label) = 5 := fun _ => rfl; simp only [h0, h1, h2, h3, h4, h5] at *; norm_num [row, col, total, Fintype.sum_prod_type, Fin.sum_univ_succ] at * <;> (simp only [s3, s4, s5] at *; norm_num [Fin.ext_iff, Fin.val_succ] at * <;> omega))
end MacMahon
