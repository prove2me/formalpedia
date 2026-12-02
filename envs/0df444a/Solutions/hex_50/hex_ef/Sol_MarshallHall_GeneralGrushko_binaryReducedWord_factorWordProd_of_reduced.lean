-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.binaryReducedWord_factorWordProd_of_reduced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:12:15.73407+00:00
-- url     : https://prove2.me/submissions/50ca38fe-9a0a-4b78-bdf9-a2b1db0bd66a

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Theorems.hex_80.hex_76.Thm_MarshallHall_GeneralGrushko_binaryReducedWord_prod
import Theorems.hex_3c.hex_29.Thm_MarshallHall_GeneralGrushko_binaryToIndexed_factorWordProd
import Theorems.hex_ef.hex_0e.Thm_MarshallHall_GeneralGrushko_factorWordLength_eq_zero_iff
import Theorems.hex_d0.hex_d6.Thm_MarshallHall_GeneralGrushko_factorWordLength_one
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_eq_zero_iff
attribute [local simp] MarshallHall.GeneralGrushko.factorWordLength_one
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {u : List (Sum G H)}
    (hne : ∀ a ∈ u, a ≠ Sum.inl 1 ∧ a ≠ Sum.inr 1)
    (hchain : u.IsChain (fun a b =>
      binarySumIndex (G := G) (H := H) a ≠
        binarySumIndex (G := G) (H := H) b)) :
    binaryReducedWord (G := G) (H := H) (factorWordProd u) =
      { toList := u.map (sumToSigma (G := G) (H := H)),
        ne_one := by
          intro z hz
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
          cases a with
          | inl g =>
              change g ≠ (1 : G)
              intro hg
              apply (hne (Sum.inl g) ha).1
              exact congrArg (fun z : G => Sum.inl z) hg
          | inr h =>
              change h ≠ (1 : H)
              intro hh
              apply (hne (Sum.inr h) ha).2
              exact congrArg (fun z : H => Sum.inr z) hh,
        chain_ne := by
          rw [List.isChain_map]
          exact hchain.imp (by
            intro a b hab
            simpa only [sumToSigma_fst] using hab) } := by
  let w : Monoid.CoprodI.Word (binaryFamily G H) :=
    { toList := u.map (sumToSigma (G := G) (H := H)),
      ne_one := by
        intro z hz
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
        cases a with
        | inl g =>
            change g ≠ (1 : G)
            intro hg
            apply (hne (Sum.inl g) ha).1
            exact congrArg (fun z : G => Sum.inl z) hg
        | inr h =>
            change h ≠ (1 : H)
            intro hh
            apply (hne (Sum.inr h) ha).2
            exact congrArg (fun z : H => Sum.inr z) hh,
      chain_ne := by
        rw [List.isChain_map]
        exact hchain.imp (by
          intro a b hab
          simpa only [sumToSigma_fst] using hab) }
  have hprod : Monoid.CoprodI.Word.prod w =
      binaryToIndexed (G := G) (H := H) (factorWordProd u) := by
    rw [binaryToIndexed_factorWordProd]
    dsimp [w, Monoid.CoprodI.Word.prod]
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro a ha
    cases a <;> rfl
  apply (Monoid.CoprodI.Word.equiv (M := binaryFamily G H)).symm.injective
  change Monoid.CoprodI.Word.prod
      (binaryReducedWord (G := G) (H := H) (factorWordProd u)) =
    Monoid.CoprodI.Word.prod w
  rw [binaryReducedWord_prod]
  exact hprod.symm
end MarshallHall.GeneralGrushko
