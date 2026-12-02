-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.reducedWord_of_sumList
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:22:04.512364+00:00
-- url     : https://prove2.me/submissions/ab1a0707-d343-4d1b-888b-26ac0bfd7a43

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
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
    ∃ w : Monoid.CoprodI.Word (binaryFamily G H),
      w.toList = u.map (sumToSigma (G := G) (H := H)) := by
  let v : List (Sigma (binaryFamily G H)) :=
    u.map (sumToSigma (G := G) (H := H))
  have hv_ne : ∀ z ∈ v, z.2 ≠ 1 := by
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
        exact congrArg (fun z : H => Sum.inr z) hh
  have hv_chain : v.IsChain (fun a b => a.1 ≠ b.1) := by
    dsimp [v]
    rw [List.isChain_map]
    exact hchain.imp (by
      intro a b hab
      simpa only [sumToSigma_fst] using hab)
  exact ⟨{ toList := v, ne_one := hv_ne, chain_ne := hv_chain }, rfl⟩
end MarshallHall.GeneralGrushko
