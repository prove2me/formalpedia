-- Prove2me | solution 1 for NUS.mem_rectangle_of_liveLabels_eq_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:35:38.502969+00:00
-- url     : https://prove2.me/submissions/8e77eb33-55d6-457e-b6d1-3711625c9001

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_87.hex_11.Thm_NUS_liveLabels_mk
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_36.hex_c3.Thm_NUS_multiset_pair_eq_pair
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {n : ℕ} {V : Type*} [DecidableEq V]
    (B : LiveBlocks n V) {i j : V} (_hij : i ≠ j) {t : Sym2 (Fin n)}
    (ht : liveLabels B t = {i, j}) :
    t ∈ MinimalNUS.rectangle (B.block i) (B.block j) := by
  induction t using Sym2.inductionOn with
  | hf a b =>
      rw [liveLabels_mk] at ht
      rcases hOA : B.owner a with _ | u
      · have hc := congrArg Multiset.card ht
        simp [hOA] at hc
        rcases hOB : B.owner b with _ | v <;> simp [hOB] at hc
      rcases hOB : B.owner b with _ | v
      · have hc := congrArg Multiset.card ht
        simp [hOA, hOB] at hc
      have huv : ({u, v} : Multiset V) = {i, j} := by
        simpa [hOA, hOB, Multiset.insert_eq_cons] using ht
      rcases (multiset_pair_eq_pair.mp huv) with ⟨hui, hvj⟩ | ⟨huj, hvi⟩
      · subst u; subst v
        exact ⟨a, (B.mem_block_iff a i).mpr hOA, b,
          (B.mem_block_iff b j).mpr hOB, rfl⟩
      · subst u; subst v
        rw [Sym2.eq_swap]
        exact ⟨b, (B.mem_block_iff b i).mpr hOB, a,
          (B.mem_block_iff a j).mpr hOA, rfl⟩
end NUS
