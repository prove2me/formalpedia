-- Prove2me | solution 1 for Auto.card_le_of_mem_Eband
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:16:25.428372+00:00
-- url     : https://prove2.me/submissions/16876673-a5a8-446d-9506-d63eb7cd2f1e

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_fc.hex_f1.Thm_Auto_disjoint_Eband
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self



set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
namespace Auto
theorem _root_.solution {D : ℝ} (hD : 0 < D) (ξ : EuclideanSpace ℝ (Fin 3))
    (S : Finset ℕ) (hS : ∀ s ∈ S, ξ ∈ Eband D s) : S.card ≤ 4 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · set m := S.min' hne with hm
    have hsub : S ⊆ Finset.Ico m (m + 4) := by
      intro s hs
      refine Finset.mem_Ico.mpr ⟨S.min'_le s hs, ?_⟩
      by_contra hcon
      have hle : m + 4 ≤ s := by omega
      have hmem : ξ ∈ Eband D m := hS m (S.min'_mem hne)
      exact Set.disjoint_left.mp (disjoint_Eband hD hle) hmem (hS s hs)
    calc S.card ≤ (Finset.Ico m (m + 4)).card := Finset.card_le_card hsub
      _ = 4 := by simp
end Auto
