-- Prove2me | solution 1 for GraphRemoval.le_labelledCopyCount_of_deleteFar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:42:23.641862+00:00
-- url     : https://prove2.me/submissions/9b7e3ab9-af3b-4625-9f8a-dd0796ab00cd

module
public import Mathlib
public import Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
public import Definitions.hex_36.hex_a7.Def_RemovalLib_GraphRemoval
public import Theorems.hex_af.hex_84.Thm_GraphRemoval_card_copies_ge
public import Theorems.hex_72.hex_6e.Thm_CliqueRemoval_card_bound
public import Theorems.hex_69.hex_73.Thm_P2M_CliqueRemoval_regularityReduced_edges_card_aux__08829fa9b514


set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open GraphRemoval
namespace GraphRemoval
theorem _root_.solution {β : Type} [Fintype β] (H : SimpleGraph β) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.DeleteFar (fun G' ↦ H.Free G') (ε * (card α ^ 2 : ℕ)) →
        δ * card α ^ card β ≤ G.labelledCopyCount H := by
  classical
  set k := card β with hk
  rcases isEmpty_or_nonempty β with hβ | hβ
  · refine ⟨1, one_pos, fun α _ _ G _ _ => ?_⟩
    have hk0 : k = 0 := Fintype.card_eq_zero
    rw [hk0, pow_zero, mul_one, Nat.one_le_cast, Nat.one_le_iff_ne_zero, Ne,
      labelledCopyCount_eq_zero]
    exact fun h => h ⟨Hom.toCopy ⟨isEmptyElim, fun {a} => isEmptyElim a⟩ (fun a => isEmptyElim a)⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Fintype.card_pos
  set ε₁ : ℝ := min ε 1 with hε₁_def
  have hε₁ : 0 < ε₁ := lt_min hε one_pos
  have hε₁1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  set d : ℝ := ε₁ / 8 with hd_def
  have hd : 0 < d := by positivity
  have hd₁ : d ≤ 1 := by linarith
  set D : ℝ := d ^ k with hD_def
  have hD : 0 < D := by positivity
  set η : ℝ := min (ε₁ / 8) (D / (2 * k + 1)) with hη_def
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηε : η ≤ ε₁ / 8 := min_le_left _ _
  have hη₁ : η ≤ 1 := by linarith
  have hηd : 2 * k * η ≤ D := by
    have h1 : η ≤ D / (2 * k + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  set l : ℕ := ⌈4 / ε₁⌉₊ with hl_def
  have hl : 4 / ε₁ ≤ l := Nat.le_ceil _
  set B : ℕ := SzemerediRegularity.bound η l with hB_def
  have hB : (0 : ℝ) < B := by positivity
  set T : ℕ := l + ⌈8 * k * B / D⌉₊ with hT_def
  set δ : ℝ := min (1 / ((T : ℝ) + 1) ^ k) ((D / 4) ^ k * (1 / (2 * B)) ^ k) with hδ_def
  have hδ1 : δ ≤ 1 / ((T : ℝ) + 1) ^ k := min_le_left _ _
  have hδ2 : δ ≤ (D / 4) ^ k * (1 / (2 * B)) ^ k := min_le_right _ _
  refine ⟨δ, by positivity, fun α _ _ G _ hG => ?_⟩
  have hδ0 : 0 ≤ δ := by positivity
  obtain hn | hn := Nat.eq_zero_or_pos (card α)
  · rw [hn, Nat.cast_zero, zero_pow (Fintype.card_ne_zero), mul_zero]
    positivity
  have hG₁ : G.DeleteFar (fun G' ↦ H.Free G') (ε₁ * (card α ^ 2 : ℕ)) :=
    hG.mono (by gcongr)
  have hnc : ¬ H.Free G := by
    intro h
    have := hG (s := ∅) (empty_subset _) (by simpa only [coe_empty, deleteEdges_empty] using h)
    rw [Finset.card_empty, Nat.cast_zero] at this
    have : (0 : ℝ) < ε * (card α ^ 2 : ℕ) := by positivity
    linarith
  rcases le_total (card α) T with hT' | hT'
  · have h1 : (1 : ℝ) ≤ G.labelledCopyCount H := by
      rw [Nat.one_le_cast, Nat.one_le_iff_ne_zero, Ne, labelledCopyCount_eq_zero]
      exact hnc
    calc δ * card α ^ k ≤ 1 / ((T : ℝ) + 1) ^ k * ((T : ℝ) + 1) ^ k := by
          gcongr
          exact_mod_cast hT'.trans (Nat.le_succ T)
      _ = 1 := by field_simp
      _ ≤ _ := h1
  · have : Nonempty α := Fintype.card_pos_iff.1 hn
    have hl' : l ≤ card α := le_trans (Nat.le_add_right _ _) hT'
    have hn8 : 8 * k * B / D ≤ card α := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast le_trans (Nat.le_add_left _ _) hT'
    obtain ⟨P, hP₁, hP₂, hP₃, hP₄⟩ := szemeredi_regularity G hη hl'
    have hP' : 4 / ε₁ ≤ #P.parts := hl.trans (Nat.cast_le.2 hP₂)
    have hedges := CliqueRemoval.regularityReduced_edges_card_aux' hε₁ hη hηε hP₁ hP₄ hP'
    have hnc' : ¬ H.Free (G.regularityReduced P η (ε₁ / 4)) := by
      intro h
      have := (deleteFar_iff.1 hG₁) regularityReduced_le h
      linarith
    obtain ⟨φ⟩ := not_not.1 hnc'
    let s : β → Finset α := fun x => P.part (φ x)
    have hs : ∀ x y, H.Adj x y → ∀ A ⊆ s x, ∀ B ⊆ s y, η * #(s x) ≤ #A → η * #(s y) ≤ #B →
        d ≤ G.edgeDensity A B := by
      intro x y hxy A hA B' hB' hA' hB''
      have hadj : (G.regularityReduced P η (ε₁ / 4)).Adj (φ x) (φ y) := by
        simpa using φ.toHom.map_adj hxy
      obtain ⟨-, X, hX, Y, hY, hxX, hyY, hXY, hu, hdens⟩ := hadj
      have h1 : s x = X := P.part_eq_of_mem hX hxX
      have h2 : s y = Y := P.part_eq_of_mem hY hyY
      rw [h1] at hA hA'
      rw [h2] at hB' hB''
      have := hu hA hB' (by rw [mul_comm]; exact hA') (by rw [mul_comm]; exact hB'')
      rw [abs_sub_lt_iff] at this
      linarith
    have hsize : ∀ x, 4 * k ≤ D * #(s x) := by
      intro x
      have hb := CliqueRemoval.card_bound hP₁ hP₃ (P.part_mem.2 (mem_univ (φ x)))
      rw [div_le_iff₀ (by positivity)] at hb hn8
      have : D * (card α) ≤ D * (#(s x) * (2 * B)) := by gcongr
      have h3 : 4 * k * (2 * B) ≤ D * #(s x) * (2 * B) := by nlinarith
      exact le_of_mul_le_mul_right h3 (by positivity)
    have hcount := card_copies_ge H G s hη hη₁ hd hd₁ hηd hsize hs
    have hinj : Nat.card {f : β ↪ α // (∀ x, f x ∈ s x) ∧ ∀ x y, H.Adj x y → G.Adj (f x) (f y)}
        ≤ G.labelledCopyCount H := by
      rw [labelledCopyCount, Fintype.card_eq_nat_card]
      refine Nat.card_le_card_of_injective
        (fun p => Hom.toCopy ⟨p.1, fun h => p.2.2 _ _ h⟩ p.1.injective) ?_
      intro p q h
      have := congrArg (fun c : H.Copy G => (c : β → α)) h
      exact Subtype.ext (DFunLike.coe_injective this)
    calc δ * card α ^ k ≤ (D / 4) ^ k * (1 / (2 * B)) ^ k * card α ^ k := by gcongr
      _ = (D / 4) ^ k * (card α / (2 * B : ℝ)) ^ k := by
          rw [mul_assoc, ← mul_pow, one_div_mul_eq_div]
      _ = (D / 4) ^ k * ∏ _x : β, (card α / (2 * B : ℝ)) := by
          rw [prod_const, card_univ, ← hk]
      _ ≤ (D / 4) ^ k * ∏ x, (#(s x) : ℝ) := by
          gcongr with x
          exact CliqueRemoval.card_bound hP₁ hP₃ (P.part_mem.2 (mem_univ _))
      _ ≤ _ := hcount
      _ ≤ _ := by exact_mod_cast hinj
end GraphRemoval
