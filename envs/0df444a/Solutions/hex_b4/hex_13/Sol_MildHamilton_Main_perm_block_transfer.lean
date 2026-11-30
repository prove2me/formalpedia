-- Prove2me | solution 1 for MildHamilton.Main.perm_block_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:24:34.556118+00:00
-- url     : https://prove2.me/submissions/4c9907ec-661d-45b1-be1b-676a908181b8

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral

open Finset

namespace MHx_HG

open Classical

lemma fibre_count {G β : Type*} [Fintype G] [Group G] (F : G → β) (S : Finset β)
    (hF : ∀ g, F g ∈ S)
    (hT : ∀ b ∈ S, ∀ b' ∈ S, ∃ τ : G, ∀ g, F g = b → F (τ * g) = b')
    (P : β → Prop) :
    ((univ : Finset G).filter (fun g => P (F g))).card * S.card =
      (S.filter P).card * Fintype.card G := by
  set fib : β → Finset G := fun b => (univ : Finset G).filter (fun g => F g = b) with hfib
  have hle : ∀ b ∈ S, ∀ b' ∈ S, (fib b).card ≤ (fib b').card := by
    intro b hb b' hb'
    obtain ⟨τ, hτ⟩ := hT b hb b' hb'
    refine card_le_card_of_injOn (fun g => τ * g) ?_ ?_
    · intro g hg
      simp only [hfib, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hg ⊢
      exact hτ g hg
    · intro g1 _ g2 _ h
      exact mul_left_cancel h
  set c := (fib (F 1)).card
  have hc : ∀ b ∈ S, (fib b).card = c :=
    fun b hb => le_antisymm (hle b hb _ (hF 1)) (hle _ (hF 1) b hb)
  have hG : Fintype.card G = S.card * c := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := F) (t := S) (fun g _ => hF g)]
    rw [sum_congr rfl hc, sum_const, smul_eq_mul]
  have hA : ((univ : Finset G).filter (fun g => P (F g))).card = (S.filter P).card * c := by
    rw [card_eq_sum_card_fiberwise (f := F) (t := S.filter P)]
    · rw [show (S.filter P).card * c = ∑ b ∈ S.filter P, c by rw [sum_const, smul_eq_mul]]
      refine sum_congr rfl (fun b hb => ?_)
      rw [← hc b (mem_filter.mp hb).1]
      congr 1
      ext g
      simp only [mem_filter, mem_univ, true_and, hfib]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ (mem_filter.mp hb).2, h⟩
    · intro g hg
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hg
      simp only [coe_filter, Set.mem_setOf_eq]
      exact ⟨hF g, hg⟩
  rw [hA, hG]; ring

lemma transfer {G β : Type*} [Fintype G] [Group G] (F : G → β) (S : Finset β)
    (hF : ∀ g, F g ∈ S)
    (hT : ∀ b ∈ S, ∀ b' ∈ S, ∃ τ : G, ∀ g, F g = b → F (τ * g) = b')
    (P : β → Prop) (x : ℝ) (h : MildHamilton.Main.UniformProbLE S P x) :
    MildHamilton.Main.UniformProbLE (univ : Finset G) (fun g => P (F g)) x := by
  unfold MildHamilton.Main.UniformProbLE at h ⊢
  have key := fibre_count F S hF hT P
  have hS : (0 : ℝ) < S.card := by
    have : 0 < S.card := card_pos.mpr ⟨_, hF 1⟩
    exact_mod_cast this
  have key' : (((univ : Finset G).filter (fun g => P (F g))).card : ℝ) * S.card =
      ((S.filter P).card : ℝ) * Fintype.card G := by exact_mod_cast key
  rw [card_univ]
  have hG : (0 : ℝ) ≤ Fintype.card G := by positivity
  have : (((univ : Finset G).filter (fun g => P (F g))).card : ℝ) * S.card ≤
      (x * Fintype.card G) * S.card := by
    rw [key']; nlinarith
  exact le_of_mul_le_mul_right this hS

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma exists_perm_pair (U W U' W' : Finset α) (hUW : Disjoint U W) (hUW' : Disjoint U' W')
    (hU : U.card = U'.card) (hW : W.card = W'.card) :
    ∃ τ : Equiv.Perm α, U.map τ.toEmbedding = U' ∧ W.map τ.toEmbedding = W' := by
  let eU : ↥U ≃ ↥U' := Fintype.equivOfCardEq (by simp [hU])
  let eW : ↥W ≃ ↥W' := Fintype.equivOfCardEq (by simp [hW])
  let e : {x // x ∈ U ∪ W} ≃ {x // x ∈ U' ∪ W'} :=
    (Equiv.Finset.union U W hUW).symm.trans
      ((Equiv.sumCongr eU eW).trans (Equiv.Finset.union U' W' hUW'))
  refine ⟨e.extendSubtype, ?_, ?_⟩
  · apply eq_of_subset_of_card_le
    · intro y hy
      simp only [mem_map, Equiv.toEmbedding_apply] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Equiv.extendSubtype_apply_of_mem e x (mem_union_left _ hx)]
      simp only [e, Equiv.trans_apply]
      rw [Equiv.Finset.union_symm_left hUW hx]
      simp
    · rw [card_map, hU]
  · apply eq_of_subset_of_card_le
    · intro y hy
      simp only [mem_map, Equiv.toEmbedding_apply] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Equiv.extendSubtype_apply_of_mem e x (mem_union_right _ hx)]
      simp only [e, Equiv.trans_apply]
      rw [Equiv.Finset.union_symm_right hUW hx]
      simp
    · rw [card_map, hW]

lemma perm_map_mul (I : Finset α) (τ σ : Equiv.Perm α) :
    I.map (τ * σ).toEmbedding = (I.map σ.toEmbedding).map τ.toEmbedding := by
  rw [map_map]; rfl

end MHx_HG

open MHx_HG in
open Classical in
theorem solution {α : Type*} [Fintype α] [DecidableEq α] :
    (∀ (I : Finset α) (P : Finset α → Prop) (x : ℝ),
      MildHamilton.Main.UniformProbLE (Finset.powersetCard I.card (Finset.univ : Finset α)) P x →
      MildHamilton.Main.UniformProbLE (Finset.univ : Finset (Equiv.Perm α))
        (fun σ => P (I.map σ.toEmbedding)) x) ∧
    (∀ (I J : Finset α) (P : Finset α × Finset α → Prop) (x : ℝ), Disjoint I J → I.card = J.card →
      MildHamilton.Main.UniformProbLE
        (((Finset.powersetCard I.card (Finset.univ : Finset α)) ×ˢ
          (Finset.powersetCard I.card (Finset.univ : Finset α))).filter fun UW => Disjoint UW.1 UW.2) P x →
      MildHamilton.Main.UniformProbLE (Finset.univ : Finset (Equiv.Perm α))
        (fun σ => P (I.map σ.toEmbedding, J.map σ.toEmbedding)) x) := by
  refine ⟨fun I P x h => ?_, fun I J P x hIJ hc h => ?_⟩
  · refine transfer (fun σ : Equiv.Perm α => I.map σ.toEmbedding) _ ?_ ?_ P x h
    · intro σ; simp
    · intro b hb b' hb'
      simp only [mem_powersetCard, subset_univ, true_and] at hb hb'
      obtain ⟨τ, hτ, -⟩ := exists_perm_pair b ∅ b' ∅ (disjoint_empty_right _)
        (disjoint_empty_right _) (by rw [hb, hb']) rfl
      refine ⟨τ, fun σ hσ => ?_⟩
      rw [perm_map_mul, hσ, hτ]
  · refine transfer (fun σ : Equiv.Perm α => (I.map σ.toEmbedding, J.map σ.toEmbedding)) _ ?_ ?_ P x h
    · intro σ
      simp only [mem_filter, mem_product, mem_powersetCard, subset_univ, true_and, card_map]
      refine ⟨?_, (disjoint_map _).mpr hIJ⟩
      simp [hc]
    · intro b hb b' hb'
      simp only [mem_filter, mem_product, mem_powersetCard, subset_univ, true_and] at hb hb'
      obtain ⟨τ, h1, h2⟩ := exists_perm_pair b.1 b.2 b'.1 b'.2 hb.2 hb'.2
        (by rw [hb.1.1, hb'.1.1]) (by rw [hb.1.2, hb'.1.2])
      refine ⟨τ, fun σ hσ => ?_⟩
      subst hσ
      rw [perm_map_mul, perm_map_mul, h1, h2]
