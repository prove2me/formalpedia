-- Prove2me | solution 1 for DynEdgeOrient.exists_alpha_orientation
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T13:46:37.995549+00:00
-- url     : https://prove2.me/submissions/7a1823e4-f50b-41ef-b26b-6a6c11ad4086

import Mathlib
import Definitions.hex_ce.hex_b7.Def_DynEdgeOrient_Orientation

namespace Sol_DEO

open DynEdgeOrient

theorem main {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (ends : E → V × V) (F : Finset E) (α : ℕ)
    (harb : ArboricityLE ends F α) :
    ∃ σ : E → Bool, ∀ v, outDeg ends F σ v ≤ α := by
  classical
  -- endpoints of an edge
  let ep : F → Finset V := fun e => {(ends e.1).1, (ends e.1).2}
  let t : F → Finset (V × Fin α) := fun e => ep e ×ˢ Finset.univ
  have hall : ∀ s : Finset F, s.card ≤ (s.biUnion t).card := by
    intro s
    set N := s.biUnion ep with hN
    have h1 : N ×ˢ (Finset.univ : Finset (Fin α)) ⊆ s.biUnion t := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, and_true, hN, Finset.mem_biUnion] at hp
      obtain ⟨e, he, hpe⟩ := hp
      exact Finset.mem_biUnion.2 ⟨e, he, Finset.mem_product.2 ⟨hpe, Finset.mem_univ _⟩⟩
    have h2 : (s.map (Function.Embedding.subtype _)) ⊆ edgesIn ends F N := by
      intro e he
      simp only [Finset.mem_map, Function.Embedding.coe_subtype] at he
      obtain ⟨x, hx, rfl⟩ := he
      simp only [edgesIn, Finset.mem_filter]
      refine ⟨x.2, ?_, ?_⟩
      · exact Finset.mem_biUnion.2 ⟨x, hx, by simp [ep]⟩
      · exact Finset.mem_biUnion.2 ⟨x, hx, by simp [ep]⟩
    calc s.card = (s.map (Function.Embedding.subtype _)).card := (Finset.card_map _).symm
      _ ≤ (edgesIn ends F N).card := Finset.card_le_card h2
      _ ≤ α * (N.card - 1) := harb N
      _ ≤ α * N.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = (N ×ˢ (Finset.univ : Finset (Fin α))).card := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
      _ ≤ (s.biUnion t).card := Finset.card_le_card h1
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  let σ : E → Bool := fun e =>
    if h : e ∈ F then decide ((f ⟨e, h⟩).1 = (ends e).1) else true
  refine ⟨σ, fun v => ?_⟩
  have htail : ∀ e (h : e ∈ F), tail ends σ e = (f ⟨e, h⟩).1 := by
    intro e h
    have hm := hft ⟨e, h⟩
    simp only [t, ep, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, and_true] at hm
    by_cases hc : (f ⟨e, h⟩).1 = (ends e).1
    · simp [tail, σ, h, hc]
    · have : (f ⟨e, h⟩).1 = (ends e).2 := hm.resolve_left hc
      simp only [tail, σ, h, dif_pos, this]
      have hne : ¬ (ends e).2 = (ends e).1 := this ▸ hc
      simp [hne]
  -- injection from the out-edges of v into {v} × Fin α
  unfold outDeg
  have hmap : (F.filter (fun e => tail ends σ e = v)) =
      (F.attach.filter (fun x => tail ends σ x.1 = v)).map (Function.Embedding.subtype _) := by
    ext e; simp [and_comm]
  rw [hmap, Finset.card_map]
  calc (F.attach.filter (fun x => tail ends σ x.1 = v)).card
      ≤ (({v} : Finset V) ×ˢ (Finset.univ : Finset (Fin α))).card := by
        apply Finset.card_le_card_of_injOn f
        · intro x hx
          have hx' : tail ends σ x.1 = v := by simpa using hx
          rw [htail x.1 x.2] at hx'
          clear hx
          simp [← hx']
        · exact hfinj.injOn
    _ = α := by simp

end Sol_DEO

open DynEdgeOrient in
theorem solution {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (ends : E → V × V) (hends : ∀ e, (ends e).1 ≠ (ends e).2) (F : Finset E) (α : ℕ)
    (harb : ArboricityLE ends F α) :
    ∃ σ : E → Bool, ∀ v, outDeg ends F σ v ≤ α :=
  Sol_DEO.main ends F α harb
