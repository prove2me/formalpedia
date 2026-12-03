-- Prove2me | solution 1 for ApproxCactus.Main.lemma_10_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:09:10.057161+00:00
-- url     : https://prove2.me/submissions/4463cfa9-50ac-448d-b3ba-563fb5b91e58

import Definitions.hex_8d.hex_7a.Def_ApproxCactus_Main_Crossing

open ApproxCactus.Main
set_option autoImplicit false

private theorem sdiff_card_triangle {V : Type*} [DecidableEq V]
    (A B C : Finset V) : (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  calc
    (A \ C).card ≤ ((A \ B) ∪ (B \ C)).card := by
      apply Finset.card_le_card
      intro v hv
      obtain ⟨ha,hc⟩ := Finset.mem_sdiff.mp hv
      by_cases hb : v ∈ B
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hb,hc⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨ha,hb⟩))
    _ ≤ (A \ B).card + (B \ C).card := Finset.card_union_le _ _

private theorem leEps_transitive {V : Type*} [DecidableEq V]
    {a b c : Finset V × Finset V} {ε δ : ℕ}
    (h : LeEps ε a b) (k : LeEps δ b c) : LeEps (ε + δ) a c := by
  rcases h with ⟨h1,h2⟩
  rcases k with ⟨k1,k2⟩
  constructor
  · have ht := sdiff_card_triangle a.1 b.1 c.1
    change (a.1 \ b.1).card ≤ ε at h1
    change (b.1 \ c.1).card ≤ δ at k1
    change (a.1 \ c.1).card ≤ ε + δ
    omega
  · have ht := sdiff_card_triangle c.2 b.2 a.2
    change (b.2 \ a.2).card ≤ ε at h2
    change (c.2 \ b.2).card ≤ δ at k2
    change (c.2 \ a.2).card ≤ ε + δ
    omega

private theorem close_swap {V : Type*} [DecidableEq V]
    {a b : Finset V × Finset V} {ε : ℕ} (h : Close ε a b) : Close ε a.swap b.swap := by
  rcases h with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
  exact ⟨⟨h4,h3⟩,⟨h2,h1⟩⟩

private theorem nested_transfer {V : Type*} [DecidableEq V]
    {a b a' b' : Finset V × Finset V} {ε δ : ℕ}
    (ha : Close ε a a') (hb : Close ε b b')
    (hn : NestedEps δ a' b') : NestedEps (ε + δ + ε) a b := by
  rcases hn with h | h | h | h
  · exact Or.inl (leEps_transitive (leEps_transitive ha.1 h) hb.2)
  · exact Or.inr (Or.inl (leEps_transitive (leEps_transitive (close_swap ha).1 h) hb.2))
  · exact Or.inr (Or.inr (Or.inl (leEps_transitive (leEps_transitive ha.1 h) (close_swap hb).2)))
  · exact Or.inr (Or.inr (Or.inr
      (leEps_transitive (leEps_transitive (close_swap ha).1 h) (close_swap hb).2)))

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (γ ε : ℕ)
    (hγε : 2 * ε ≤ γ) (S : Set (Finset V × Finset V)) (hS : ∀ s ∈ S, IsSep G s)
    (hsym : IsSymmetric S) (hcc : IsCrossingConnected γ S)
    (f : Finset V × Finset V → Finset V × Finset V)
    (hf : ∀ s ∈ S, IsSep G (f s) ∧ Close ε s (f s))
    (hinv : ∀ s ∈ S, f s.swap = (f s).swap) :
    IsCrossingConnected (γ - 2 * ε) (f '' S) := by
  obtain ⟨hne,hconn⟩ := hcc
  have hcmap {a b : Finset V × Finset V} (ha : a ∈ S) (hb : b ∈ S)
      (hab : CrossEps γ a b) : CrossEps (γ - 2 * ε) (f a) (f b) := by
    intro hn
    apply hab
    have h := nested_transfer (hf a ha).2 (hf b hb).2 hn
    have hsum : ε + (γ - 2 * ε) + ε = γ := by omega
    simpa only [hsum] using h
  constructor
  · exact hne.image f
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    have hmap :
        (fun s t => s ∈ S ∧ t ∈ S ∧ (CrossEps γ s t ∨ t = s.swap)) ≤
        (fun s t => f s ∈ f '' S ∧ f t ∈ f '' S ∧
          (CrossEps (γ - 2 * ε) (f s) (f t) ∨ f t = (f s).swap)) := by
      intro s t hst
      rcases hst with ⟨hs,ht,hcross | hswap⟩
      · exact ⟨⟨s,hs,rfl⟩,⟨t,ht,rfl⟩,Or.inl (hcmap hs ht hcross)⟩
      · exact ⟨⟨s,hs,rfl⟩,⟨t,ht,rfl⟩,Or.inr ((congrArg f hswap).trans (hinv s hs))⟩
    exact Relation.ReflTransGen.lift f hmap a b (hconn a ha b hb)
