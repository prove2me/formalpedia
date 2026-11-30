-- Prove2me | solution 1 for BinaryThreeLCC.Main.kikuchi_edge_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-30T09:09:43.516107+00:00
-- url     : https://prove2.me/submissions/65267fae-900a-4b88-bebc-8e6638a3495f

import Definitions.hex_45.hex_60.Def_BinaryThreeLCC_Main_Kikuchi

namespace BinaryThreeLCC.Main

lemma ke_tel {W : Type*} [AddCommGroup W] : ∀ (r : ℕ) (f : Fin (r + 1) → W),
    ∑ j : Fin r, (f j.succ - f j.castSucc) = f (Fin.last r) - f 0 := by
  intro r
  induction r with
  | zero => intro f; simp
  | succ r ih =>
    intro f
    rw [Fin.sum_univ_castSucc]
    have := ih (fun i => f i.castSucc)
    simp only [Fin.succ_castSucc] at this ⊢
    rw [this]
    simp [Fin.succ_last]

lemma ke_two {W : Type*} [AddCommGroup W] [Module Bit W] (x : W) : x + x = 0 := by
  have : x + x = (2 : Bit) • x := by rw [two_smul]
  rw [this, show (2 : Bit) = 0 from rfl, zero_smul]

lemma ke_neg {W : Type*} [AddCommGroup W] [Module Bit W] (x : W) : -x = x := by
  have := ke_two x
  rw [neg_eq_iff_add_eq_zero]; exact this

lemma ke_mem {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
    {W : Type*} [AddCommGroup W] [Module Bit W]
    (H : TupleSystem Ω Λ) (v : Ω → W) (w : Λ → W) (hparity : TupleParity H v w)
    (t : OrderedTuple Ω Λ) (ht : t ∈ transitionTuples H) :
    v t.1 + w t.2.1 + w t.2.2.1 + v t.2.2.2 = 0 := by
  classical
  have fake : ∀ u a, v u + w a + w a + v u = 0 := by
    intro u a
    have h1 := ke_two (v u); have h2 := ke_two (w a)
    calc v u + w a + w a + v u = (v u + v u) + (w a + w a) := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  unfold transitionTuples at ht
  simp only [Multiset.mem_sum, Finset.mem_univ, true_and] at ht
  obtain ⟨u, a, ht⟩ := ht
  split_ifs at ht with hne
  · simp only [Multiset.mem_sum] at ht
    obtain ⟨p, hp, ht⟩ := ht
    rw [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · unfold completions at hp
      rw [Finset.mem_biUnion] at hp
      obtain ⟨s, hs, hp⟩ := hp
      split_ifs at hp with hc
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp
        have hcard : (s.2.1.erase a).card = 1 := by
          rw [Finset.card_erase_of_mem hc.2, H.pairs s hs]
        obtain ⟨c, hcE⟩ := Finset.card_eq_one.1 hcard
        have hbc : b = c := by rw [hcE] at hb; simpa using hb
        subst hbc
        have hsum : ∑ x ∈ s.2.1, w x = w a + w b := by
          rw [← Finset.add_sum_erase _ _ hc.2, hcE, Finset.sum_singleton]
        have := hparity s hs
        rw [hsum, hc.1] at this
        simpa [add_assoc] using this
      · simp at hp
    · exact fake u a
  · rw [Multiset.eq_of_mem_replicate ht]; exact fake u a

theorem kikuchi_edge_identity' {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
    {W : Type*} [AddCommGroup W] [Module Bit W]
    (H : TupleSystem Ω Λ) (v : Ω → W) (w : Λ → W) (hparity : TupleParity H v w)
    (C : Finset Ω) (r : ℕ) (hr : 1 ≤ r) (e : Chain H C r) :
    leftVector v w (chainLeft e) + rightVector w (chainRight e) =
      v (chainHead e).val := by
  obtain ⟨⟨u, E⟩, h0, hE⟩ := e
  have step : ∀ j : Fin r, w (tupleAt H (E j)).2.1 + w (tupleAt H (E j)).2.2.1 =
      v (u j.succ) - v (u j.castSucc) := by
    intro j
    have hm : tupleAt H (E j) ∈ transitionTuples H := by
      have : tupleAt H (E j) ∈ transitionList H := List.get_mem _ _
      unfold transitionList at this
      exact Multiset.mem_toList.1 this
    have := ke_mem H v w hparity _ hm
    rw [(hE j).1, (hE j).2] at this
    rw [sub_eq_add_neg, ke_neg]
    have h2 := ke_two (v (u j.castSucc))
    have h3 := ke_two (v (u j.succ))
    calc _ = (v (u j.castSucc) + w (tupleAt H (E j)).2.1 + w (tupleAt H (E j)).2.2.1
          + v (u j.succ)) + (v (u j.castSucc) + v (u j.succ)) - (v (u j.castSucc) + v (u j.castSucc))
          - (v (u j.succ) + v (u j.succ)) := by abel
      _ = _ := by rw [this, h2, h3]; abel
  simp only [leftVector, rightVector, chainLeft, chainRight, chainHead]
  have : ∑ j, w (tupleAt H (E j)).2.1 + ∑ j, w (tupleAt H (E j)).2.2.1 =
      v (u (Fin.last r)) - v (u 0) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => step j]
    exact ke_tel r (fun i => v (u i))
  rw [add_assoc, this, sub_eq_add_neg, ke_neg, ← add_assoc, ke_two, zero_add]

end BinaryThreeLCC.Main

open BinaryThreeLCC.Main

theorem solution {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
    {W : Type*} [AddCommGroup W] [Module Bit W]
    (H : TupleSystem Ω Λ) (v : Ω → W) (w : Λ → W) (hparity : TupleParity H v w)
    (C : Finset Ω) (r : ℕ) (hr : 1 ≤ r) (e : Chain H C r) :
    leftVector v w (chainLeft e) + rightVector w (chainRight e) =
      v (chainHead e).val := kikuchi_edge_identity' H v w hparity C r hr e
