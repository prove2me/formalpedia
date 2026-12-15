-- Prove2me | solution 1 for HalfIndMatch.eq_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:13:14.755285+00:00
-- url     : https://prove2.me/submissions/da77346d-65d3-4924-9f03-7e12c41b6c3d

import Mathlib
import Definitions.hex_02.hex_59.Def_LPCommunity_SBMRecovery_Setting
import Definitions.hex_5a.hex_04.Def_HalfIndMatch_IsInducedMatching
import Definitions.hex_c1.hex_a3.Def_HalfIndMatch_Rset

open LPCommunity.SBMRecovery
open HalfIndMatch
open scoped Classical

namespace Eq3Aux

lemma mem_vset {n : ℕ} (M : Finset (Sym2 (Fin n))) (v : Fin n) :
    v ∈ vset M ↔ ∃ e ∈ M, v ∈ e := by
  simp [vset]

lemma mem_Rset {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    v ∈ Rset G S ↔ v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj u v := by
  simp [Rset]

lemma edgeWeight_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n → Fin n → ℝ) :
    0 ≤ edgeWeight G r := by
  unfold edgeWeight
  apply Finset.prod_nonneg
  intro p _
  have h0 : 0 ≤ clamp01 (r p.1 p.2) := le_max_left _ _
  have h1 : clamp01 (r p.1 p.2) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  split_ifs
  · exact h0
  · linarith

lemma spans_iff {n : ℕ} (S : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    SpansMaximal G S ↔ (IsPerfectOn G S ∧ IsIndep G (Rset G S)) := by
  constructor
  · rintro ⟨M, ⟨⟨hM1, hM2⟩, hmax⟩, rfl⟩
    constructor
    · intro v hv
      rw [mem_vset] at hv
      obtain ⟨e, he, hve⟩ := hv
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := (SimpleGraph.mem_edgeSet G).1 (hM1 _ he)
        have main : ∀ x y : Fin n, s(x, y) ∈ M → G.Adj x y →
            ∃! w, w ∈ vset M ∧ G.Adj x w := by
          intro x y hxy hadj
          refine ⟨y, ⟨(mem_vset _ _).2 ⟨_, hxy, Sym2.mem_mk_right _ _⟩, hadj⟩, ?_⟩
          rintro w ⟨hw, hxw⟩
          rw [mem_vset] at hw
          obtain ⟨f, hf, hwf⟩ := hw
          by_cases hef : s(x, y) = f
          · subst hef
            rw [Sym2.mem_iff] at hwf
            rcases hwf with rfl | rfl
            · exact absurd hxw (SimpleGraph.irrefl G)
            · rfl
          · exact absurd hxw (hM2 _ hxy f hf hef x (Sym2.mem_mk_left _ _) w hwf).2
        rw [Sym2.mem_iff] at hve
        rcases hve with rfl | rfl
        · exact main _ _ he hab
        · exact main _ _ (Sym2.eq_swap ▸ he) hab.symm
    · intro a ha b hb hab
      rw [mem_Rset] at ha hb
      have hnot : s(a, b) ∉ M := fun h => ha.1 ((mem_vset _ _).2 ⟨_, h, Sym2.mem_mk_left _ _⟩)
      apply hmax s(a, b) ((SimpleGraph.mem_edgeSet G).2 hab) hnot
      have key : ∀ x ∈ s(a, b), ∀ y, (∃ f ∈ M, y ∈ f) → x ≠ y ∧ ¬ G.Adj x y := by
        intro x hx y hy
        have hyS : y ∈ vset M := (mem_vset _ _).2 hy
        rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact ⟨fun h => ha.1 (h ▸ hyS), fun h => ha.2 y hyS h.symm⟩
        · exact ⟨fun h => hb.1 (h ▸ hyS), fun h => hb.2 y hyS h.symm⟩
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [Finset.mem_insert] at he
        rcases he with rfl | he
        · exact (SimpleGraph.mem_edgeSet G).2 hab
        · exact hM1 e he
      · intro e he f hf hef x hx y hy
        simp only [Finset.mem_insert] at he hf
        rcases he with rfl | he <;> rcases hf with rfl | hf
        · exact absurd rfl hef
        · exact key x hx y ⟨f, hf, hy⟩
        · have := key y hy x ⟨e, he, hx⟩
          exact ⟨fun hh => this.1 hh.symm, fun hh => this.2 hh.symm⟩
        · exact hM2 e he f hf hef x hx y hy
  · rintro ⟨hA, hB⟩
    let M : Finset (Sym2 (Fin n)) :=
      Finset.univ.filter fun e => e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ S
    have hMmem : ∀ e, e ∈ M ↔ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ S := by
      intro e; simp [M]
    have hvs : vset M = S := by
      ext v
      rw [mem_vset]
      constructor
      · rintro ⟨e, he, hve⟩
        exact ((hMmem e).1 he).2 v hve
      · intro hv
        obtain ⟨w, ⟨hwS, hvw⟩, _⟩ := hA v hv
        refine ⟨s(v, w), (hMmem _).2 ⟨(SimpleGraph.mem_edgeSet G).2 hvw, ?_⟩,
          Sym2.mem_mk_left _ _⟩
        intro x hx
        rw [Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · exact hv
        · exact hwS
    -- the other endpoint
    have other : ∀ e ∈ M, ∀ u ∈ e, ∀ w, w ∈ S → G.Adj u w → e = s(u, w) := by
      intro e he u hu w hwS huw
      obtain ⟨he1, he2⟩ := (hMmem e).1 he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := (SimpleGraph.mem_edgeSet G).1 he1
        have haS := he2 a (Sym2.mem_mk_left _ _)
        have hbS := he2 b (Sym2.mem_mk_right _ _)
        rw [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · obtain ⟨z, _, hz⟩ := hA u haS
          rw [hz b ⟨hbS, hab⟩, hz w ⟨hwS, huw⟩]
        · obtain ⟨z, _, hz⟩ := hA u hbS
          rw [hz a ⟨haS, hab.symm⟩, hz w ⟨hwS, huw⟩, Sym2.eq_swap]
    have hind : IsInducedMatching G M := by
      refine ⟨fun e he => ((hMmem e).1 he).1, ?_⟩
      intro e he f hf hef u hu v hv
      have huS := ((hMmem e).1 he).2 u hu
      have hvS := ((hMmem f).1 hf).2 v hv
      constructor
      · rintro rfl
        obtain ⟨w, ⟨hwS, huw⟩, _⟩ := hA u huS
        exact hef ((other e he u hu w hwS huw).trans (other f hf u hv w hwS huw).symm)
      · intro huv
        have h1 := other e he u hu v hvS huv
        have h2 := other f hf v hv u huS huv.symm
        exact hef (h1.trans (Sym2.eq_swap.trans h2.symm))
    refine ⟨M, ⟨hind, ?_⟩, hvs⟩
    intro e he heM hI
    obtain ⟨_, hI2⟩ := hI
    have hcov : ∀ a ∈ e, a ∈ Rset G S := by
      intro a ha
      rw [mem_Rset]
      constructor
      · intro haS
        rw [← hvs, mem_vset] at haS
        obtain ⟨f, hf, haf⟩ := haS
        have hne : e ≠ f := fun hh => heM (hh ▸ hf)
        exact absurd rfl (hI2 e (Finset.mem_insert_self _ _) f (Finset.mem_insert_of_mem hf)
          hne a ha a haf).1
      · intro u huS hua
        rw [← hvs, mem_vset] at huS
        obtain ⟨f, hf, huf⟩ := huS
        have hne : e ≠ f := fun hh => heM (hh ▸ hf)
        exact absurd hua.symm (hI2 e (Finset.mem_insert_self _ _) f
          (Finset.mem_insert_of_mem hf) hne a ha u huf).2
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := (SimpleGraph.mem_edgeSet G).1 he
      exact hB a (hcov a (Sym2.mem_mk_left _ _)) b (hcov b (Sym2.mem_mk_right _ _)) hab

end Eq3Aux

open Eq3Aux in
theorem solution {n : ℕ} (S : Finset (Fin n)) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ G : SimpleGraph (Fin n), SpansMaximal G S ↔ (IsPerfectOn G S ∧ IsIndep G (Rset G S))) ∧
    erProb n p (fun G => SpansMaximal G S) =
      erProb n p (fun G => IsPerfectOn G S) *
        (erProb n p (fun G => IsPerfectOn G S ∧ IsIndep G (Rset G S)) /
          erProb n p (fun G => IsPerfectOn G S)) := by
  refine ⟨spans_iff S, ?_⟩
  have h1 : (fun G : SimpleGraph (Fin n) => SpansMaximal G S) =
      (fun G => IsPerfectOn G S ∧ IsIndep G (Rset G S)) := by
    funext G; exact propext (spans_iff S G)
  rw [h1]
  by_cases hA : erProb n p (fun G => IsPerfectOn G S) = 0
  · rw [hA, zero_mul]
    apply le_antisymm
    · rw [← hA]
      unfold erProb
      apply Finset.sum_le_sum
      intro G _
      apply mul_le_mul_of_nonneg_left _ (edgeWeight_nonneg _ _)
      by_cases h : IsPerfectOn G S <;> by_cases h' : IsIndep G (Rset G S) <;> simp [h, h']
    · unfold erProb
      apply Finset.sum_nonneg
      intro G _
      apply mul_nonneg (edgeWeight_nonneg _ _)
      split_ifs <;> norm_num
  · field_simp
