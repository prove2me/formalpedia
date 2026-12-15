-- Prove2me | solution 1 for UncrowdedColoring.lemma_4_10
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:41:56.814838+00:00
-- url     : https://prove2.me/submissions/c775bf16-2b43-49a6-b7b0-6e0c75d0c6b8

import Mathlib
import Definitions.hex_36.hex_29.Def_UncrowdedColoring_IsCompatible
import Definitions.hex_a0.hex_34.Def_UncrowdedColoring_SatisfiesP
import Definitions.hex_2f.hex_c1.Def_UncrowdedColoring_nibblePsi

open scoped Classical

open UncrowdedColoring

theorem solution (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ d₀ : ℕ, ∀ d : ℝ, (d₀ : ℝ) ≤ d →
      ∀ (V : Type) (U : Finset V) (L : V → Finset ℕ) (F : ℕ → Finset (Finset V)) (i : ℕ),
        i + 1 ≤ numSteps ε d → IsRestrictionFamily U L F → SatisfiesP k ε d i U L F →
        ∀ (T : TrialSpace U L) (Lt : V → Finset ℕ),
          IsTrimming (uTilde F T) (keptColours F T) Lt (qSeq k ε d (i + 1)) →
          -- (1)
          IsCompatible U L F (nibblePsi F T) ∧
          -- (2)
          (∀ ψt : V → Option ℕ, IsPartialAssignment (uTilde F T) ψt →
            IsCompatible (uTilde F T) Lt (fTilde k F T Lt) ψt →
            IsCompatible U L F (unionAssign (nibblePsi F T) ψt)) ∧
          -- (3)
          IsRank (unionHypergraph (uTilde F T) Lt (fTilde k F T Lt)) k ∧
          IsUncrowded (unionHypergraph (uTilde F T) Lt (fTilde k F T Lt)) ∧
          -- (4)
          ∀ c ∈ colours (uTilde F T) Lt, ∀ c' ∈ colours (uTilde F T) Lt, c ≠ c' →
            ∀ f ∈ fTilde k F T Lt c, ∀ f' ∈ fTilde k F T Lt c',
              (f = f' ∧ f.card = k) ∨ (f ∩ f').card ≤ 1 := by
  refine ⟨0, fun d _ V U L F i _ hfam hP T Lt htrim => ?_⟩
  obtain ⟨_, ⟨hrank, hunc, hQ1⟩, _, _⟩ := hP
  -- basic facts
  have hψ : ∀ v c, nibblePsi F T v = some c →
      v ∈ activeSet T.1.1 ∧ colourRead T.1.2 v = c ∧ c ∈ keptColours F T v := by
    intro v c h
    unfold nibblePsi at h
    split_ifs at h with h1
    · have : colourRead T.1.2 v = c := by simpa using h
      exact ⟨h1.1, this, this ▸ h1.2⟩
  have hkept : ∀ v c, c ∈ keptColours F T v →
      c ∈ L v ∧ ¬ IsDiscarded F (activeSet T.1.1) (colourRead T.1.2) v c := by
    intro v c h
    simp only [keptColours, Finset.mem_filter] at h
    exact ⟨h.1, h.2.1⟩
  have hUt : ∀ v, v ∈ uTilde F T ↔ v ∈ U ∧ nibblePsi F T v = none := by
    intro v; simp [uTilde]
  have hLt : ∀ v ∈ uTilde F T, ∀ c ∈ Lt v, c ∈ keptColours F T v := fun v hv c hc =>
    (htrim v hv).1 hc
  have hcolt : ∀ c ∈ colours (uTilde F T) Lt, c ∈ colours U L := by
    intro c hc
    simp only [colours, Finset.mem_biUnion] at hc ⊢
    obtain ⟨v, hv, hcv⟩ := hc
    exact ⟨v, ((hUt v).1 hv).1, (hkept v c (hLt v hv c hcv)).1⟩
  have hcard2 : ∀ c ∈ colours U L, ∀ e ∈ F c, 2 ≤ e.card ∧ e.card ≤ k := by
    intro c hc e he
    have := hrank (e : Set V) ⟨c, hc, e, he, rfl⟩
    rwa [Set.ncard_coe_finset] at this
  -- structure of F̃ edges
  have hpar : ∀ c, ∀ f ∈ fTilde k F T Lt c, (2 ≤ f.card ∧ f.card ≤ k) ∧ ∃ e ∈ F c, f ⊆ e ∧
      (∀ v ∈ f, nibblePsi F T v = none) ∧ (∀ v ∈ e, v ∉ f → nibblePsi F T v = some c) := by
    intro c f hf
    simp only [fTilde, fPrime, Finset.mem_filter, Finset.mem_powerset] at hf
    obtain ⟨⟨hfU, hc2, e, he, hfe, _, hrest⟩, _⟩ := hf
    refine ⟨hc2, e, he, hfe, fun v hv => ((hUt v).1 (hfU hv)).2, fun v hv hvf => ?_⟩
    exact hrest v (Finset.mem_sdiff.2 ⟨hv, hvf⟩)
  have hdet : ∀ (f e : Finset V), f ⊆ e → (∀ v ∈ f, nibblePsi F T v = none) →
      (∀ v ∈ e, v ∉ f → nibblePsi F T v ≠ none) → f = e.filter (fun v => nibblePsi F T v = none) := by
    intro f e hfe h1 h2
    ext v
    simp only [Finset.mem_filter]
    constructor
    · intro hv; exact ⟨hfe hv, h1 v hv⟩
    · rintro ⟨hv, hn⟩
      by_contra hvf
      exact h2 v hv hvf hn
  -- (1)
  have h1 : IsCompatible U L F (nibblePsi F T) := by
    refine ⟨fun v c h => (hkept v c (hψ v c h).2.2).1, fun c hc e he hall => ?_⟩
    have hpos : 0 < e.card := by have := (hcard2 c hc e he).1; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.1 hpos
    apply (hkept v c (hψ v c (hall v hv)).2.2).2
    refine ⟨e, he, hv, fun u hu => ?_⟩
    have := hψ u c (hall u (Finset.mem_of_mem_erase hu))
    exact ⟨this.1, this.2.1⟩
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · -- (2)
    intro ψt hpa hcomp
    have hun : ∀ v c, unionAssign (nibblePsi F T) ψt v = some c →
        nibblePsi F T v = some c ∨ (nibblePsi F T v = none ∧ ψt v = some c) := by
      intro v c h
      unfold unionAssign at h
      cases hh : nibblePsi F T v with
      | none => rw [hh] at h; right; exact ⟨rfl, by simpa using h⟩
      | some c' => rw [hh] at h; left; simpa using h
    have hψt : ∀ v c, ψt v = some c → v ∈ uTilde F T ∧ c ∈ Lt v := by
      intro v c h
      exact ⟨hpa v (by rw [h]; simp), hcomp.1 v c h⟩
    refine ⟨fun v c h => ?_, fun c hc e he hall => ?_⟩
    · rcases hun v c h with h | ⟨_, h⟩
      · exact h1.1 v c h
      · obtain ⟨hv, hc⟩ := hψt v c h
        exact (hkept v c (hLt v hv c hc)).1
    · set f := e.filter (fun v => nibblePsi F T v = none) with hf
      have hfmem : ∀ v, v ∈ f ↔ v ∈ e ∧ nibblePsi F T v = none := by
        intro v; simp [hf]
      have hfψt : ∀ v ∈ f, ψt v = some c := by
        intro v hv
        obtain ⟨hve, hn⟩ := (hfmem v).1 hv
        rcases hun v c (hall v hve) with h | ⟨_, h⟩
        · rw [hn] at h; exact absurd h (by simp)
        · exact h
      have hrest : ∀ v ∈ e, v ∉ f → nibblePsi F T v = some c := by
        intro v hve hvf
        rcases hun v c (hall v hve) with h | ⟨h, _⟩
        · exact h
        · exact absurd ((hfmem v).2 ⟨hve, h⟩) hvf
      have hfk : f.card ≤ k := (Finset.card_le_card (Finset.filter_subset _ _)).trans (hcard2 c hc e he).2
      rcases Nat.lt_or_ge f.card 2 with hlt | hge
      · rcases Nat.eq_zero_or_pos f.card with h0 | hpos
        · rw [Finset.card_eq_zero] at h0
          apply h1.2 c hc e he
          intro v hv
          exact hrest v hv (by rw [h0]; simp)
        · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (by omega : f.card = 1)
          have hvf : v ∈ f := by rw [hv]; simp
          obtain ⟨hvU, hcv⟩ := hψt v c (hfψt v hvf)
          apply (hkept v c (hLt v hvU c hcv)).2
          refine ⟨e, he, ((hfmem v).1 hvf).1, fun u hu => ?_⟩
          have hue := Finset.mem_of_mem_erase hu
          have hune : u ≠ v := Finset.ne_of_mem_erase hu
          have := hψ u c (hrest u hue (by rw [hv]; simpa using hune))
          exact ⟨this.1, this.2.1⟩
      · obtain ⟨v0, hv0⟩ := Finset.card_pos.1 (by omega : 0 < f.card)
        have hct : c ∈ colours (uTilde F T) Lt := by
          simp only [colours, Finset.mem_biUnion]
          exact ⟨v0, (hψt v0 c (hfψt v0 hv0)).1, (hψt v0 c (hfψt v0 hv0)).2⟩
        apply hcomp.2 c hct f ?_ hfψt
        simp only [fTilde, fPrime, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨⟨fun v hv => (hψt v c (hfψt v hv)).1, ⟨hge, hfk⟩, e, he, Finset.filter_subset _ _,
          fun v hv => ?_, fun v hv => ?_⟩, fun v hv => (hψt v c (hfψt v hv)).2⟩
        · obtain ⟨hvU, hcv⟩ := hψt v c (hfψt v hv)
          exact hLt v hvU c hcv
        · rw [Finset.mem_sdiff] at hv
          exact hrest v hv.1 hv.2
  · -- rank
    rintro e ⟨c, _, f, hf, rfl⟩
    rw [Set.ncard_coe_finset]
    exact (hpar c f hf).1
  · -- uncrowded
    intro r hr hr4 ⟨e, v, he, hv, hmem, hinc⟩
    have hch : ∀ j : ZMod r, ∃ g : Finset V, (∃ c ∈ colours U L, g ∈ F c) ∧
        e j = ((g.filter (fun v => nibblePsi F T v = none) : Finset V) : Set V) := by
      intro j
      obtain ⟨c, hc, f, hf, hef⟩ := hmem j
      obtain ⟨_, g, hg, hfg, hn, hs⟩ := hpar c f hf
      refine ⟨g, ⟨c, hcolt c hc, hg⟩, ?_⟩
      rw [hef, hdet f g hfg hn (fun v hv hvf => by rw [hs v hv hvf]; simp)]
    choose g hg hge using hch
    apply hunc r hr hr4
    refine ⟨fun j => (g j : Set V), v, ?_, hv, ?_, ?_⟩
    · intro a b hab
      apply he
      have : g a = g b := Finset.coe_injective hab
      rw [hge a, hge b, this]
    · intro j
      obtain ⟨c, hc, hgc⟩ := hg j
      exact ⟨c, hc, g j, hgc, rfl⟩
    · intro j
      have := hinc j
      rw [hge j, hge (j + 1)] at this
      simp only [Finset.coe_filter, Set.mem_inter_iff, Set.mem_ofPred_eq] at this
      exact ⟨by exact_mod_cast this.1.1, by exact_mod_cast this.2.1⟩
  · -- (4)
    intro c hc c' hc' hne f hf f' hf'
    obtain ⟨_, e, he, hfe, hn, hs⟩ := hpar c f hf
    obtain ⟨_, e', he', hfe', hn', hs'⟩ := hpar c' f' hf'
    rcases hQ1 c (hcolt c hc) c' (hcolt c' hc') hne e he e' he' with ⟨hee, hek⟩ | hle
    · left
      subst hee
      have hfe2 : f = e := by
        apply Finset.Subset.antisymm hfe
        intro v hv
        by_contra hvf
        have h1 := hs v hv hvf
        have hvf' : v ∉ f' := fun h => by rw [hn' v h] at h1; simp at h1
        have h2 := hs' v hv hvf'
        rw [h1] at h2
        exact hne (by simpa using h2)
      have hf'e : f' = e := by
        apply Finset.Subset.antisymm hfe'
        intro v hv
        by_contra hvf
        have h1 := hs' v hv hvf
        rw [hn v (hfe2 ▸ hv)] at h1
        simp at h1
      exact ⟨hfe2.trans hf'e.symm, hfe2 ▸ hek⟩
    · right
      exact (Finset.card_le_card (Finset.inter_subset_inter hfe hfe')).trans hle
