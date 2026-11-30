-- Prove2me | solution 1 for CountingLinExt33.state_invariants
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T09:27:14.2706+00:00
-- url     : https://prove2.me/submissions/baf27b27-d4dc-4a4a-b8b2-86ad5e06bf92

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33 CountingLinExt33.Main

set_option maxHeartbeats 800000 in
theorem solution (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g) :
    (CountingLinExt33.patternMult B g none +
        ∑ u ∈ upperCore P B, CountingLinExt33.patternMult B g (some u) = B.card) ∧
    ∀ st ∈ CountingLinExt33.dpStates P B g hg,
      IdealOn (patternOrder P B g hg) (core B) st.1 ∧
      (∀ c : Option (Fin n), (st.2 c).val ≤ CountingLinExt33.patternMult B g c) ∧
      (∀ u ∈ upperCore P B, u ∈ st.1 → (st.2 (some u)).val = 0) ∧
      (∀ x : Fin n, x ∉ upperCore P B → (st.2 (some x)).val = 0) := by
  classical
  have hsucc (v : Fin n) (hv : v ∈ B) (u : Fin n) (hvu : g v = some u) :
      u ∈ successors P B v := by
    by_cases hs : (successors P B v).Nonempty
    · obtain ⟨w, hw, hvw⟩ := (hg.1 v).1 ⟨hv, hs⟩
      have hwu : w = u := Option.some.inj (hvw.symm.trans hvu)
      exact hwu ▸ hw
    · have hnone := (hg.1 v).2 (Or.inr hs)
      rw [hvu] at hnone
      cases hnone
  have hzero (u : Fin n) (hu : u ∉ upperCore P B) : patternMult B g (some u) = 0 := by
    unfold patternMult
    have hf : B.filter (fun v => g v = some u) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro v hv hvu
      apply hu
      unfold upperCore
      exact Finset.mem_biUnion.mpr ⟨v, hv, hsucc v hv u hvu⟩
    rw [hf, Finset.card_empty]
  have hrelease_le (I : Finset (Fin n)) (c : Option (Fin n)) :
      released P B g I c ≤ patternMult B g c := by
    unfold released patternMult
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hvB, hvc, _⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hvB, hvc⟩
  have hrelease_eq (I : Finset (Fin n)) (c : Option (Fin n))
      (hpre : ∀ v ∈ B, g v = c → predecessors P B v ⊆ I) :
      released P B g I c = patternMult B g c := by
    apply le_antisymm (hrelease_le I c)
    unfold released patternMult
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hvB, hvc⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hvB, hvc, hpre v hvB hvc⟩
  have hextend (x y : Fin n) (hxy : P.lt x y) : (patternOrder P B g hg).lt x y := by
    have hreach : Relation.TransGen (augmented P B g) x y :=
      Relation.TransGen.single (Or.inl hxy)
    change (x = y ∨ Relation.TransGen (augmented P B g) x y) ∧
      ¬ (y = x ∨ Relation.TransGen (augmented P B g) y x)
    refine ⟨Or.inr hreach, ?_⟩
    rintro (rfl | hyx)
    · exact hg.2 _ hreach
    · exact hg.2 x (hreach.trans hyx)
  have hreachable (l : ℕ) (t : DPState n) (ht : 0 < dpPaths P B g hg l t) :
      IdealOn (patternOrder P B g hg) (core B) t.1 ∧
      (∀ c, (t.2 c).val ≤ released P B g t.1 c) ∧
      (∀ u ∈ upperCore P B, u ∈ t.1 → (t.2 (some u)).val = 0) := by
    induction l generalizing t with
    | zero =>
      have htInit : t = dpInitial P B g := by
        by_contra hne
        simp [dpPaths, hne] at ht
      subst t
      refine ⟨⟨Finset.empty_subset _, ?_⟩, ?_, ?_⟩
      · simp [dpInitial]
      · intro c
        exact le_rfl
      · simp [dpInitial]
    | succ l ih =>
      rw [dpPaths] at ht
      obtain ⟨s, _, hs⟩ := Finset.sum_pos_iff.mp ht
      have hsPath := Nat.pos_of_mul_pos_right hs
      have hsEdge := Nat.pos_of_mul_pos_left hs
      obtain ⟨hsIdeal, hsBound, hsZero⟩ := ih s hsPath
      by_cases hAnti : ∃ d, AntichainStep d s t
      · obtain ⟨d, _, hI, hdrop, hkeep⟩ := hAnti
        refine ⟨hI.symm ▸ hsIdeal, ?_, ?_⟩
        · intro c
          rw [hI]
          by_cases hcd : c = d
          · subst c
            have hb := hsBound d
            omega
          · rw [hkeep c hcd]
            exact hsBound c
        · intro u hu huT
          rw [hI] at huT
          have hz := hsZero u hu huT
          by_cases hud : some u = d
          · rw [← hud] at hdrop
            omega
          · rw [hkeep (some u) hud, hz]
      · have hAntiSum : (∑ c : Option (Fin n), if AntichainStep c s t then (s.2 c).val else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro c _
          exact if_neg (fun hc => hAnti ⟨c, hc⟩)
        unfold dpEdge at hsEdge
        rw [hAntiSum, zero_add] at hsEdge
        obtain ⟨x, _, hxPos⟩ := Finset.sum_pos_iff.mp hsEdge
        have hxStep : CoreStep P B g hg x s t := by
          by_contra hne
          simp [hne] at hxPos
        obtain ⟨_, _, hI, htIdeal, henter, hupdate⟩ := hxStep
        refine ⟨htIdeal, ?_, ?_⟩
        · intro c
          have hsle := hsBound c
          obtain ⟨hmon, hcount⟩ := hupdate c
          omega
        · intro u hu huT
          have huCases : u = x ∨ u ∈ s.1 :=
            Finset.mem_insert.mp (hI ▸ huT)
          have hsZ : (s.2 (some u)).val = 0 := by
            rcases huCases with rfl | huS
            · exact henter hu
            · exact hsZero u hu huS
          have hpre : ∀ v ∈ B, g v = some u → predecessors P B v ⊆ s.1 := by
            intro v hv hvu y hy
            have hy' : y ∈ core B ∧ P.lt y v := Finset.mem_filter.mp hy
            have hu' : u ∈ core B ∧ P.lt v u := Finset.mem_filter.mp (hsucc v hv u hvu)
            have hyu : P.lt y u := @lt_trans _ P.toPreorder _ _ _ hy'.2 hu'.2
            have hyug := hextend y u hyu
            rcases huCases with rfl | huS
            · have hyT := htIdeal.2 u huT y hy'.1 hyug
              rw [hI] at hyT
              apply (Finset.mem_insert.mp hyT).resolve_left
              rintro rfl
              exact @lt_irrefl _ P.toPreorder _ hyu
            · exact hsIdeal.2 u huS y hy'.1 hyug
          have hrel := hrelease_eq s.1 (some u) hpre
          have hlim := hrelease_le t.1 (some u)
          obtain ⟨hmon, hcount⟩ := hupdate (some u)
          omega
  constructor
  · have hcard : B.card = ∑ c : Option (Fin n), patternMult B g c := by
      unfold patternMult
      exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [Fintype.sum_option] at hcard
    have hsum : (∑ u ∈ upperCore P B, patternMult B g (some u)) =
        ∑ u : Fin n, patternMult B g (some u) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro u _ hu
      exact hzero u hu
    rw [hsum]
    exact hcard.symm
  · intro t ht
    obtain ⟨l, hl⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨htIdeal, htBound, htZero⟩ := hreachable l t hl
    refine ⟨htIdeal, fun c => (htBound c).trans (hrelease_le t.1 c), htZero, ?_⟩
    intro u hu
    have hle := (htBound (some u)).trans (hrelease_le t.1 (some u))
    rw [hzero u hu] at hle
    exact Nat.eq_zero_of_le_zero hle
