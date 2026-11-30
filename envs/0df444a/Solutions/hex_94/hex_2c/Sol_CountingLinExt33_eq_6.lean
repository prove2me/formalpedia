-- Prove2me | solution 1 for CountingLinExt33.eq_6
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T09:29:19.643138+00:00
-- url     : https://prove2.me/submissions/757c98ba-8bad-467f-a2e0-5b699a290950

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem eq6_of_state_invariants (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    (hinv : ∀ st ∈ dpStates P B g hg,
      IdealOn (patternOrder P B g hg) (core B) st.1 ∧
      (∀ c : Option (Fin n), (st.2 c).val ≤ patternMult B g c) ∧
      (∀ u ∈ upperCore P B, u ∈ st.1 → (st.2 (some u)).val = 0) ∧
      (∀ x : Fin n, x ∉ upperCore P B → (st.2 (some x)).val = 0)) :
    (dpStates P B g hg).card ≤
      2 ^ ((core B).card - (upperCore P B).card) * (patternMult B g none + 1) *
        ∏ u ∈ upperCore P B, (patternMult B g (some u) + 2) := by
  classical
  let states := dpStates P B g hg
  let Y := upperCore P B
  have hY : Y ⊆ core B := by
    intro u hu
    change u ∈ (B.biUnion (successors P B)) at hu
    obtain ⟨v, _, huv⟩ := Finset.mem_biUnion.mp hu
    exact (Finset.mem_filter.mp huv).1
  let Slot (u : Y) := Option (Fin (patternMult B g (some u.1) + 1))
  let Code := ↥((core B \ Y).powerset) × Fin (patternMult B g none + 1) ×
    ((u : Y) → Slot u)
  let slot (st : states) (u : Y) : Slot u :=
    if u.1 ∈ st.1.1 then none
    else some ⟨(st.1.2 (some u.1)).val, Nat.lt_succ_of_le ((hinv st.1 st.2).2.1 _)⟩
  let code (st : states) : Code :=
    (⟨st.1.1 \ Y, Finset.mem_powerset.mpr (by
      intro u hu
      obtain ⟨hI, hnotY⟩ := Finset.mem_sdiff.mp hu
      exact Finset.mem_sdiff.mpr ⟨(hinv st.1 st.2).1.1 hI, hnotY⟩)⟩,
      ⟨(st.1.2 none).val, Nat.lt_succ_of_le ((hinv st.1 st.2).2.1 none)⟩, slot st)
  have slot_placed (st : states) (u : Y) : slot st u = none ↔ u.1 ∈ st.1.1 := by
    by_cases h : u.1 ∈ st.1.1 <;> simp [slot, h]
  have slot_value (st : states) (u : Y) :
      ((slot st u).map Fin.val).getD 0 = (st.1.2 (some u.1)).val := by
    by_cases h : u.1 ∈ st.1.1
    · have hzero := (hinv st.1 st.2).2.2.1 u.1 u.2 h
      simp [slot, h, hzero]
    · simp [slot, h]
  have hinjective : Function.Injective code := by
    intro s t heq
    have hout : s.1.1 \ Y = t.1.1 \ Y :=
      congrArg (fun z : Code => z.1.1) heq
    have hinfty : (s.1.2 none).val = (t.1.2 none).val :=
      congrArg (fun z : Code => z.2.1.val) heq
    have hslot (u : Y) : slot s u = slot t u :=
      congrArg (fun z : Code => z.2.2 u) heq
    apply Subtype.ext
    apply Prod.ext
    · ext x
      by_cases hx : x ∈ Y
      · let u : Y := ⟨x, hx⟩
        change u.1 ∈ s.1.1 ↔ u.1 ∈ t.1.1
        rw [← slot_placed s u, ← slot_placed t u, hslot u]
      · simpa [Finset.mem_sdiff, hx] using Finset.ext_iff.mp hout x
    · funext c
      apply Fin.ext
      cases c with
      | none => exact hinfty
      | some x =>
        by_cases hx : x ∈ Y
        · let u : Y := ⟨x, hx⟩
          have h := congrArg (fun a : Slot u => (a.map Fin.val).getD 0) (hslot u)
          simpa only [slot_value] using h
        · rw [(hinv s.1 s.2).2.2.2 x hx, (hinv t.1 t.2).2.2.2 x hx]
  have hcount := Fintype.card_le_of_injective code hinjective
  simp only [Code, Slot, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
    Fintype.card_option, Finset.card_powerset, Finset.card_sdiff_of_subset hY] at hcount
  have hprod := Finset.prod_coe_sort Y (fun u => patternMult B g (some u) + 1 + 1)
  rw [hprod, ← mul_assoc] at hcount
  exact hcount

end CountingLinExt33

namespace Eq6StateProof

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

end Eq6StateProof

open CountingLinExt33

theorem solution (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : IsMaximumAntichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g) :
    (dpStates P B g hg).card ≤
      2 ^ ((core B).card - (upperCore P B).card) * (patternMult B g none + 1) *
        ∏ u ∈ upperCore P B, (patternMult B g (some u) + 2) :=
  eq6_of_state_invariants n P B g hg (Eq6StateProof.solution n P B hB.1 g hg).2

#print axioms solution
