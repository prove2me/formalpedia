-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.dispatch_S4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:29:12.34726+00:00
-- url     : https://prove2.me/submissions/86e82299-b705-45f1-ba62-146e51e753fa

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction
import Theorems.hex_36.hex_98.Thm_MajorityDepthThree_Exact_Cover_case_S4_star
import Theorems.hex_60.hex_25.Thm_MajorityDepthThree_Exact_Cover_case_S4_triangle
import Theorems.hex_36.hex_bf.Thm_MajorityDepthThree_Exact_Cover_case_S4_path
import Theorems.hex_5c.hex_9a.Thm_MajorityDepthThree_Exact_Cover_case_S4_P3K2
import Theorems.hex_f4.hex_e8.Thm_MajorityDepthThree_Exact_Cover_case_S4_matching

set_option autoImplicit false

namespace MajorityDepthThree.Exact.DISP4Aux

def DEdge {α : Type} [DecidableEq α] (F : CNF α) (x y : α) : Prop :=
  (({x, y} : Finset α), (∅ : Finset α)) ∈ F

theorem d4_mono_eq {α : Type} [DecidableEq α] {F : CNF α} (hm : Monotone F)
    {c : Clause α} (hc : c ∈ F) : c = (c.1, (∅ : Finset α)) := by
  rcases c with ⟨c1, c2⟩
  have := hm _ hc
  simp only at this
  simp [this]

theorem d4_twoClause_eq {α : Type} [DecidableEq α] {F : CNF α} (hm : Monotone F) :
    twoClauseCount F = (F.filter (fun c => c.1.card = 2)).card := by
  classical
  unfold twoClauseCount
  congr 1
  ext c
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := hm _ h1
    simpa [Clause.width, this] using h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := hm _ h1
    simpa [Clause.width, this] using h2

theorem d4_symm {α : Type} [DecidableEq α] {F : CNF α} {x y : α} (h : DEdge F x y) :
    DEdge F y x := by
  unfold DEdge at *; rw [Finset.pair_comm]; exact h

theorem d4_ne {α : Type} [DecidableEq α] {F : CNF α} (hred : Reduced F) {x y : α}
    (h : DEdge F x y) : x ≠ y := by
  intro hxy; subst hxy
  have := hred.1 _ h
  simp at this

theorem d4_of_mem {α : Type} [DecidableEq α] {F : CNF α} (hm : Monotone F) {e : Clause α}
    (he : e ∈ F) (hc : e.1.card = 2) {x : α} (hx : x ∈ e.1) :
    ∃ y, x ≠ y ∧ e = (({x, y} : Finset α), (∅ : Finset α)) ∧ DEdge F x y := by
  obtain ⟨u, v, huv, he1⟩ := Finset.card_eq_two.mp hc
  rw [he1, Finset.mem_insert, Finset.mem_singleton] at hx
  have hee : e = (({u, v} : Finset α), (∅ : Finset α)) := by rw [d4_mono_eq hm he, he1]
  rcases hx with rfl | rfl
  · exact ⟨v, huv, hee, by unfold DEdge; rw [← hee]; exact he⟩
  · refine ⟨u, Ne.symm huv, ?_, ?_⟩
    · rw [hee, Finset.pair_comm]
    · unfold DEdge; rw [Finset.pair_comm, ← hee]; exact he

end MajorityDepthThree.Exact.DISP4Aux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.DISP4Aux

theorem solution {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (hred : Reduced F) (h2 : 3 ≤ twoClauseCount F) :
    coverValue (transversals V F) r q ≤ c₃ * p ^ V.card := by
  classical
  by_cases hstar : ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      DEdge F a b ∧ DEdge F a c ∧ DEdge F a d
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2', h3⟩ := hstar
    exact Cover.case_S4_star V F hv hm hw hIH a b c d hab hac had hbc hbd hcd h1 h2' h3
  have nostar : ∀ a b c y : α, a ≠ b → a ≠ c → a ≠ y → b ≠ c → DEdge F a b → DEdge F a c →
      DEdge F a y → y = b ∨ y = c := by
    intro a b c y hab hac hay hbc h1 h2' h3
    by_contra hy
    push Not at hy
    exact hstar ⟨a, b, c, y, hab, hac, hay, hbc, Ne.symm hy.1, Ne.symm hy.2, h1, h2', h3⟩
  -- three distinct 2-clauses
  have h3c : 2 < (F.filter (fun c => c.1.card = 2)).card := by
    rw [← d4_twoClause_eq hm]; omega
  obtain ⟨e1, he1, e2, he2, e3, he3, h12, h13, h23⟩ := Finset.two_lt_card.mp h3c
  rw [Finset.mem_filter] at he1 he2 he3
  by_cases hadj : ∃ a b c : α, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ DEdge F a b ∧ DEdge F b c
  · obtain ⟨a, b, c, hab, hbc, hac, h1, h2'⟩ := hadj
    by_cases htri : DEdge F a c
    · apply Cover.case_S4_triangle V F hv hm hw hIH hred a b c hab hac hbc h1 h2' htri
      intro e he hc hx
      rcases hx with hx | hx | hx
      · obtain ⟨y, hy, rfl, hey⟩ := d4_of_mem hm he hc hx
        rcases nostar a b c y hab hac hy hbc h1 htri hey with rfl | rfl <;>
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
      · obtain ⟨y, hy, rfl, hey⟩ := d4_of_mem hm he hc hx
        rcases nostar b a c y (Ne.symm hab) hbc hy hac (d4_symm h1) h2' hey with rfl | rfl <;>
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
      · obtain ⟨y, hy, rfl, hey⟩ := d4_of_mem hm he hc hx
        rcases nostar c a b y (Ne.symm hac) (Ne.symm hbc) hy hab (d4_symm htri) (d4_symm h2')
            hey with rfl | rfl <;>
          · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    by_cases hd : ∃ d, d ≠ b ∧ DEdge F c d
    · obtain ⟨d, hdb, hcd'⟩ := hd
      have hcd : c ≠ d := d4_ne hred hcd'
      have had : a ≠ d := by
        intro h; subst h; exact htri (d4_symm hcd')
      apply Cover.case_S4_path V F hv hm hw hIH hred a b c d hab hac had hbc (Ne.symm hdb) hcd
        h1 h2' hcd'
      intro e he hc hx
      rcases hx with hx | hx
      · obtain ⟨y, hy, rfl, hey⟩ := d4_of_mem hm he hc hx
        rcases nostar b a c y (Ne.symm hab) hbc hy hac (d4_symm h1) h2' hey with rfl | rfl
        · left; exact Finset.pair_comm _ _
        · right; left; rfl
      · obtain ⟨y, hy, rfl, hey⟩ := d4_of_mem hm he hc hx
        rcases nostar c b d y (Ne.symm hbc) hcd hy (Ne.symm hdb) (d4_symm h2') hcd' hey
          with rfl | rfl
        · right; left; exact Finset.pair_comm _ _
        · right; right; rfl
    push Not at hd
    by_cases hd' : ∃ d, d ≠ b ∧ DEdge F a d
    · obtain ⟨d, hdb, had'⟩ := hd'
      have hda : d ≠ a := Ne.symm (d4_ne hred had')
      have hdc : d ≠ c := by
        intro h; subst h; exact htri had'
      apply Cover.case_S4_path V F hv hm hw hIH hred d a b c hda hdb hdc hab hac hbc
        (d4_symm had') h1 h2'
      intro e he hc hx
      rcases hx with hx | hx
      · obtain ⟨y, hy, rfl, hey⟩ := d4_of_mem hm he hc hx
        rcases nostar a d b y (Ne.symm hda) hab hy hdb had' h1 hey with rfl | rfl
        · left; exact Finset.pair_comm _ _
        · right; left; rfl
      · obtain ⟨y, hy, rfl, hey⟩ := d4_of_mem hm he hc hx
        rcases nostar b a c y (Ne.symm hab) hbc hy hac (d4_symm h1) h2' hey with rfl | rfl
        · right; left; exact Finset.pair_comm _ _
        · right; right; rfl
    push Not at hd'
    -- a third 2-clause disjoint from {a,b,c}
    have hthird : ∃ e ∈ F, e.1.card = 2 ∧ e ≠ (({a, b} : Finset α), (∅ : Finset α)) ∧
        e ≠ (({b, c} : Finset α), (∅ : Finset α)) := by
      by_cases k1 : e1 ≠ (({a, b} : Finset α), (∅ : Finset α)) ∧
          e1 ≠ (({b, c} : Finset α), (∅ : Finset α))
      · exact ⟨e1, he1.1, he1.2, k1⟩
      by_cases k2 : e2 ≠ (({a, b} : Finset α), (∅ : Finset α)) ∧
          e2 ≠ (({b, c} : Finset α), (∅ : Finset α))
      · exact ⟨e2, he2.1, he2.2, k2⟩
      refine ⟨e3, he3.1, he3.2, ?_⟩
      push Not at k1 k2
      constructor <;> intro h <;> subst h
      · by_cases k : e1 = (({a, b} : Finset α), (∅ : Finset α))
        · exact h13 k
        · have := k1 k
          by_cases k' : e2 = (({a, b} : Finset α), (∅ : Finset α))
          · exact h23 k'
          · exact h12 (this.trans (k2 k').symm)
      · by_cases k : e1 = (({b, c} : Finset α), (∅ : Finset α))
        · exact h13 k
        · by_cases k' : e2 = (({b, c} : Finset α), (∅ : Finset α))
          · exact h23 k'
          · push Not at k k'
            have ha1 : e1 = (({a, b} : Finset α), (∅ : Finset α)) := by
              by_contra hh; exact k (k1 hh)
            have ha2 : e2 = (({a, b} : Finset α), (∅ : Finset α)) := by
              by_contra hh; exact k' (k2 hh)
            exact h12 (ha1.trans ha2.symm)
    obtain ⟨e, he, hec, hne1, hne2⟩ := hthird
    obtain ⟨x, y, hxy, hexy⟩ := Finset.card_eq_two.mp hec
    have heq : e = (({x, y} : Finset α), (∅ : Finset α)) := by rw [d4_mono_eq hm he, hexy]
    have hnot : ∀ z ∈ e.1, z ≠ a ∧ z ≠ b ∧ z ≠ c := by
      intro z hz
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        obtain ⟨w, hw', rfl, hew⟩ := d4_of_mem hm he hec hz
        by_cases hwb : w = b
        · subst hwb; exact hne1 rfl
        · exact hd' w hwb hew
      · rintro rfl
        obtain ⟨w, hw', rfl, hew⟩ := d4_of_mem hm he hec hz
        rcases nostar z a c w (Ne.symm hab) hbc hw' hac (d4_symm h1) h2' hew with rfl | rfl
        · exact hne1 (by rw [Finset.pair_comm])
        · exact hne2 rfl
      · rintro rfl
        obtain ⟨w, hw', rfl, hew⟩ := d4_of_mem hm he hec hz
        by_cases hwb : w = b
        · subst hwb; exact hne2 (by rw [Finset.pair_comm])
        · exact hd w hwb hew
    have hx := hnot x (by rw [hexy]; simp)
    have hy := hnot y (by rw [hexy]; simp)
    exact Cover.case_S4_P3K2 V F hv hm hw hIH a b c x y hab hac (Ne.symm hx.1) (Ne.symm hy.1)
      hbc (Ne.symm hx.2.1) (Ne.symm hy.2.1) (Ne.symm hx.2.2) (Ne.symm hy.2.2) hxy h1 h2'
      (heq ▸ he)
  · -- matching
    have hdisj : ∀ e ∈ F, ∀ e' ∈ F, e.1.card = 2 → e'.1.card = 2 → e ≠ e' →
        Disjoint e.1 e'.1 := by
      intro e he e' he' hc hc' hne
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, hxy, rfl, hey⟩ := d4_of_mem hm he hc hx
      obtain ⟨z, hxz, rfl, hez⟩ := d4_of_mem hm he' hc' hx'
      have hyz : y ≠ z := by rintro rfl; exact hne rfl
      exact hadj ⟨y, x, z, Ne.symm hxy, hxz, hyz, d4_symm hey, hez⟩
    obtain ⟨a, b, hab, hab'⟩ := Finset.card_eq_two.mp he1.2
    obtain ⟨c, d, hcd, hcd'⟩ := Finset.card_eq_two.mp he2.2
    obtain ⟨e, f, hef, hef'⟩ := Finset.card_eq_two.mp he3.2
    have d12 := hdisj e1 he1.1 e2 he2.1 he1.2 he2.2 h12
    have d13 := hdisj e1 he1.1 e3 he3.1 he1.2 he3.2 h13
    have d23 := hdisj e2 he2.1 e3 he3.1 he2.2 he3.2 h23
    rw [hab', hcd'] at d12
    rw [hab', hef'] at d13
    rw [hcd', hef'] at d23
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton] at d12 d13 d23
    have hE1 : e1 = (({a, b} : Finset α), (∅ : Finset α)) := by rw [d4_mono_eq hm he1.1, hab']
    have hE2 : e2 = (({c, d} : Finset α), (∅ : Finset α)) := by rw [d4_mono_eq hm he2.1, hcd']
    have hE3 : e3 = (({e, f} : Finset α), (∅ : Finset α)) := by rw [d4_mono_eq hm he3.1, hef']
    apply Cover.case_S4_matching V F hv hm hw hIH hred a b c d e f
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
        not_or]
      repeat' constructor
      all_goals tauto
    · exact hE1 ▸ he1.1
    · exact hE2 ▸ he2.1
    · exact hE3 ▸ he3.1
    · intro g hg hgc hgab
      by_contra hne
      have := hdisj g hg e1 he1.1 hgc he1.2 (by rw [hE1]; exact hne)
      rw [hab'] at this
      rcases hgab with h | h
      · exact Finset.disjoint_left.mp this h (by simp)
      · exact Finset.disjoint_left.mp this h (by simp)
