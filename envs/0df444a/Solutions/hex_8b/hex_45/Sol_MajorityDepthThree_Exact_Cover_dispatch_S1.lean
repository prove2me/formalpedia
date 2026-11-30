-- Prove2me | solution 1 for MajorityDepthThree.Exact.Cover.dispatch_S1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:19:27.272287+00:00
-- url     : https://prove2.me/submissions/3cd5c6d8-af9f-4d97-818e-fede3af203fa

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction
import Theorems.hex_42.hex_0f.Thm_MajorityDepthThree_Exact_Cover_coverValue_basic
import Theorems.hex_7f.hex_0f.Thm_MajorityDepthThree_Exact_Cover_case_isolated
import Theorems.hex_1e.hex_67.Thm_MajorityDepthThree_Exact_Cover_case_S1_repeated
import Theorems.hex_1f.hex_4e.Thm_MajorityDepthThree_Exact_Cover_case_S1_degree3
import Theorems.hex_0e.hex_3a.Thm_MajorityDepthThree_Exact_Cover_case_S1_triangle
import Theorems.hex_a0.hex_8a.Thm_MajorityDepthThree_Exact_Cover_case_S1_exists
import Theorems.hex_6e.hex_ad.Thm_MajorityDepthThree_Exact_Cover_case_S1_degree_one
import Theorems.hex_b9.hex_73.Thm_MajorityDepthThree_Exact_Cover_case_S1_degree_one_both

set_option autoImplicit false

namespace MajorityDepthThree.Exact.DS1Aux

variable {α : Type} [DecidableEq α]

theorem ds1_three_of_one (s : Finset α) (hs : s.card = 3) (a : α) (ha : a ∈ s) :
    ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} := by
  have h2 : (s.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hs]
  obtain ⟨b, c, hbc, hE⟩ := Finset.card_eq_two.mp h2
  have hb : b ∈ s.erase a := by rw [hE]; simp
  have hc : c ∈ s.erase a := by rw [hE]; simp
  refine ⟨b, c, (Finset.ne_of_mem_erase hb).symm, (Finset.ne_of_mem_erase hc).symm, hbc, ?_⟩
  rw [← Finset.insert_erase ha, hE]

theorem ds1_three_of_two (s : Finset α) (hs : s.card = 3) (a b : α) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : ∃ c, a ≠ c ∧ b ≠ c ∧ s = {a, b, c} := by
  obtain ⟨b', c', h1, h2, h3, rfl⟩ := ds1_three_of_one s hs a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact ⟨c', h2, h3, rfl⟩
  · refine ⟨b', h1, h3.symm, ?_⟩
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem ds1_mem (F : CNF α) (hm : Monotone F) (e : Clause α) (he : e ∈ F) (s : Finset α)
    (hs : e.1 = s) : ((s, ∅) : Clause α) ∈ F := by
  have : e = (s, ∅) := Prod.ext hs (hm e he)
  rw [← this]; exact he

theorem ds1_eq (F : CNF α) (hm : Monotone F) (e : Clause α) (he : e ∈ F) (s : Finset α)
    (hs : e.1 = s) : e = ((s, ∅) : Clause α) := Prod.ext hs (hm e he)

theorem ds1_tri (V : Finset α) (F : CNF α) (hv : ValidCNF V F) (hm : Monotone F)
    (hw : Width 3 F) (hIH : CoverIH α V.card) (h3 : ∀ e ∈ F, e.1.card = 3)
    (hpair : ∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → (e.1 ∩ e'.1).card ≤ 1)
    (hdeg : ∀ x : α, (F.filter (fun e => x ∈ e.1)).card ≤ 2)
    (noRep : ∀ e ∈ F, ∀ e' ∈ F, ∀ x y : α, x ≠ y → x ∈ e.1 → y ∈ e.1 → x ∈ e'.1 →
      y ∈ e'.1 → e = e')
    (e0 Xu Xv : Clause α) (he0 : e0 ∈ F) (hXu : Xu ∈ F) (hXv : Xv ∈ F)
    (u v t : α) (huv : u ≠ v) (hut : u ≠ t) (hvt : v ≠ t) (he0s : e0.1 = {u, v, t})
    (hu : u ∈ Xu.1) (hv' : v ∈ Xv.1) (hXu0 : Xu ≠ e0) (hXv0 : Xv ≠ e0)
    (z : α) (hzu : z ∈ Xu.1) (hzv : z ∈ Xv.1) :
    coverValue (transversals V F) r q ≤ p ^ V.card := by
  have ue0 : u ∈ e0.1 := by rw [he0s]; simp
  have ve0 : v ∈ e0.1 := by rw [he0s]; simp
  have te0 : t ∈ e0.1 := by rw [he0s]; simp
  have hzu' : z ≠ u := by
    intro h; subst h; exact hXv0 (noRep Xv hXv e0 he0 z v huv hzv hv' ue0 ve0)
  have hzv' : z ≠ v := by
    intro h; subst h; exact hXu0 (noRep Xu hXu e0 he0 u z huv hu hzu ue0 ve0)
  have hzt : z ≠ t := by
    intro h; subst h; exact hXu0 (noRep Xu hXu e0 he0 u z hut hu hzu ue0 te0)
  have hXuv : Xu ≠ Xv := by
    intro h; apply hXu0; rw [← h] at hv'
    exact noRep Xu hXu e0 he0 u v huv hu hv' ue0 ve0
  obtain ⟨w, huw, hzw, hXus⟩ := ds1_three_of_two Xu.1 (h3 Xu hXu) u z hu hzu (Ne.symm hzu')
  obtain ⟨y, hzy, hvy, hXvs⟩ := ds1_three_of_two Xv.1 (h3 Xv hXv) z v hzv hv' hzv'
  have wXu : w ∈ Xu.1 := by rw [hXus]; simp
  have yXv : y ∈ Xv.1 := by rw [hXvs]; simp
  have huy : u ≠ y := by
    intro h; subst h; exact hXv0 (noRep Xv hXv e0 he0 u v huv yXv hv' ue0 ve0)
  have hvw : v ≠ w := by
    intro h; subst h; exact hXu0 (noRep Xu hXu e0 he0 u v huv hu wXu ue0 ve0)
  have hwy : w ≠ y := by
    intro h; subst h; exact hXuv (noRep Xu hXu Xv hXv z w hzw hzu wXu hzv yXv)
  have hwt : w ≠ t := by
    intro h; subst h; exact hXu0 (noRep Xu hXu e0 he0 u w hut hu wXu ue0 te0)
  have hyt : y ≠ t := by
    intro h; subst h; exact hXv0 (noRep Xv hXv e0 he0 v y hvt hv' yXv ve0 te0)
  refine Cover.case_S1_triangle V F hv hm hw hIH h3 hpair hdeg u z v w y t ?_
    (ds1_mem F hm Xu hXu _ hXus) (ds1_mem F hm Xv hXv _ hXvs) (ds1_mem F hm e0 he0 _ he0s)
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    List.nodup_nil, and_true]
  repeat' constructor
  all_goals first | exact not_false | assumption | exact Ne.symm (by assumption)

end MajorityDepthThree.Exact.DS1Aux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.DS1Aux

theorem solution {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) (hm : Monotone F) (hw : Width 3 F) (hIH : CoverIH α V.card)
    (h3 : ∀ e ∈ F, e.1.card = 3) :
    coverValue (transversals V F) r q ≤ p ^ V.card := by
  -- an isolated variable
  by_cases hiso : ∃ x ∈ V, ∀ c ∈ F, x ∉ c.1
  · obtain ⟨x, hx, hxi⟩ := hiso
    have h := Cover.case_isolated V F hv hm hw hIH x hx hxi
    have h0 : twoClauseCount F = 0 := by
      unfold twoClauseCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hc
      simp [Clause.width, h3 c hc, hm c hc]
    rw [h0] at h
    simpa [coverBudget, c₀] using h
  push Not at hiso
  -- no clauses: then V is empty
  by_cases hF : F = ∅
  · have hV : V = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by
      obtain ⟨c, hc, _⟩ := hiso x hx
      simp [hF] at hc)
    subst hV
    have hb := (Cover.coverValue_basic (transversals (∅ : Finset α) F)).2.2
    refine hb.trans ?_
    have hsub : transversals (∅ : Finset α) F ⊆ {∅} := by
      intro U hU
      unfold transversals at hU
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty] at hU
      simp [hU.1]
    have hr : (0 : ℝ) ≤ r := by unfold r p; positivity
    calc (∑ U ∈ transversals (∅ : Finset α) F, r ^ U.card)
        ≤ ∑ U ∈ ({∅} : Finset (Finset α)), r ^ U.card :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hr _)
      _ = p ^ (∅ : Finset α).card := by simp
  have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
  -- a repeated pair
  by_cases hrep : ∃ e ∈ F, ∃ e' ∈ F, e ≠ e' ∧ ∃ x y : α, x ≠ y ∧ x ∈ e.1 ∧ y ∈ e.1 ∧
      x ∈ e'.1 ∧ y ∈ e'.1
  · obtain ⟨e, he, e', he', hne, x, y, hxy, hxe, hye, hxe', hye'⟩ := hrep
    obtain ⟨c, hxc, hyc, hes⟩ := ds1_three_of_two e.1 (h3 e he) x y hxe hye hxy
    obtain ⟨d, hxd, hyd, hes'⟩ := ds1_three_of_two e'.1 (h3 e' he') x y hxe' hye' hxy
    have hcd : c ≠ d := by
      intro hcd; apply hne
      rw [ds1_eq F hm e he _ hes, ds1_eq F hm e' he' _ hes', hcd]
    refine Cover.case_S1_repeated V F hv hm hw hIH h3 x y c d ?_
      (ds1_mem F hm e he _ hes) (ds1_mem F hm e' he' _ hes')
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      List.nodup_nil, and_true]
    repeat' constructor
    all_goals first | exact not_false | assumption | exact Ne.symm (by assumption)
  have noRep : ∀ e ∈ F, ∀ e' ∈ F, ∀ x y : α, x ≠ y → x ∈ e.1 → y ∈ e.1 → x ∈ e'.1 →
      y ∈ e'.1 → e = e' := by
    intro e he e' he' x y hxy m1 m2 m3 m4
    by_contra hne
    exact hrep ⟨e, he, e', he', hne, x, y, hxy, m1, m2, m3, m4⟩
  have hpair : ∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → (e.1 ∩ e'.1).card ≤ 1 := by
    intro e he e' he' hne
    by_contra hlt
    push Not at hlt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlt
    rw [Finset.mem_inter] at hx hy
    exact hne (noRep e he e' he' x y hxy hx.1 hy.1 hx.2 hy.2)
  -- a variable of degree three
  by_cases hd3 : ∃ x : α, 2 < (F.filter (fun e => x ∈ e.1)).card
  · obtain ⟨x, hx⟩ := hd3
    obtain ⟨e1, he1, e2, he2, e3, he3, h12, h13, h23⟩ := Finset.two_lt_card.mp hx
    rw [Finset.mem_filter] at he1 he2 he3
    obtain ⟨b, c, hxb, hxc, hbc, hs1⟩ := ds1_three_of_one e1.1 (h3 e1 he1.1) x he1.2
    obtain ⟨d, e, hxd, hxe, hde, hs2⟩ := ds1_three_of_one e2.1 (h3 e2 he2.1) x he2.2
    obtain ⟨f, g, hxf, hxg, hfg, hs3⟩ := ds1_three_of_one e3.1 (h3 e3 he3.1) x he3.2
    have cross : ∀ E ∈ F, ∀ E' ∈ F, E ≠ E' → ∀ y z : α, x ∈ E.1 → x ∈ E'.1 → y ∈ E.1 →
        z ∈ E'.1 → x ≠ y → y ≠ z := by
      intro E hE E' hE' hEE y z m1 m2 m3 m4 hxy hyz
      subst hyz; exact hEE (noRep E hE E' hE' x y hxy m1 m3 m2 m4)
    have mb : b ∈ e1.1 := by rw [hs1]; simp
    have mc : c ∈ e1.1 := by rw [hs1]; simp
    have md : d ∈ e2.1 := by rw [hs2]; simp
    have me : e ∈ e2.1 := by rw [hs2]; simp
    have mf : f ∈ e3.1 := by rw [hs3]; simp
    have mg : g ∈ e3.1 := by rw [hs3]; simp
    have hbd := cross e1 he1.1 e2 he2.1 h12 b d he1.2 he2.2 mb md hxb
    have hbe := cross e1 he1.1 e2 he2.1 h12 b e he1.2 he2.2 mb me hxb
    have hcd := cross e1 he1.1 e2 he2.1 h12 c d he1.2 he2.2 mc md hxc
    have hce := cross e1 he1.1 e2 he2.1 h12 c e he1.2 he2.2 mc me hxc
    have hbf := cross e1 he1.1 e3 he3.1 h13 b f he1.2 he3.2 mb mf hxb
    have hbg := cross e1 he1.1 e3 he3.1 h13 b g he1.2 he3.2 mb mg hxb
    have hcf := cross e1 he1.1 e3 he3.1 h13 c f he1.2 he3.2 mc mf hxc
    have hcg := cross e1 he1.1 e3 he3.1 h13 c g he1.2 he3.2 mc mg hxc
    have hdf := cross e2 he2.1 e3 he3.1 h23 d f he2.2 he3.2 md mf hxd
    have hdg := cross e2 he2.1 e3 he3.1 h23 d g he2.2 he3.2 md mg hxd
    have hef := cross e2 he2.1 e3 he3.1 h23 e f he2.2 he3.2 me mf hxe
    have heg := cross e2 he2.1 e3 he3.1 h23 e g he2.2 he3.2 me mg hxe
    refine Cover.case_S1_degree3 V F hv hm hw hIH x b c d e f g ?_
      (ds1_mem F hm e1 he1.1 _ hs1) (ds1_mem F hm e2 he2.1 _ hs2) (ds1_mem F hm e3 he3.1 _ hs3)
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      List.nodup_nil, and_true]
    repeat' constructor
    all_goals first | exact not_false | assumption | exact Ne.symm (by assumption)
  have hdeg : ∀ x : α, (F.filter (fun e => x ∈ e.1)).card ≤ 2 :=
    fun x => not_lt.mp (fun h => hd3 ⟨x, h⟩)
  have deg3 : ∀ x : α, ∀ E1 ∈ F, ∀ E2 ∈ F, ∀ E3 ∈ F, x ∈ E1.1 → x ∈ E2.1 → x ∈ E3.1 →
      E1 ≠ E2 → E1 ≠ E3 → E2 ≠ E3 → False := by
    intro x E1 hE1 E2 hE2 E3 hE3 m1 m2 m3 n12 n13 n23
    exact hd3 ⟨x, Finset.two_lt_card.mpr ⟨E1, Finset.mem_filter.mpr ⟨hE1, m1⟩,
      E2, Finset.mem_filter.mpr ⟨hE2, m2⟩, E3, Finset.mem_filter.mpr ⟨hE3, m3⟩, n12, n13, n23⟩⟩
  -- a variable of degree one
  by_cases hd1 : ∃ e0 ∈ F, ∃ a ∈ e0.1, ∀ e ∈ F, a ∈ e.1 → e = e0
  · obtain ⟨e0, he0, a, ha, hauniq⟩ := hd1
    obtain ⟨b, c, hab, hac, hbc, hs0⟩ := ds1_three_of_one e0.1 (h3 e0 he0) a ha
    have he0eq := ds1_eq F hm e0 he0 _ hs0
    have m0 := ds1_mem F hm e0 he0 _ hs0
    have hb0 : b ∈ e0.1 := by rw [hs0]; simp
    have hc0 : c ∈ e0.1 := by rw [hs0]; simp
    by_cases hb1 : ∀ e ∈ F, b ∈ e.1 → e = e0
    · refine Cover.case_S1_degree_one V F hv hm hw hIH h3 a b c ?_ m0 ?_
      · simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true]
        repeat' constructor
        all_goals first | exact not_false | assumption | exact Ne.symm (by assumption)
      · intro e he hne
        exact ⟨fun h => hne (by rw [hauniq e he h, he0eq]),
          fun h => hne (by rw [hb1 e he h, he0eq])⟩
    by_cases hc1 : ∀ e ∈ F, c ∈ e.1 → e = e0
    · have hs0' : e0.1 = {a, c, b} := by
        rw [hs0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have he0eq' := ds1_eq F hm e0 he0 _ hs0'
      refine Cover.case_S1_degree_one V F hv hm hw hIH h3 a c b ?_ (ds1_mem F hm e0 he0 _ hs0') ?_
      · simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true]
        repeat' constructor
        all_goals first | exact not_false | assumption | exact Ne.symm (by assumption)
      · intro e he hne
        exact ⟨fun h => hne (by rw [hauniq e he h, he0eq']),
          fun h => hne (by rw [hc1 e he h, he0eq'])⟩
    push Not at hb1 hc1
    obtain ⟨Xb, hXb, hbXb, hXb0⟩ := hb1
    obtain ⟨Xc, hXc, hcXc, hXc0⟩ := hc1
    by_cases hz : ∃ z, z ∈ Xb.1 ∧ z ∈ Xc.1
    · obtain ⟨z, hz1, hz2⟩ := hz
      have hs0' : e0.1 = {b, c, a} := by
        rw [hs0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact ds1_tri V F hv hm hw hIH h3 hpair hdeg noRep e0 Xb Xc he0 hXb hXc b c a hbc
        (Ne.symm hab) (Ne.symm hac) hs0' hbXb hcXc hXb0 hXc0 z hz1 hz2
    · obtain ⟨d, e, hbd, hbe, hde, hsb⟩ := ds1_three_of_one Xb.1 (h3 Xb hXb) b hbXb
      obtain ⟨f, g, hcf, hcg, hfg, hsc⟩ := ds1_three_of_one Xc.1 (h3 Xc hXc) c hcXc
      have haXb : a ∉ Xb.1 := fun h => hXb0 (hauniq Xb hXb h)
      have haXc : a ∉ Xc.1 := fun h => hXc0 (hauniq Xc hXc h)
      have hcXb : c ∉ Xb.1 := fun h => hXb0 (noRep Xb hXb e0 he0 b c hbc hbXb h hb0 hc0)
      have hbXc : b ∉ Xc.1 := fun h => hXc0 (noRep Xc hXc e0 he0 b c hbc h hcXc hb0 hc0)
      have dj : ∀ x y : α, x ∈ Xb.1 → y ∈ Xc.1 → x ≠ y := by
        intro x y hx hy hxy; subst hxy; exact hz ⟨x, hx, hy⟩
      have md : d ∈ Xb.1 := by rw [hsb]; simp
      have me : e ∈ Xb.1 := by rw [hsb]; simp
      have mf : f ∈ Xc.1 := by rw [hsc]; simp
      have mg : g ∈ Xc.1 := by rw [hsc]; simp
      have hdf := dj d f md mf
      have hdg := dj d g md mg
      have hef := dj e f me mf
      have heg := dj e g me mg
      have hXbeq := ds1_eq F hm Xb hXb _ hsb
      have hXceq := ds1_eq F hm Xc hXc _ hsc
      rw [hsb] at haXb hcXb; rw [hsc] at haXc hbXc
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at haXb hcXb haXc hbXc
      obtain ⟨-, had, hae⟩ := haXb
      obtain ⟨-, hcd, hce⟩ := hcXb
      obtain ⟨-, haf, hag⟩ := haXc
      obtain ⟨-, hbf, hbg⟩ := hbXc
      refine Cover.case_S1_degree_one_both V F hv hm hw hIH h3 a b c d e f g ?_ m0
        (ds1_mem F hm Xb hXb _ hsb) (ds1_mem F hm Xc hXc _ hsc) ?_
      · simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
          List.nodup_nil, and_true]
        repeat' constructor
        all_goals first | exact not_false | assumption | exact Ne.symm (by assumption)
      · intro x hx n0 nb nc
        have n0' : x ≠ e0 := by rw [he0eq]; exact n0
        have nb' : x ≠ Xb := by rw [hXbeq]; exact nb
        have nc' : x ≠ Xc := by rw [hXceq]; exact nc
        refine ⟨fun h => n0' (hauniq x hx h), fun h => ?_, fun h => ?_⟩
        · exact deg3 b e0 he0 Xb hXb x hx hb0 hbXb h (Ne.symm hXb0) (Ne.symm n0')
            (Ne.symm nb')
        · exact deg3 c e0 he0 Xc hXc x hx hc0 hcXc h (Ne.symm hXc0) (Ne.symm n0')
            (Ne.symm nc')
  -- every variable occurring has degree two
  push Not at hd1
  obtain ⟨e0, he0⟩ := hFne
  obtain ⟨a, b, c, hab, hac, hbc, hs0⟩ := Finset.card_eq_three.mp (h3 e0 he0)
  have ha0 : a ∈ e0.1 := by rw [hs0]; simp
  have hb0 : b ∈ e0.1 := by rw [hs0]; simp
  have hc0 : c ∈ e0.1 := by rw [hs0]; simp
  obtain ⟨Xa, hXa, haXa, hXa0⟩ := hd1 e0 he0 a ha0
  obtain ⟨Xb, hXb, hbXb, hXb0⟩ := hd1 e0 he0 b hb0
  obtain ⟨Xc, hXc, hcXc, hXc0⟩ := hd1 e0 he0 c hc0
  by_cases hzab : ∃ z, z ∈ Xa.1 ∧ z ∈ Xb.1
  · obtain ⟨z, hz1, hz2⟩ := hzab
    exact ds1_tri V F hv hm hw hIH h3 hpair hdeg noRep e0 Xa Xb he0 hXa hXb a b c hab
      hac hbc hs0 haXa hbXb hXa0 hXb0 z hz1 hz2
  by_cases hzac : ∃ z, z ∈ Xa.1 ∧ z ∈ Xc.1
  · obtain ⟨z, hz1, hz2⟩ := hzac
    have hs0' : e0.1 = {a, c, b} := by
      rw [hs0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact ds1_tri V F hv hm hw hIH h3 hpair hdeg noRep e0 Xa Xc he0 hXa hXc a c b hac
      hab (Ne.symm hbc) hs0' haXa hcXc hXa0 hXc0 z hz1 hz2
  by_cases hzbc : ∃ z, z ∈ Xb.1 ∧ z ∈ Xc.1
  · obtain ⟨z, hz1, hz2⟩ := hzbc
    have hs0' : e0.1 = {b, c, a} := by
      rw [hs0]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact ds1_tri V F hv hm hw hIH h3 hpair hdeg noRep e0 Xb Xc he0 hXb hXc b c a hbc
      (Ne.symm hab) (Ne.symm hac) hs0' hbXb hcXc hXb0 hXc0 z hz1 hz2
  -- the ∃ configuration
  obtain ⟨d, e, had, hae, hde, hsa⟩ := ds1_three_of_one Xa.1 (h3 Xa hXa) a haXa
  obtain ⟨f, g, hbf, hbg, hfg, hsb⟩ := ds1_three_of_one Xb.1 (h3 Xb hXb) b hbXb
  obtain ⟨h, i, hch, hci, hhi, hsc⟩ := ds1_three_of_one Xc.1 (h3 Xc hXc) c hcXc
  have dj : ∀ (X Y : Clause α), (¬∃ z, z ∈ X.1 ∧ z ∈ Y.1) → ∀ x y : α, x ∈ X.1 → y ∈ Y.1 →
      x ≠ y := by
    intro X Y hXY x y hx hy hxy; subst hxy; exact hXY ⟨x, hx, hy⟩
  have md : d ∈ Xa.1 := by rw [hsa]; simp
  have me : e ∈ Xa.1 := by rw [hsa]; simp
  have mf : f ∈ Xb.1 := by rw [hsb]; simp
  have mg : g ∈ Xb.1 := by rw [hsb]; simp
  have mh : h ∈ Xc.1 := by rw [hsc]; simp
  have mi : i ∈ Xc.1 := by rw [hsc]; simp
  have hdf := dj Xa Xb hzab d f md mf
  have hdg := dj Xa Xb hzab d g md mg
  have hef := dj Xa Xb hzab e f me mf
  have heg := dj Xa Xb hzab e g me mg
  have hdh := dj Xa Xc hzac d h md mh
  have hdi := dj Xa Xc hzac d i md mi
  have heh := dj Xa Xc hzac e h me mh
  have hei := dj Xa Xc hzac e i me mi
  have hfh := dj Xb Xc hzbc f h mf mh
  have hfi := dj Xb Xc hzbc f i mf mi
  have hgh := dj Xb Xc hzbc g h mg mh
  have hgi := dj Xb Xc hzbc g i mg mi
  have hbXa : b ∉ Xa.1 := fun hh => hXa0 (noRep Xa hXa e0 he0 a b hab haXa hh ha0 hb0)
  have hcXa : c ∉ Xa.1 := fun hh => hXa0 (noRep Xa hXa e0 he0 a c hac haXa hh ha0 hc0)
  have haXb : a ∉ Xb.1 := fun hh => hXb0 (noRep Xb hXb e0 he0 a b hab hh hbXb ha0 hb0)
  have hcXb : c ∉ Xb.1 := fun hh => hXb0 (noRep Xb hXb e0 he0 b c hbc hbXb hh hb0 hc0)
  have haXc : a ∉ Xc.1 := fun hh => hXc0 (noRep Xc hXc e0 he0 a c hac hh hcXc ha0 hc0)
  have hbXc : b ∉ Xc.1 := fun hh => hXc0 (noRep Xc hXc e0 he0 b c hbc hh hcXc hb0 hc0)
  rw [hsa] at hbXa hcXa; rw [hsb] at haXb hcXb; rw [hsc] at haXc hbXc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hbXa hcXa haXb hcXb haXc hbXc
  obtain ⟨-, hbd, hbe⟩ := hbXa
  obtain ⟨-, hcd, hce⟩ := hcXa
  obtain ⟨-, haf, hag⟩ := haXb
  obtain ⟨-, hcf, hcg⟩ := hcXb
  obtain ⟨-, hah, hai⟩ := haXc
  obtain ⟨-, hbh, hbi⟩ := hbXc
  refine Cover.case_S1_exists V F hv hm hw hIH h3 hpair hdeg a b c d e f g h i ?_
    (ds1_mem F hm e0 he0 _ hs0) (ds1_mem F hm Xa hXa _ hsa) (ds1_mem F hm Xb hXb _ hsb)
    (ds1_mem F hm Xc hXc _ hsc)
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
    List.nodup_nil, and_true]
  repeat' constructor
  all_goals first | exact not_false | assumption | exact Ne.symm (by assumption)
