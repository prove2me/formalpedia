-- Prove2me | solution 1 for OneTwoThree.Weighting.odd_blue_case
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T03:11:55.079449+00:00
-- url     : https://prove2.me/submissions/361068bf-17ef-4dd1-a3e5-151b7b07ac13

import Mathlib
import Definitions.hex_e6.hex_4f.Def_OneTwoThree_Weighting_Setting
import Theorems.hex_7f.hex_d2.Thm_OneTwoThree_Weighting_lemma_7
import Theorems.hex_aa.hex_dd.Thm_OneTwoThree_Weighting_lemma_8
import Theorems.hex_58.hex_08.Thm_OneTwoThree_Weighting_lemma_9

open Finset SimpleGraph OneTwoThree.Weighting

namespace OneTwoThreePortOddBlue

private lemma notMem_takeUntil_end {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {a c d : W} (r : H.Walk a d) (hr : r.IsPath) (hc : c ∈ r.support) (hcd : c ≠ d) :
    d ∉ (r.takeUntil c hc).support := by
  intro hd
  have hspec := congr_arg SimpleGraph.Walk.support (r.take_spec hc)
  rw [SimpleGraph.Walk.support_append] at hspec
  have hnd : r.support.Nodup := hr.support_nodup
  rw [← hspec] at hnd
  have hdrop_ne : (r.dropUntil c hc).length ≠ 0 := by
    intro h0
    have heq := SimpleGraph.Walk.eq_of_length_eq_zero h0
    exact hcd heq
  have hd_tail : d ∈ (r.dropUntil c hc).support.tail := by
    cases hq : r.dropUntil c hc with
    | nil => rw [hq] at hdrop_ne; simp at hdrop_ne
    | @cons _ w _ hadj q' =>
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
      exact q'.end_mem_support
  rw [List.nodup_append] at hnd
  exact hnd.2.2 d hd d hd_tail rfl

private lemma four_point_path_avoid {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (hH : H.Connected) {a b c d : W} (hcd : c ≠ d)
    (p : H.Walk a b) (hp : p.IsPath) (hc_p : c ∉ p.support) :
    (∃ q : H.Walk b c, q.IsPath ∧ d ∉ q.support) ∨
      (∃ q : H.Walk a d, q.IsPath ∧ c ∉ q.support) := by
  classical
  by_cases hd_p : d ∈ p.support
  · right
    refine ⟨p.takeUntil d hd_p, hp.takeUntil hd_p, fun hc => hc_p (p.support_takeUntil_subset_support hd_p hc)⟩
  · obtain ⟨r₀⟩ := hH a d
    let r : H.Walk a d := r₀.bypass
    have hr : r.IsPath := r₀.bypass_isPath
    by_cases hc_r : c ∈ r.support
    · left
      let r₁ : H.Walk a c := r.takeUntil c hc_r
      have hd_r₁ : d ∉ r₁.support := notMem_takeUntil_end r hr hc_r hcd
      let w : H.Walk b c := p.reverse.append r₁
      have hd_w : d ∉ w.support := by
        intro hdw
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hdw
        rcases hdw with h1 | h2
        · have : d ∈ p.reverse.support := h1
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          exact hd_p this
        · exact hd_r₁ (List.mem_of_mem_tail h2)
      refine ⟨w.bypass, w.bypass_isPath, fun hd => hd_w (w.support_bypass_subset_support hd)⟩
    · right
      exact ⟨r, hr, hc_r⟩

private lemma insert_blue_goodPartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₀ v_other : V} (hne : v₀ ≠ v_other)
    {R B : Finset V} (hdisj : Disjoint R B) (hunion : R ∪ B = ({v₀, v_other} : Finset V)ᶜ)
    (hRind : G.IsIndepSet (R : Set V))
    (hconn : ((G.between (R : Set V) (B : Set V)).induce ((R ∪ B : Finset V) : Set V)).Connected)
    (hBodd : Odd #B) {q : V} (hq : q ∈ G.neighborFinset v_other ∩ R) :
    IsGoodPartition G ({v₀} : Finset V)ᶜ R (insert v_other B) ∧
      (G.induce ({v₀}ᶜ : Set V)).Connected := by
  have hv_notR : v_other ∉ R := fun h => by
    have := hunion ▸ Finset.mem_union_left B h; simp at this
  have hv_notB : v_other ∉ B := fun h => by
    have := hunion ▸ Finset.mem_union_right R h; simp at this
  have hdisj' : Disjoint R (insert v_other B) := Finset.disjoint_insert_right.mpr ⟨hv_notR, hdisj⟩
  have hunion' : R ∪ insert v_other B = ({v₀} : Finset V)ᶜ := by
    ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton]
    constructor
    · rintro (huR | rfl | huB)
      · have : u ∈ ({v₀, v_other} : Finset V)ᶜ := hunion ▸ Finset.mem_union_left B huR
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this.1
      · exact hne.symm
      · have : u ∈ ({v₀, v_other} : Finset V)ᶜ := hunion ▸ Finset.mem_union_right R huB
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this.1
    · intro hu
      by_cases huv : u = v_other
      · exact Or.inr (Or.inl huv)
      · have hmem : u ∈ R ∪ B := by rw [hunion]; simp [hu, huv]
        rcases Finset.mem_union.mp hmem with hR | hB
        · exact Or.inl hR
        · exact Or.inr (Or.inr hB)
  have hBeven' : Even #(insert v_other B) := by
    rw [Finset.card_insert_of_notMem hv_notB]; exact hBodd.add_one
  have hconn' : ((G.between (R : Set V) ((insert v_other B : Finset V) : Set V)).induce
      ((R ∪ insert v_other B : Finset V) : Set V)).Connected := by
    rw [Finset.mem_inter, G.mem_neighborFinset] at hq
    have hsub : R ∪ B ⊆ R ∪ insert v_other B :=
      Finset.union_subset_union_right (Finset.subset_insert v_other B)
    let H := (G.between (R : Set V) ((insert v_other B : Finset V) : Set V)).induce
      ((R ∪ insert v_other B : Finset V) : Set V)
    let φ : (G.between (R : Set V) (B : Set V)).induce ((R ∪ B : Finset V) : Set V) →g H :=
      { toFun := fun u => ⟨u.1, Finset.mem_coe.mpr (hsub (Finset.mem_coe.mp u.2))⟩
        map_rel' := fun {u v} huv => by
          refine ⟨huv.1, ?_⟩
          rcases huv.2 with ⟨huR, hvB⟩ | ⟨huB, hvR⟩
          · exact Or.inl ⟨huR, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hvB))⟩
          · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp huB)), hvR⟩ }
    have hq_in : q ∈ ((R ∪ insert v_other B : Finset V) : Set V) :=
      Finset.mem_coe.mpr (Finset.mem_union_left _ hq.2)
    have hq_in0 : q ∈ ((R ∪ B : Finset V) : Set V) :=
      Finset.mem_coe.mpr (Finset.mem_union_left _ hq.2)
    refine @SimpleGraph.Connected.mk _ H (fun a b => ?_) ⟨⟨q, hq_in⟩⟩
    have hreach : ∀ w : ↥((R ∪ insert v_other B : Finset V) : Set V), H.Reachable w ⟨q, hq_in⟩ := by
      rintro ⟨w, hw⟩
      by_cases hwv : w = v_other
      · subst hwv
        exact SimpleGraph.Adj.reachable ⟨hq.1, Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_insert_self w B), hq.2⟩⟩
      · have hw0 : w ∈ ((R ∪ B : Finset V) : Set V) := by
          have hw' : w ≠ v₀ := by have := hunion' ▸ Finset.mem_coe.mp hw; simpa using this
          rw [Finset.mem_coe, hunion]; simp [hw', hwv]
        exact (hconn ⟨w, hw0⟩ ⟨q, hq_in0⟩).map φ
    exact (hreach a).trans (hreach b).symm
  refine ⟨⟨hdisj', hunion', hRind, hconn', hBeven'⟩, ?_⟩
  let ψ : (G.between (R : Set V) ((insert v_other B : Finset V) : Set V)).induce
      ((R ∪ insert v_other B : Finset V) : Set V) →g G.induce ({v₀}ᶜ : Set V) :=
    { toFun := fun u => ⟨u.1, by
        have h : u.1 ∈ ({v₀} : Finset V)ᶜ := by rw [← hunion']; exact Finset.mem_coe.mp u.2
        simpa using h⟩
      map_rel' := fun h => h.1 }
  refine @SimpleGraph.Connected.mk _ (G.induce ({v₀}ᶜ : Set V)) (fun a b => ?_) ⟨⟨v_other, hne.symm⟩⟩
  have ha : a.1 ∈ ((R ∪ insert v_other B : Finset V) : Set V) := by
    rw [Finset.mem_coe, hunion']; simp only [Finset.mem_compl, Finset.mem_singleton]; exact a.2
  have hb : b.1 ∈ ((R ∪ insert v_other B : Finset V) : Set V) := by
    rw [Finset.mem_coe, hunion']; simp only [Finset.mem_compl, Finset.mem_singleton]; exact b.2
  simpa [ψ] using (hconn' ⟨a.1, ha⟩ ⟨b.1, hb⟩).map ψ

private lemma insert_red_blue_case {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
    {R B : Finset V} (hdisj : Disjoint R B) (hunion : R ∪ B = ({x, y} : Finset V)ᶜ)
    (hRind : G.IsIndepSet (R : Set V))
    (hconn : ((G.between (R : Set V) (B : Set V)).induce ((R ∪ B : Finset V) : Set V)).Connected)
    (hBodd : Odd #B) (hx_red : G.neighborFinset x ∩ R = ∅)
    (hcon : (∃ z ∈ B, G.Adj x z) ∨ (∃ q ∈ R, G.Adj y q)) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω := by
  have hx_notB : x ∉ B := fun h => by have := hunion ▸ Finset.mem_union_right R h; simp at this
  have hy_notR : y ∉ R := fun h => by have := hunion ▸ Finset.mem_union_left B h; simp at this
  have hy_notB : y ∉ B := fun h => by have := hunion ▸ Finset.mem_union_right R h; simp at this
  let R' : Finset V := insert x R
  let B' : Finset V := insert y B
  have hdisj' : Disjoint R' B' :=
    Finset.disjoint_insert_left.mpr ⟨by simp [B', hxy.ne, hx_notB], Finset.disjoint_insert_right.mpr ⟨hy_notR, hdisj⟩⟩
  have hunion' : R' ∪ B' = univ := by
    ext v; simp only [R', B', Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
    by_cases hvx : v = x
    · exact Or.inl (Or.inl hvx)
    · by_cases hvy : v = y
      · exact Or.inr (Or.inl hvy)
      · have hmem : v ∈ R ∪ B := by rw [hunion]; simp [hvx, hvy]
        rcases Finset.mem_union.mp hmem with hR | hB
        · exact Or.inl (Or.inr hR)
        · exact Or.inr (Or.inr hB)
  have hRind' : G.IsIndepSet (R' : Set V) := by
    rw [Finset.coe_insert, SimpleGraph.isIndepSet_iff, Set.pairwise_insert]
    refine ⟨hRind, fun r hr _ => ?_⟩
    have hna : ¬ G.Adj x r := fun hadj => by
      have hm : r ∈ G.neighborFinset x ∩ R := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x r).mpr hadj, Finset.mem_coe.mp hr⟩
      rw [hx_red] at hm; exact Finset.notMem_empty r hm
    exact ⟨hna, fun h => hna h.symm⟩
  have hBeven' : Even #B' := by rw [Finset.card_insert_of_notMem hy_notB]; exact hBodd.add_one
  have hconn' : ((G.between (R' : Set V) (B' : Set V)).induce ((R' ∪ B' : Finset V) : Set V)).Connected := by
    let H := (G.between (R' : Set V) (B' : Set V)).induce ((R' ∪ B' : Finset V) : Set V)
    let φ : (G.between (R : Set V) (B : Set V)).induce ((R ∪ B : Finset V) : Set V) →g H :=
      { toFun := fun u => ⟨u.1, by rw [Finset.mem_coe, hunion']; simp⟩
        map_rel' := fun {u v} huv => by
          refine ⟨huv.1, ?_⟩
          rcases huv.2 with ⟨huR, hvB⟩ | ⟨huB, hvR⟩
          · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp huR)),
              Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hvB))⟩
          · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp huB)),
              Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hvR))⟩ }
    have hx_in : x ∈ ((R' ∪ B' : Finset V) : Set V) := by rw [Finset.mem_coe, hunion']; simp
    have hy_in : y ∈ ((R' ∪ B' : Finset V) : Set V) := by rw [Finset.mem_coe, hunion']; simp
    have hxyH : H.Adj ⟨x, hx_in⟩ ⟨y, hy_in⟩ :=
      ⟨hxy, Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_insert_self x R), Finset.mem_coe.mpr (Finset.mem_insert_self y B)⟩⟩
    have hcomp : ∀ (w : V) (hw : w ∈ ((R ∪ B : Finset V) : Set V)),
        H.Reachable ⟨x, hx_in⟩ ⟨w, by rw [Finset.mem_coe, hunion']; simp⟩ →
        ∀ v : ↥((R' ∪ B' : Finset V) : Set V), H.Reachable ⟨x, hx_in⟩ v := by
      intro w hw hxw ⟨v, hv⟩
      by_cases hvx : v = x
      · subst hvx; exact SimpleGraph.Reachable.refl _
      · by_cases hvy : v = y
        · subst hvy; exact hxyH.reachable
        · have hv0 : v ∈ ((R ∪ B : Finset V) : Set V) := by rw [Finset.mem_coe, hunion]; simp [hvx, hvy]
          exact hxw.trans ((hconn ⟨w, hw⟩ ⟨v, hv0⟩).map φ)
    have hreach : ∀ v : ↥((R' ∪ B' : Finset V) : Set V), H.Reachable ⟨x, hx_in⟩ v := by
      rcases hcon with ⟨z, hzB, hxz⟩ | ⟨q, hqR, hyq⟩
      · have hz0 : z ∈ ((R ∪ B : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_union_right R hzB)
        have hxzH : H.Adj ⟨x, hx_in⟩ ⟨z, by rw [Finset.mem_coe, hunion']; simp⟩ :=
          ⟨hxz, Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_insert_self x R),
            Finset.mem_coe.mpr (Finset.mem_insert_of_mem hzB)⟩⟩
        exact hcomp z hz0 hxzH.reachable
      · have hq0 : q ∈ ((R ∪ B : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_union_left B hqR)
        have hyqH : H.Adj ⟨y, hy_in⟩ ⟨q, by rw [Finset.mem_coe, hunion']; simp⟩ :=
          ⟨hyq, Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_insert_self y B),
            Finset.mem_coe.mpr (Finset.mem_insert_of_mem hqR)⟩⟩
        exact hcomp q hq0 (hxyH.reachable.trans hyqH.reachable)
    exact @SimpleGraph.Connected.mk _ H (fun a b => (hreach a).symm.trans (hreach b)) ⟨⟨x, hx_in⟩⟩
  have hG_conn : G.Connected := by
    let ψ : (G.between (R' : Set V) (B' : Set V)).induce ((R' ∪ B' : Finset V) : Set V) →g G :=
      { toFun := Subtype.val, map_rel' := fun h => h.1 }
    refine @SimpleGraph.Connected.mk _ G (fun a b => ?_) ⟨x⟩
    have ha : a ∈ ((R' ∪ B' : Finset V) : Set V) := by rw [Finset.mem_coe, hunion']; simp
    have hb : b ∈ ((R' ∪ B' : Finset V) : Set V) := by rw [Finset.mem_coe, hunion']; simp
    exact (hconn' ⟨a, ha⟩ ⟨b, hb⟩).map ψ
  obtain ⟨ω, h1, h2, _⟩ := OneTwoThree.Weighting.lemma_7 G hG_conn R' B' ⟨hdisj', hunion', hRind', hconn', hBeven'⟩
  exact ⟨ω, h1, h2⟩

private lemma rearranging_extend {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v₀ v_other : V} (hv_adj : G.Adj v₀ v_other)
    {R B : Finset V} (hdisj : Disjoint R B) (hunion : R ∪ B = ({v₀, v_other} : Finset V)ᶜ)
    (hRind : G.IsIndepSet (R : Set V))
    (hconn : ((G.between (R : Set V) (B : Set V)).induce ((R ∪ B : Finset V) : Set V)).Connected)
    (hBodd : Odd #B) {u₀ b_end r_end : V}
    (hu₀_R : u₀ ∈ R) (hu₀_eq : G.neighborFinset v₀ ∩ R = {u₀})
    (hb_end : b_end ∈ G.neighborFinset v₀ ∩ B)
    (hr_end : r_end ∈ G.neighborFinset v_other ∩ R)
    (q : (G.between (R : Set V) (B : Set V)).Walk b_end r_end)
    (hq_path : q.IsPath) (hu₀_not : u₀ ∉ q.support) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω := by
  obtain ⟨hRB', hconn_v₀⟩ :=
    insert_blue_goodPartition G hv_adj.ne hdisj hunion hRind hconn hBodd hr_end
  let B' : Finset V := insert v_other B
  let φ : G.between (R : Set V) (B : Set V) →g G.between (R : Set V) (B' : Set V) :=
    { toFun := id
      map_rel' := fun {a b} hab => by
        refine ⟨hab.1, ?_⟩
        rcases hab.2 with ⟨haR, hbB⟩ | ⟨haB, hbR⟩
        · exact Or.inl ⟨haR, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hbB))⟩
        · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp haB)), hbR⟩ }
  let q_V : (G.between (R : Set V) (B' : Set V)).Walk b_end r_end := q.map φ
  have hsupp_qV : q_V.support = q.support := by
    rw [SimpleGraph.Walk.support_map]; exact List.map_id _
  have hqV_path : q_V.IsPath := by rw [SimpleGraph.Walk.isPath_def, hsupp_qV]; exact hq_path.support_nodup
  have hv_other_not : v_other ∉ q.support := by
    have hmem_RB : ∀ {u w : V}, (G.between (R : Set V) (B : Set V)).Adj u w → u ≠ v_other ∧ w ≠ v_other := by
      intro u w huw
      rcases huw.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' := hunion ▸ Finset.mem_union_left B (Finset.mem_coe.mp h1)
        have h2' := hunion ▸ Finset.mem_union_right R (Finset.mem_coe.mp h2)
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at h1' h2'
        exact ⟨h1'.2, h2'.2⟩
      · have h1' := hunion ▸ Finset.mem_union_right R (Finset.mem_coe.mp h1)
        have h2' := hunion ▸ Finset.mem_union_left B (Finset.mem_coe.mp h2)
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at h1' h2'
        exact ⟨h1'.2, h2'.2⟩
    have hgen : ∀ {u w : V} (q₀ : (G.between (R : Set V) (B : Set V)).Walk u w),
        w ≠ v_other → v_other ∉ q₀.support := by
      intro u w q₀ hw
      induction q₀ with
      | nil => simp [hw.symm]
      | @cons a b c hab q' ih =>
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
        exact ⟨(hmem_RB hab).1.symm, ih hw⟩
    exact hgen q ((G.mem_neighborFinset v_other r_end).mp (Finset.mem_inter.mp hr_end).1).ne.symm
  have hr_adj : G.Adj v_other r_end := (G.mem_neighborFinset v_other r_end).mp (Finset.mem_inter.mp hr_end).1
  have hr_R : r_end ∈ R := (Finset.mem_inter.mp hr_end).2
  have hadj_end : (G.between (R : Set V) (B' : Set V)).Adj r_end v_other :=
    ⟨hr_adj.symm, Or.inl ⟨hr_R, Finset.mem_coe.mpr (Finset.mem_insert_self v_other B)⟩⟩
  let q' : (G.between (R : Set V) (B' : Set V)).Walk b_end v_other := q_V.concat hadj_end
  have hq'_path : q'.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, List.nodup_append]
    refine ⟨hqV_path.support_nodup, List.nodup_singleton _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    exact fun heq => hv_other_not (hsupp_qV ▸ heq ▸ ha)
  have hq'_pos : 0 < q'.length := by rw [SimpleGraph.Walk.length_concat]; omega
  have hu₀_not' : u₀ ∉ q'.support := by
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton, hsupp_qV]
    rintro (h | rfl)
    · exact hu₀_not h
    · have := hunion ▸ Finset.mem_union_left B hu₀_R; simp at this
  have hb_in' : b_end ∈ G.neighborFinset v₀ ∩ B' :=
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hb_end).1, Finset.mem_insert_of_mem (Finset.mem_inter.mp hb_end).2⟩
  have hv_in' : v_other ∈ G.neighborFinset v₀ ∩ B' :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₀ v_other).mpr hv_adj, Finset.mem_insert_self v_other B⟩
  exact OneTwoThree.Weighting.lemma_9 G v₀ hconn_v₀ R B' hRB' u₀ hu₀_R hu₀_eq
    ⟨b_end, v_other, hb_in', hv_in', q', hq'_path, hq'_pos, hu₀_not'⟩

private lemma common_red_neighbor_case {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y q zx : V} (hxy : G.Adj x y)
    {R B : Finset V} (hdisj : Disjoint R B) (hunion : R ∪ B = ({x, y} : Finset V)ᶜ)
    (hRind : G.IsIndepSet (R : Set V))
    (hconn : ((G.between (R : Set V) (B : Set V)).induce ((R ∪ B : Finset V) : Set V)).Connected)
    (hBodd : Odd #B) (hzx : zx ∈ G.neighborFinset x ∩ B)
    (hxq : G.Adj x q) (hyq : G.Adj y q) (hqR : q ∈ R) (hx_red : G.neighborFinset x ∩ R = {q}) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω := by
  classical
  have hqx : q ≠ x := hxq.ne.symm
  have hqy : q ≠ y := hyq.ne.symm
  have hzx_adj : G.Adj x zx := (G.mem_neighborFinset x zx).mp (Finset.mem_inter.mp hzx).1
  have hzxB : zx ∈ B := (Finset.mem_inter.mp hzx).2
  have hzx_ney : zx ≠ y := by have := hunion ▸ Finset.mem_union_right R hzxB; simp at this; exact this.2
  have hzx_neq : zx ≠ q := fun h => Finset.disjoint_left.mp hdisj hqR (h ▸ hzxB)
  have hy_notR : y ∉ R := fun h => by have := hunion ▸ Finset.mem_union_left B h; simp at this
  have hy_notB : y ∉ B := fun h => by have := hunion ▸ Finset.mem_union_right R h; simp at this
  have hx_notB : x ∉ B := fun h => by have := hunion ▸ Finset.mem_union_right R h; simp at this
  -- Auxiliary graph Gtilde on Option V: pendant none ~ some y, delete {x, y} and {x, q}
  let Gtilde : SimpleGraph (Option V) :=
    { Adj := fun a b => match a, b with
        | none, some v => v = y
        | some u, none => u = y
        | some u, some v => G.Adj u v ∧ s(u, v) ≠ s(x, y) ∧ s(u, v) ≠ s(x, q)
        | none, none => False
      symm := ⟨by rintro (_ | u) (_ | v) h <;> first | exact h |
        exact ⟨h.1.symm, fun he => h.2.1 (Sym2.eq_swap.trans he), fun he => h.2.2 (Sym2.eq_swap.trans he)⟩⟩
      loopless := ⟨by rintro (_ | u) h; exacts [h, G.loopless.irrefl u h.1]⟩ }
  let Rtilde : Finset (Option V) := insert none (insert (some x) (R.image Option.some))
  let Btilde : Finset (Option V) := insert (some y) (B.image Option.some)
  have hgood_t : IsGoodPartition Gtilde univ Rtilde Btilde := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine Finset.disjoint_insert_left.mpr ⟨by simp [Btilde],
        Finset.disjoint_insert_left.mpr ⟨by simp [Btilde, hxy.ne, hx_notB],
          Finset.disjoint_insert_right.mpr ⟨by simp [hy_notR],
            Finset.disjoint_left.mpr fun a h1 h2 => ?_⟩⟩⟩
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp h2
      exact Finset.disjoint_left.mp hdisj hr (Option.some.inj heq ▸ hb)
    · ext a; simp only [Rtilde, Btilde, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, iff_true]
      cases a with
      | none => exact Or.inl (Or.inl rfl)
      | some v =>
        by_cases hvx : v = x
        · exact Or.inl (Or.inr (Or.inl (congr_arg some hvx)))
        · by_cases hvy : v = y
          · exact Or.inr (Or.inl (congr_arg some hvy))
          · have hmem : v ∈ R ∪ B := by rw [hunion]; simp [hvx, hvy]
            rcases Finset.mem_union.mp hmem with hR | hB
            · exact Or.inl (Or.inr (Or.inr ⟨v, hR, rfl⟩))
            · exact Or.inr (Or.inr ⟨v, hB, rfl⟩)
    · rw [Finset.coe_insert, Finset.coe_insert, SimpleGraph.isIndepSet_iff, Set.pairwise_insert]
      refine ⟨?_, fun b hb _ => ?_⟩
      · rw [Set.pairwise_insert]
        refine ⟨?_, fun b hb _ => ?_⟩
        · intro a ha b hb hab hadj
          obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
          obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
          exact hRind hr₁ hr₂ (fun h => hab (congr_arg some h)) hadj.1
        · obtain ⟨r, hrR, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
          have hrq : ∀ hadj : G.Adj x r, r = q := fun hadj => by
            have hm : r ∈ G.neighborFinset x ∩ R := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x r).mpr hadj, hrR⟩
            rw [hx_red, Finset.mem_singleton] at hm; exact hm
          exact ⟨fun hadj => hadj.2.2 (by rw [hrq hadj.1]),
            fun hadj => hadj.2.2 (by rw [hrq hadj.1.symm, Sym2.eq_swap])⟩
      · rcases hb with rfl | hb'
        · exact ⟨fun h => hxy.ne h, fun h => hxy.ne h⟩
        · obtain ⟨r, hrR, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb')
          exact ⟨fun h => hy_notR (h ▸ hrR), fun h => hy_notR (h ▸ hrR)⟩
    · have hunion_t : Rtilde ∪ Btilde = univ := by
        ext a; simp only [Rtilde, Btilde, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
          Finset.mem_univ, iff_true]
        cases a with
        | none => exact Or.inl (Or.inl rfl)
        | some v =>
          by_cases hvx : v = x
          · exact Or.inl (Or.inr (Or.inl (congr_arg some hvx)))
          · by_cases hvy : v = y
            · exact Or.inr (Or.inl (congr_arg some hvy))
            · have hmem : v ∈ R ∪ B := by rw [hunion]; simp [hvx, hvy]
              rcases Finset.mem_union.mp hmem with hR | hB
              · exact Or.inl (Or.inr (Or.inr ⟨v, hR, rfl⟩))
              · exact Or.inr (Or.inr ⟨v, hB, rfl⟩)
      let H := (Gtilde.between (Rtilde : Set (Option V)) (Btilde : Set (Option V))).induce
        ((Rtilde ∪ Btilde : Finset (Option V)) : Set (Option V))
      let φ : (G.between (R : Set V) (B : Set V)).induce ((R ∪ B : Finset V) : Set V) →g H :=
        { toFun := fun u => ⟨some u.1, by rw [Finset.mem_coe, hunion_t]; simp⟩
          map_rel' := fun {a b} hab => by
            have ha_x : a.1 ≠ x := by
              have h : a.1 ∈ ({x, y} : Finset V)ᶜ := by rw [← hunion]; exact Finset.mem_coe.mp a.2
              simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h.1
            have hb_x : b.1 ≠ x := by
              have h : b.1 ∈ ({x, y} : Finset V)ᶜ := by rw [← hunion]; exact Finset.mem_coe.mp b.2
              simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h.1
            have hne_xy : s(a.1, b.1) ≠ s(x, y) := fun h => by
              rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact ha_x h1
              · exact hb_x h2
            have hne_xq : s(a.1, b.1) ≠ s(x, q) := fun h => by
              rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact ha_x h1
              · exact hb_x h2
            refine ⟨⟨hab.1, hne_xy, hne_xq⟩, ?_⟩
            rcases hab.2 with ⟨haR, hbB⟩ | ⟨haB, hbR⟩
            · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a.1, Finset.mem_coe.mp haR, rfl⟩))),
                Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b.1, Finset.mem_coe.mp hbB, rfl⟩))⟩
            · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a.1, Finset.mem_coe.mp haB, rfl⟩)),
                Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b.1, Finset.mem_coe.mp hbR, rfl⟩)))⟩ }
      have hq_in : some q ∈ ((Rtilde ∪ Btilde : Finset (Option V)) : Set (Option V)) := by rw [Finset.mem_coe, hunion_t]; simp
      have hy_in : some y ∈ ((Rtilde ∪ Btilde : Finset (Option V)) : Set (Option V)) := by rw [Finset.mem_coe, hunion_t]; simp
      have hnone_in : none ∈ ((Rtilde ∪ Btilde : Finset (Option V)) : Set (Option V)) := by rw [Finset.mem_coe, hunion_t]; simp
      have hq_in0 : q ∈ ((R ∪ B : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_union_left B hqR)
      have hzx_in0 : zx ∈ ((R ∪ B : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_union_right R hzxB)
      have hnone_y : H.Adj ⟨none, hnone_in⟩ ⟨some y, hy_in⟩ :=
        ⟨rfl, Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_insert_self none _), Finset.mem_coe.mpr (Finset.mem_insert_self (some y) _)⟩⟩
      have hy_q : H.Adj ⟨some y, hy_in⟩ ⟨some q, hq_in⟩ := by
        have hne_xy : s(y, q) ≠ s(x, y) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hxy.ne h1.symm
          · exact hqx h2
        have hne_xq : s(y, q) ≠ s(x, q) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hxy.ne h1.symm
          · exact hqy h1.symm
        exact ⟨⟨hyq, hne_xy, hne_xq⟩, Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_insert_self (some y) _),
          Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, hqR, rfl⟩)))⟩⟩
      have hx_zx : H.Adj ⟨some x, by rw [Finset.mem_coe, hunion_t]; simp⟩ ⟨some zx, by rw [Finset.mem_coe, hunion_t]; simp⟩ := by
        have hne_xy : s(x, zx) ≠ s(x, y) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hzx_ney h2
          · exact hxy.ne h1
        have hne_xq : s(x, zx) ≠ s(x, q) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hzx_neq h2
          · exact hqx h1.symm
        exact ⟨⟨hzx_adj, hne_xy, hne_xq⟩,
          Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self (some x) _)),
            Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨zx, hzxB, rfl⟩))⟩⟩
      refine @SimpleGraph.Connected.mk _ H (fun a b => ?_) ⟨⟨some q, hq_in⟩⟩
      have hreach : ∀ v : ↥((Rtilde ∪ Btilde : Finset (Option V)) : Set (Option V)), H.Reachable ⟨some q, hq_in⟩ v := by
        rintro ⟨_ | v, hv⟩
        · exact hy_q.symm.reachable.trans hnone_y.symm.reachable
        · by_cases hvx : v = x
          · subst hvx; exact ((hconn ⟨q, hq_in0⟩ ⟨zx, hzx_in0⟩).map φ).trans hx_zx.symm.reachable
          · by_cases hvy : v = y
            · subst hvy; exact hy_q.symm.reachable
            · have hv0 : v ∈ ((R ∪ B : Finset V) : Set V) := by rw [Finset.mem_coe, hunion]; simp [hvx, hvy]
              exact (hconn ⟨q, hq_in0⟩ ⟨v, hv0⟩).map φ
      exact (hreach a).symm.trans (hreach b)
    · have hnot : (some y : Option V) ∉ B.image Option.some := by simp [hy_notB]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (Option.some_injective _)]
      exact hBodd.add_one
  have hGtilde_conn : Gtilde.Connected := by
    let ψ : (Gtilde.between (Rtilde : Set (Option V)) (Btilde : Set (Option V))).induce
        ((Rtilde ∪ Btilde : Finset (Option V)) : Set (Option V)) →g Gtilde :=
      { toFun := Subtype.val, map_rel' := fun h => h.1 }
    have hunion_t := hgood_t.2.1
    refine @SimpleGraph.Connected.mk _ Gtilde (fun a b => ?_) ⟨none⟩
    have ha : a ∈ ((Rtilde ∪ Btilde : Finset (Option V)) : Set (Option V)) := by rw [Finset.mem_coe, hunion_t]; simp
    have hb : b ∈ ((Rtilde ∪ Btilde : Finset (Option V)) : Set (Option V)) := by rw [Finset.mem_coe, hunion_t]; simp
    exact (hgood_t.2.2.2.1 ⟨a, ha⟩ ⟨b, hb⟩).map ψ
  obtain ⟨ωt, hωt_bd, hωt_col, hωt_par⟩ :=
    OneTwoThree.Weighting.lemma_7 Gtilde hGtilde_conn Rtilde Btilde hgood_t
  have hωt_wy : ωt s(none, some y) = 2 := by
    have hnone_deg : wdeg Gtilde ωt none = ωt s(none, some y) := by
      unfold wdeg
      have hsing : Gtilde.neighborFinset none = {some y} := by
        ext a; rw [Gtilde.mem_neighborFinset, Finset.mem_singleton]
        cases a <;> simp [Gtilde]
      rw [hsing, Finset.sum_singleton]
    have hev : Even (ωt s(none, some y)) := by
      rw [← hnone_deg]; exact (hωt_par none).mpr (Finset.mem_insert_self none _)
    have hbd := hωt_bd s(none, some y) (Gtilde.mem_edgeSet.mpr (show Gtilde.Adj none (some y) from rfl))
    rw [Finset.mem_Icc] at hbd; obtain ⟨k, hk⟩ := hev; omega
  -- Transfer ωt to ω₀ on G with weight 2 on {x, y} and {x, q}
  let ω₀ : Sym2 V → ℕ := fun e => if e = s(x, y) ∨ e = s(x, q) then 2 else ωt (Sym2.map Option.some e)
  have hω₀_bd : IsWeighting G 3 ω₀ := by
    intro e he; dsimp only [ω₀]; split_ifs with h
    · simp
    · push Not at h
      induction e using Sym2.ind with | _ u v =>
      exact hωt_bd s(some u, some v) (Gtilde.mem_edgeSet.mpr ⟨G.mem_edgeSet.mp he, h.1, h.2⟩)
  -- Helper: compute wdeg G ω₀ v in terms of wdeg Gtilde ωt (some v)
  have hGtilde_some_eq : ∀ v : V,
      (∑ w ∈ (G.neighborFinset v).filter (fun w => s(v, w) ≠ s(x, y) ∧ s(v, w) ≠ s(x, q)),
        ωt s(some v, some w)) + (if v = y then 2 else 0) = wdeg Gtilde ωt (some v) := by
    intro v
    have hsplit : Gtilde.neighborFinset (some v) =
        ((Gtilde.neighborFinset (some v)).filter (· ≠ none)) ∪
        ((Gtilde.neighborFinset (some v)).filter (· = none)) := by ext a; simp; tauto
    have hd : Disjoint ((Gtilde.neighborFinset (some v)).filter (· ≠ none))
        ((Gtilde.neighborFinset (some v)).filter (· = none)) :=
      Finset.disjoint_left.mpr fun a h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hp1 : ∑ a ∈ (Gtilde.neighborFinset (some v)).filter (· ≠ none), ωt s(some v, a) =
        ∑ w ∈ (G.neighborFinset v).filter (fun w => s(v, w) ≠ s(x, y) ∧ s(v, w) ≠ s(x, q)),
          ωt s(some v, some w) := by
      refine (Finset.sum_bij (fun w _ => some w) ?_ (fun _ _ _ _ h => Option.some.inj h) ?_ (fun _ _ => rfl)).symm
      · intro w hw; rw [Finset.mem_filter, G.mem_neighborFinset] at hw
        exact Finset.mem_filter.mpr ⟨(Gtilde.mem_neighborFinset (some v) (some w)).mpr ⟨hw.1, hw.2.1, hw.2.2⟩, Option.some_ne_none w⟩
      · intro a ha; cases a with
        | none => simp at ha
        | some w =>
          rw [Finset.mem_filter, Gtilde.mem_neighborFinset] at ha
          exact ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v w).mpr ha.1.1, ha.1.2.1, ha.1.2.2⟩, rfl⟩
    have hp2 : ∑ a ∈ (Gtilde.neighborFinset (some v)).filter (· = none), ωt s(some v, a) =
        if v = y then 2 else 0 := by
      by_cases hvy : v = y
      · subst hvy
        have hsing : (Gtilde.neighborFinset (some v)).filter (· = none) = {none} := by
          ext a; simp only [Finset.mem_filter, Gtilde.mem_neighborFinset, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
        rw [hsing, Finset.sum_singleton, Sym2.eq_swap, hωt_wy]; simp
      · have hempty : (Gtilde.neighborFinset (some v)).filter (· = none) = ∅ := by
          ext a; simp only [Finset.mem_filter, Gtilde.mem_neighborFinset, Finset.notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩; exact hvy h1
        simp [hempty, hvy]
    change _ = ∑ a ∈ Gtilde.neighborFinset (some v), ωt s(some v, a)
    rw [hsplit, Finset.sum_union hd, hp1, hp2]
  have hω₀_wt : ∀ v : V,
      wdeg G ω₀ v = wdeg Gtilde ωt (some v) + (if v = x then 4 else if v = q then 2 else 0) := by
    intro v
    have hsplit : G.neighborFinset v =
        ((G.neighborFinset v).filter (fun w => s(v, w) ≠ s(x, y) ∧ s(v, w) ≠ s(x, q))) ∪
        ((G.neighborFinset v).filter (fun w => ¬ (s(v, w) ≠ s(x, y) ∧ s(v, w) ≠ s(x, q)))) := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint ((G.neighborFinset v).filter (fun w => s(v, w) ≠ s(x, y) ∧ s(v, w) ≠ s(x, q)))
        ((G.neighborFinset v).filter (fun w => ¬ (s(v, w) ≠ s(x, y) ∧ s(v, w) ≠ s(x, q)))) :=
      Finset.disjoint_left.mpr fun w h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have h1 : ∑ w ∈ (G.neighborFinset v).filter (fun w => s(v, w) ≠ s(x, y) ∧ s(v, w) ≠ s(x, q)), ω₀ s(v, w) =
        ∑ w ∈ (G.neighborFinset v).filter (fun w => s(v, w) ≠ s(x, y) ∧ s(v, w) ≠ s(x, q)), ωt s(some v, some w) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hne := (Finset.mem_filter.mp hw).2
      simp [ω₀, hne.1, hne.2]
    have h2 : ∑ w ∈ (G.neighborFinset v).filter (fun w => ¬ (s(v, w) ≠ s(x, y) ∧ s(v, w) ≠ s(x, q))), ω₀ s(v, w) =
        if v = x then 4 else if v = y ∨ v = q then 2 else 0 := by
      by_cases hvx : v = x
      · subst hvx
        have hpair : (G.neighborFinset v).filter (fun w => ¬ (s(v, w) ≠ s(v, y) ∧ s(v, w) ≠ s(v, q))) = {y, q} := by
          ext w; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_and_or, not_not]
          constructor
          · rintro ⟨_, h | h⟩
            · rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩
              · exact Or.inl rfl
              · exact absurd h1 hxy.ne
            · rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩
              · exact Or.inr rfl
              · exact absurd h1.symm hqx
          · rintro (rfl | rfl)
            · exact ⟨hxy, Or.inl rfl⟩
            · exact ⟨hxq, Or.inr rfl⟩
        rw [hpair, Finset.sum_pair hqy.symm]; simp [ω₀]
      · by_cases hvy : v = y
        · subst hvy
          have hsing : (G.neighborFinset v).filter (fun w => ¬ (s(v, w) ≠ s(x, v) ∧ s(v, w) ≠ s(x, q))) = {x} := by
            ext w; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.mem_singleton, not_and_or, not_not]
            constructor
            · rintro ⟨_, h | h⟩
              · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, rfl⟩
                · exact absurd h1 hxy.ne.symm
                · rfl
              · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact absurd h1 hxy.ne.symm
                · exact absurd h1.symm hqy
            · rintro rfl; exact ⟨hxy.symm, Or.inl Sym2.eq_swap⟩
          rw [hsing, Finset.sum_singleton]; simp [ω₀, hvx, Sym2.eq_swap]
        · by_cases hvq : v = q
          · subst hvq
            have hsing : (G.neighborFinset v).filter (fun w => ¬ (s(v, w) ≠ s(x, y) ∧ s(v, w) ≠ s(x, v))) = {x} := by
              ext w; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.mem_singleton, not_and_or, not_not]
              constructor
              · rintro ⟨_, h | h⟩
                · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact absurd h1 hqx
                  · exact absurd h1 hqy
                · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, rfl⟩
                  · exact absurd h1 hqx
                  · rfl
              · rintro rfl; exact ⟨hxq.symm, Or.inr Sym2.eq_swap⟩
            rw [hsing, Finset.sum_singleton]; simp [ω₀, hvx, hvy, Sym2.eq_swap]
          · have hempty : (G.neighborFinset v).filter (fun w => ¬ (s(v, w) ≠ s(x, y) ∧ s(v, w) ≠ s(x, q))) = ∅ := by
              ext w; simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.notMem_empty, iff_false]
              rintro ⟨_, h⟩
              apply h; constructor <;> intro heq <;> rw [Sym2.eq_iff] at heq
              · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩; exacts [hvx h1, hvy h1]
              · rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩; exacts [hvx h1, hvq h1]
            rw [hempty]; simp [hvx, hvy, hvq]
    have hGt := hGtilde_some_eq v
    change ∑ w ∈ G.neighborFinset v, ω₀ s(v, w) = _
    rw [hsplit, Finset.sum_union hd, h1, h2]
    by_cases hvx : v = x
    · subst hvx; simp only [↓reduceIte, hxy.ne] at hGt ⊢; omega
    · by_cases hvy : v = y
      · subst hvy; simp only [hvx, ↓reduceIte, true_or, hqy.symm] at hGt ⊢; omega
      · by_cases hvq : v = q
        · subst hvq; simp only [hvx, hvy, ↓reduceIte, or_true] at hGt ⊢; omega
        · simp only [hvx, hvy, hvq, ↓reduceIte, or_self] at hGt ⊢; omega
  have hω₀_par : ∀ v : V, Even (wdeg G ω₀ v) ↔ v ∈ insert x R := fun v => by
    have hmem : (some v ∈ Rtilde) ↔ v ∈ insert x R := by
      simp [Rtilde]
    rw [← hmem, ← hωt_par (some v), hω₀_wt v]
    split_ifs
    · rw [Nat.even_add]; exact ⟨fun h => h.mpr ⟨2, rfl⟩, fun h => ⟨fun _ => ⟨2, rfl⟩, fun _ => h⟩⟩
    · rw [Nat.even_add]; exact ⟨fun h => h.mpr ⟨1, rfl⟩, fun h => ⟨fun _ => ⟨1, rfl⟩, fun _ => h⟩⟩
    · simp
  have hω₀_no_other : ∀ u v : V, G.Adj u v → s(u, v) ≠ s(x, q) → wdeg G ω₀ u ≠ wdeg G ω₀ v := by
    intro u v huv hne_xq heq
    by_cases huR : u ∈ insert x R <;> by_cases hvR : v ∈ insert x R
    · rcases Finset.mem_insert.mp huR with rfl | huR' <;> rcases Finset.mem_insert.mp hvR with rfl | hvR'
      · exact huv.ne rfl
      · have hm : v ∈ G.neighborFinset u ∩ R := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv, hvR'⟩
        rw [hx_red, Finset.mem_singleton] at hm; exact hne_xq (by rw [hm])
      · have hm : u ∈ G.neighborFinset v ∩ R := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, huR'⟩
        rw [hx_red, Finset.mem_singleton] at hm; exact hne_xq (by rw [hm, Sym2.eq_swap])
      · exact hRind huR' hvR' huv.ne huv
    · exact hvR ((hω₀_par v).mp (heq ▸ (hω₀_par u).mpr huR))
    · exact huR ((hω₀_par u).mp (heq.symm ▸ (hω₀_par v).mpr hvR))
    · have hux : u ≠ x := fun h => huR (Finset.mem_insert.mpr (Or.inl h))
      have hvx : v ≠ x := fun h => hvR (Finset.mem_insert.mpr (Or.inl h))
      have huq : u ≠ q := fun h => huR (Finset.mem_insert.mpr (Or.inr (h ▸ hqR)))
      have hvq : v ≠ q := fun h => hvR (Finset.mem_insert.mpr (Or.inr (h ▸ hqR)))
      have hne_xy : s(u, v) ≠ s(x, y) := fun h => by
        rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hux h1
        · exact hvx h2
      rw [hω₀_wt u, hω₀_wt v, if_neg hux, if_neg huq, if_neg hvx, if_neg hvq, add_zero, add_zero] at heq
      exact hωt_col (some u) (some v) ⟨huv, hne_xy, hne_xq⟩ heq
  by_cases hconf : wdeg G ω₀ x = wdeg G ω₀ q
  swap
  · refine ⟨ω₀, hω₀_bd, fun u v huv => ?_⟩
    by_cases hxq_e : s(u, v) = s(x, q)
    · rw [Sym2.eq_iff] at hxq_e; rcases hxq_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hconf
      · exact Ne.symm hconf
    · exact hω₀_no_other u v huv hxq_e
  -- Resolve the single conflict wdeg G ω₀ x = wdeg G ω₀ q on triangle {x, y, q}
  have hne_xy_yq : s(x, y) ≠ s(y, q) := fun h => by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exacts [hxy.ne h1, hqx h1.symm]
  have hne_xq_yq : s(x, q) ≠ s(y, q) := fun h => by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exacts [hxy.ne h1, hqx h1.symm]
  have hne_xy_xq : s(x, y) ≠ s(x, q) := fun h => by
    rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨_, h2⟩; exacts [hqy h2.symm, hxy.ne h2.symm]
  let μ : ℕ := ω₀ s(y, q)
  have hμ_bd : 1 ≤ μ ∧ μ ≤ 3 := Finset.mem_Icc.mp (hω₀_bd s(y, q) (G.mem_edgeSet.mpr hyq))
  let a : ℕ := if μ = 2 then 1 else μ
  let b : ℕ := if μ = 2 then 3 else 2
  have hab_bd : 1 ≤ a ∧ a ≤ 3 ∧ 1 ≤ b ∧ b ≤ 3 ∧ a + b = 2 + μ ∧ a ≠ 2 := by
    dsimp only [a, b]; split_ifs <;> omega
  let ω : Sym2 V → ℕ := fun e =>
    if e = s(x, y) ∨ e = s(x, q) then a else if e = s(y, q) then b else ω₀ e
  have hω_bd : IsWeighting G 3 ω := by
    intro e he; dsimp only [ω]; split_ifs
    · rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc]; omega
    · exact hω₀_bd e he
  have hω_same : ∀ v : V, v ≠ x → wdeg G ω v = wdeg G ω₀ v := by
    intro v hvx
    by_cases hvy : v = y
    · subst hvy
      have hx_in : x ∈ G.neighborFinset v := (G.mem_neighborFinset v x).mpr hxy.symm
      have hq_in : q ∈ (G.neighborFinset v).erase x :=
        Finset.mem_erase.mpr ⟨hqx, (G.mem_neighborFinset v q).mpr hyq⟩
      unfold wdeg
      rw [← Finset.add_sum_erase _ _ hx_in, ← Finset.add_sum_erase _ _ hq_in,
        ← Finset.add_sum_erase _ _ hx_in, ← Finset.add_sum_erase _ _ hq_in]
      have hrest : ∑ w ∈ ((G.neighborFinset v).erase x).erase q, ω s(v, w) =
          ∑ w ∈ ((G.neighborFinset v).erase x).erase q, ω₀ s(v, w) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have hwq : w ≠ q := (Finset.mem_erase.mp hw).1
        have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
        have h1 : s(v, w) ≠ s(x, v) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨_, h'⟩; exacts [hxy.ne h'.symm, hwx h']
        have h2 : s(v, w) ≠ s(x, q) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩; exacts [hxy.ne h'.symm, hqy h'.symm]
        have h3 : s(v, w) ≠ s(v, q) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨_, h'⟩ | ⟨h', _⟩; exacts [hwq h', hqy h'.symm]
        simp [ω, h1, h2, h3]
      have hwx1 : ω s(v, x) = a := by simp [ω, Sym2.eq_swap]
      have hwx0 : ω₀ s(v, x) = 2 := by simp [ω₀, Sym2.eq_swap]
      have hwq1 : ω s(v, q) = b := by simp [ω, hne_xy_yq.symm, hne_xq_yq.symm]
      rw [hrest, hwx1, hwx0, hwq1]; change a + (b + _) = 2 + (μ + _); omega
    · by_cases hvq : v = q
      · subst hvq
        have hx_in : x ∈ G.neighborFinset v := (G.mem_neighborFinset v x).mpr hxq.symm
        have hy_in : y ∈ (G.neighborFinset v).erase x :=
          Finset.mem_erase.mpr ⟨hxy.ne.symm, (G.mem_neighborFinset v y).mpr hyq.symm⟩
        unfold wdeg
        rw [← Finset.add_sum_erase _ _ hx_in, ← Finset.add_sum_erase _ _ hy_in,
          ← Finset.add_sum_erase _ _ hx_in, ← Finset.add_sum_erase _ _ hy_in]
        have hrest : ∑ w ∈ ((G.neighborFinset v).erase x).erase y, ω s(v, w) =
            ∑ w ∈ ((G.neighborFinset v).erase x).erase y, ω₀ s(v, w) := by
          refine Finset.sum_congr rfl fun w hw => ?_
          have hwy : w ≠ y := (Finset.mem_erase.mp hw).1
          have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
          have h1 : s(v, w) ≠ s(x, y) := fun h => by
            rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩; exacts [hqx h', hqy h']
          have h2 : s(v, w) ≠ s(x, v) := fun h => by
            rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨_, h'⟩; exacts [hqx h', hwx h']
          have h3 : s(v, w) ≠ s(y, v) := fun h => by
            rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨_, h'⟩; exacts [hqy h', hwy h']
          simp [ω, h1, h2, h3]
        have hwx1 : ω s(v, x) = a := by simp [ω, Sym2.eq_swap]
        have hwx0 : ω₀ s(v, x) = 2 := by simp [ω₀, Sym2.eq_swap]
        have hwy1 : ω s(v, y) = b := by
          rw [Sym2.eq_swap]; simp [ω, hne_xy_yq.symm, hne_xq_yq.symm]
        have hwy0 : ω₀ s(v, y) = μ := by rw [Sym2.eq_swap]
        rw [hrest, hwx1, hwx0, hwy1, hwy0]; omega
      · unfold wdeg; refine Finset.sum_congr rfl fun w _ => ?_
        have h1 : s(v, w) ≠ s(x, y) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩; exacts [hvx h', hvy h']
        have h2 : s(v, w) ≠ s(x, q) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩; exacts [hvx h', hvq h']
        have h3 : s(v, w) ≠ s(y, q) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩; exacts [hvy h', hvq h']
        simp [ω, h1, h2, h3]
  have hω_x : wdeg G ω x + 4 = wdeg G ω₀ x + 2 * a := by
    have hy_in : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
    have hq_in : q ∈ (G.neighborFinset x).erase y :=
      Finset.mem_erase.mpr ⟨hqy, (G.mem_neighborFinset x q).mpr hxq⟩
    unfold wdeg
    rw [← Finset.add_sum_erase _ _ hy_in, ← Finset.add_sum_erase _ _ hq_in,
      ← Finset.add_sum_erase _ _ hy_in, ← Finset.add_sum_erase _ _ hq_in]
    have hrest : ∑ w ∈ ((G.neighborFinset x).erase y).erase q, ω s(x, w) =
        ∑ w ∈ ((G.neighborFinset x).erase y).erase q, ω₀ s(x, w) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwq : w ≠ q := (Finset.mem_erase.mp hw).1
      have hwy : w ≠ y := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
      have h1 : s(x, w) ≠ s(x, y) := fun h => by
        rw [Sym2.eq_iff] at h; rcases h with ⟨_, h'⟩ | ⟨h', _⟩; exacts [hwy h', hxy.ne h']
      have h2 : s(x, w) ≠ s(x, q) := fun h => by
        rw [Sym2.eq_iff] at h; rcases h with ⟨_, h'⟩ | ⟨h', _⟩; exacts [hwq h', hqx h'.symm]
      have h3 : s(x, w) ≠ s(y, q) := fun h => by
        rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩; exacts [hxy.ne h', hqx h'.symm]
      simp [ω, h1, h2, h3]
    have hwy1 : ω s(x, y) = a := by simp [ω]
    have hwy0 : ω₀ s(x, y) = 2 := by simp [ω₀]
    have hwq1 : ω s(x, q) = a := by simp [ω]
    have hwq0 : ω₀ s(x, q) = 2 := by simp [ω₀]
    rw [hrest, hwy1, hwy0, hwq1, hwq0]; omega
  have hx_ev : Even (wdeg G ω x) := by
    obtain ⟨k, hk⟩ := (hω₀_par x).mpr (Finset.mem_insert_self x R)
    rw [Nat.even_iff]; omega
  have hxq_ne : wdeg G ω x ≠ wdeg G ω q := by rw [hω_same q hqx, ← hconf]; omega
  have hx_ne_adj : ∀ w : V, G.Adj x w → wdeg G ω x ≠ wdeg G ω w := fun w hxw heq => by
    by_cases hwR : w ∈ R
    · have hwq : w = q := by
        have hm : w ∈ G.neighborFinset x ∩ R := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x w).mpr hxw, hwR⟩
        rw [hx_red, Finset.mem_singleton] at hm; exact hm
      exact hxq_ne (hwq ▸ heq)
    · have hwo : Odd (wdeg G ω w) := by
        rw [hω_same w hxw.ne.symm]
        exact Nat.not_even_iff_odd.mp fun hev => by
          rcases Finset.mem_insert.mp ((hω₀_par w).mp hev) with rfl | h
          · exact hxw.ne rfl
          · exact hwR h
      exact (Nat.not_even_iff_odd.mpr hwo) (heq ▸ hx_ev)
  refine ⟨ω, hω_bd, fun u v huv heq => ?_⟩
  by_cases hux : u = x
  · subst hux; exact hx_ne_adj v huv heq
  · by_cases hvx : v = x
    · subst hvx; exact hx_ne_adj u huv.symm heq.symm
    · have hne_xq : s(u, v) ≠ s(x, q) := fun h => by
        rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exacts [hux h1, hvx h2]
      rw [hω_same u hux, hω_same v hvx] at heq
      exact hω₀_no_other u v huv hne_xq heq

end OneTwoThreePortOddBlue

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
    (R B : Finset V) (hdisj : Disjoint R B) (hunion : R ∪ B = ({x, y}ᶜ : Finset V))
    (hRindep : G.IsIndepSet (R : Set V))
    (hconn : ((G.between (R : Set V) (B : Set V)).induce ((R ∪ B : Finset V) : Set V)).Connected)
    (hBodd : Odd #B) {z_x z_y : V}
    (hzx : z_x ∈ G.neighborFinset x ∩ B)
    (hzy : z_y ∈ G.neighborFinset y \ {x})
    (p : (G.between (R : Set V) (B : Set V)).Walk z_x z_y)
    (hp : p.IsPath)
    (havoid : ∀ i, 0 < i → i < p.length → ¬ G.Adj x (p.getVert i) ∧ ¬ G.Adj y (p.getVert i)) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω := by
  classical
  have hzx_adj : G.Adj x z_x := (G.mem_neighborFinset x z_x).mp (Finset.mem_inter.mp hzx).1
  have hzxB : z_x ∈ B := (Finset.mem_inter.mp hzx).2
  have hzy_adj : G.Adj y z_y := (G.mem_neighborFinset y z_y).mp (Finset.mem_sdiff.mp hzy).1
  have hzy_nex : z_y ≠ x := by simpa using (Finset.mem_sdiff.mp hzy).2
  have hpair_comm : ({y, x} : Finset V) = ({x, y} : Finset V) := Finset.pair_comm y x
  by_cases hxR0 : #(G.neighborFinset x ∩ R) = 0
  · exact OneTwoThreePortOddBlue.insert_red_blue_case G hxy hdisj hunion hRindep hconn hBodd
      (Finset.card_eq_zero.mp hxR0) (Or.inl ⟨z_x, hzxB, hzx_adj⟩)
  · have hxR_pos : 0 < #(G.neighborFinset x ∩ R) := Nat.pos_of_ne_zero hxR0
    by_cases hyR0 : #(G.neighborFinset y ∩ R) = 0
    · obtain ⟨q, hq⟩ := Finset.card_pos.mp hxR_pos
      rw [Finset.mem_inter, G.mem_neighborFinset] at hq
      exact OneTwoThreePortOddBlue.insert_red_blue_case G hxy.symm hdisj (hpair_comm ▸ hunion)
        hRindep hconn hBodd (Finset.card_eq_zero.mp hyR0) (Or.inr ⟨q, hq.2, hq.1⟩)
    · have hyR_pos : 0 < #(G.neighborFinset y ∩ R) := Nat.pos_of_ne_zero hyR0
      by_cases hxR2 : 2 ≤ #(G.neighborFinset x ∩ R)
      · obtain ⟨q, hq⟩ := Finset.card_pos.mp hyR_pos
        obtain ⟨hRB', hconn_x⟩ := OneTwoThreePortOddBlue.insert_blue_goodPartition G hxy.ne
          hdisj hunion hRindep hconn hBodd hq
        exact OneTwoThree.Weighting.lemma_8 G x hconn_x R (insert y B) hRB' hxR2
          (Or.inr (Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, Finset.mem_insert_self y B⟩⟩))
      · by_cases hyR2 : 2 ≤ #(G.neighborFinset y ∩ R)
        · obtain ⟨q, hq⟩ := Finset.card_pos.mp hxR_pos
          obtain ⟨hRB', hconn_y⟩ := OneTwoThreePortOddBlue.insert_blue_goodPartition G hxy.ne.symm
            hdisj (hpair_comm ▸ hunion) hRindep hconn hBodd hq
          exact OneTwoThree.Weighting.lemma_8 G y hconn_y R (insert x B) hRB' hyR2
            (Or.inr (Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y x).mpr hxy.symm, Finset.mem_insert_self x B⟩⟩))
        · have hxR1 : #(G.neighborFinset x ∩ R) = 1 := by omega
          have hyR1 : #(G.neighborFinset y ∩ R) = 1 := by omega
          obtain ⟨zx', hzx'_eq⟩ := Finset.card_eq_one.mp hxR1
          obtain ⟨zy', hzy'_eq⟩ := Finset.card_eq_one.mp hyR1
          have hzx'_mem : zx' ∈ G.neighborFinset x ∩ R := by rw [hzx'_eq]; simp
          have hzy'_mem : zy' ∈ G.neighborFinset y ∩ R := by rw [hzy'_eq]; simp
          have hzx'_adj : G.Adj x zx' := (G.mem_neighborFinset x zx').mp (Finset.mem_inter.mp hzx'_mem).1
          have hzx'R : zx' ∈ R := (Finset.mem_inter.mp hzx'_mem).2
          have hzy'_adj : G.Adj y zy' := (G.mem_neighborFinset y zy').mp (Finset.mem_inter.mp hzy'_mem).1
          have hzy'R : zy' ∈ R := (Finset.mem_inter.mp hzy'_mem).2
          by_cases hsame : zx' = zy'
          · exact OneTwoThreePortOddBlue.common_red_neighbor_case G hxy hdisj hunion hRindep
              hconn hBodd hzx hzx'_adj (hsame ▸ hzy'_adj) hzx'R hzx'_eq
          · have hzx'_not_p : zx' ∉ p.support := by
              intro hmem
              obtain ⟨i, hi, hi_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
              by_cases hi0 : i = 0
              · subst hi0; rw [SimpleGraph.Walk.getVert_zero] at hi
                exact Finset.disjoint_left.mp hdisj hzx'R (hi ▸ hzxB)
              · by_cases hiL : i = p.length
                · subst hiL; rw [SimpleGraph.Walk.getVert_length] at hi
                  have hm : z_y ∈ G.neighborFinset y ∩ R :=
                    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z_y).mpr hzy_adj, hi ▸ hzx'R⟩
                  rw [hzy'_eq, Finset.mem_singleton] at hm
                  exact hsame (hi.symm.trans hm)
                · exact (havoid i (by omega) (by omega)).1 (hi ▸ hzx'_adj)
            by_cases hzyR : z_y ∈ R
            · exact OneTwoThreePortOddBlue.rearranging_extend G hxy hdisj hunion hRindep hconn
                hBodd hzx'R hzx'_eq hzx (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z_y).mpr hzy_adj, hzyR⟩)
                p hp hzx'_not_p
            · have hzyB : z_y ∈ B := by
                have hmem : z_y ∈ R ∪ B := by rw [hunion]; simp [hzy_nex, hzy_adj.ne.symm]
                exact (Finset.mem_union.mp hmem).resolve_left hzyR
              -- Lift p into H = (G.between R B).induce (R ∪ B) and apply 4-point path avoidance
              have hp_in_RB : ∀ v ∈ p.support, v ∈ ((R ∪ B : Finset V) : Set V) := by
                have hstep : ∀ {u w : V}, (G.between (R : Set V) (B : Set V)).Adj u w →
                    u ∈ ((R ∪ B : Finset V) : Set V) ∧ w ∈ ((R ∪ B : Finset V) : Set V) := by
                  intro u w huw
                  rcases huw.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact ⟨Finset.mem_coe.mpr (Finset.mem_union_left B (Finset.mem_coe.mp h1)),
                      Finset.mem_coe.mpr (Finset.mem_union_right R (Finset.mem_coe.mp h2))⟩
                  · exact ⟨Finset.mem_coe.mpr (Finset.mem_union_right R (Finset.mem_coe.mp h1)),
                      Finset.mem_coe.mpr (Finset.mem_union_left B (Finset.mem_coe.mp h2))⟩
                have hgen : ∀ {u w : V} (q : (G.between (R : Set V) (B : Set V)).Walk u w),
                    w ∈ ((R ∪ B : Finset V) : Set V) → ∀ v ∈ q.support, v ∈ ((R ∪ B : Finset V) : Set V) := by
                  intro u w q hw
                  induction q with
                  | nil => intro v hv; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv; exact hv ▸ hw
                  | @cons a b c hab q' ih =>
                    intro v hv; rcases List.mem_cons.mp hv with rfl | ht
                    · exact (hstep hab).1
                    · exact ih hw v ht
                exact hgen p (Finset.mem_coe.mpr (Finset.mem_union_right R hzyB))
              let pH := p.induce ((R ∪ B : Finset V) : Set V) hp_in_RB
              have hpH_map : pH.support.map Subtype.val = p.support := by
                dsimp only [pH]; rw [SimpleGraph.Walk.support_induce]; exact List.unattach_attachWith
              have hpH_path : pH.IsPath := by
                rw [SimpleGraph.Walk.isPath_def]
                exact List.Nodup.of_map Subtype.val (hpH_map ▸ hp.support_nodup)
              let aH : ↥((R ∪ B : Finset V) : Set V) := ⟨z_x, Finset.mem_coe.mpr (Finset.mem_union_right R hzxB)⟩
              let bH : ↥((R ∪ B : Finset V) : Set V) := ⟨z_y, Finset.mem_coe.mpr (Finset.mem_union_right R hzyB)⟩
              let cH : ↥((R ∪ B : Finset V) : Set V) := ⟨zx', Finset.mem_coe.mpr (Finset.mem_union_left B hzx'R)⟩
              let dH : ↥((R ∪ B : Finset V) : Set V) := ⟨zy', Finset.mem_coe.mpr (Finset.mem_union_left B hzy'R)⟩
              have hcH_not : cH ∉ pH.support := fun hm =>
                hzx'_not_p (hpH_map ▸ List.mem_map.mpr ⟨cH, hm, rfl⟩)
              have hcd : cH ≠ dH := fun h => hsame (congr_arg Subtype.val h)
              rcases OneTwoThreePortOddBlue.four_point_path_avoid hconn hcd pH hpH_path hcH_not with
                ⟨qH, hqH_path, hdH_not⟩ | ⟨qH, hqH_path, hcH_not'⟩
              · let q : (G.between (R : Set V) (B : Set V)).Walk z_y zx' :=
                  qH.map (SimpleGraph.Embedding.induce _).toHom
                have hq_supp : q.support = qH.support.map Subtype.val := SimpleGraph.Walk.support_map _ qH
                have hq_path : q.IsPath := by
                  rw [SimpleGraph.Walk.isPath_def, hq_supp]; exact hqH_path.support_nodup.map Subtype.val_injective
                have hzy'_not : zy' ∉ q.support := by
                  rw [hq_supp, List.mem_map]; rintro ⟨w, hw, hweq⟩
                  exact hdH_not ((Subtype.ext hweq : w = dH) ▸ hw)
                exact OneTwoThreePortOddBlue.rearranging_extend G hxy.symm hdisj (hpair_comm ▸ hunion)
                  hRindep hconn hBodd hzy'R hzy'_eq
                  (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y z_y).mpr hzy_adj, hzyB⟩)
                  hzx'_mem q hq_path hzy'_not
              · let q : (G.between (R : Set V) (B : Set V)).Walk z_x zy' :=
                  qH.map (SimpleGraph.Embedding.induce _).toHom
                have hq_supp : q.support = qH.support.map Subtype.val := SimpleGraph.Walk.support_map _ qH
                have hq_path : q.IsPath := by
                  rw [SimpleGraph.Walk.isPath_def, hq_supp]; exact hqH_path.support_nodup.map Subtype.val_injective
                have hzx'_not : zx' ∉ q.support := by
                  rw [hq_supp, List.mem_map]; rintro ⟨w, hw, hweq⟩
                  exact hcH_not' ((Subtype.ext hweq : w = cH) ▸ hw)
                exact OneTwoThreePortOddBlue.rearranging_extend G hxy hdisj hunion
                  hRindep hconn hBodd hzx'R hzx'_eq hzx hzy'_mem q hq_path hzx'_not
