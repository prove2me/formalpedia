-- Prove2me | solution 1 for SPGT.S58.crst_8_6_claim1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:51:42.298159+00:00
-- url     : https://prove2.me/submissions/edd9494a-8f02-4136-a478-2edbe0dc466d

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Theorems.hex_05.hex_f5.Thm_SPGT_S58_crst_6_1c
import Theorems.hex_8a.hex_5f.Thm_SPGT_S58_crst_7_5
import Theorems.hex_97.hex_b4.Thm_SPGT_S58_crst_5_3
import Theorems.hex_96.hex_68.Thm_SPGT_S58_enlargement_edge_lt
import Theorems.hex_33.hex_b8.Thm_SPGT_S58_crst_8_3
import Theorems.hex_3a.hex_80.Thm_SPGT_S58_crst_8_5
import Theorems.hex_97.hex_83.Thm_SPGT_S58_choice_is_appearance
import Theorems.hex_4b.hex_3a.Thm_SPGT_Tools_lemma_4_2
import Theorems.hex_d0.hex_fd.Thm_SPGT_Tools_bsp_compl
import Theorems.hex_0f.hex_84.Thm_SPGT_Tools_isBerge_compl
import Theorems.hex_36.hex_05.Thm_SPGT_Tools_isInducedPath_reverse
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
namespace S86a
section comp
variable {V : Type*} {G : SimpleGraph V}
theorem reach_inv {S P : Set V} (hP : ∀ b ∈ P, ∀ c ∈ S, G.Adj b c → c ∈ P) {p z : V}
    (hp : p ∈ S) (hz : z ∈ S) (hpP : p ∈ P)
    (h : (G.induce S).Reachable ⟨p, hp⟩ ⟨z, hz⟩) : z ∈ P := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have key : ∀ w : S, Relation.ReflTransGen (G.induce S).Adj ⟨p, hp⟩ w → w.1 ∈ P := by
    intro w hw
    induction hw with
    | refl => exact hpP
    | tail _ hbc ih => exact hP _ ih _ (Subtype.prop _) hbc
  exact key _ h
theorem reach_of_adj {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (h : G.Adj u v) :
    (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h)
def RSet (G : SimpleGraph V) (X : Set V) (x : V) : Set V :=
  {z | ∃ (hx : x ∈ X) (hz : z ∈ X), (G.induce X).Reachable ⟨x, hx⟩ ⟨z, hz⟩}
theorem rset_sub {X : Set V} {x : V} : RSet G X x ⊆ X := fun _ ⟨_, hz, _⟩ => hz
theorem self_mem_rset {X : Set V} {x : V} (hx : x ∈ X) : x ∈ RSet G X x :=
  ⟨hx, hx, SimpleGraph.Reachable.refl _⟩
theorem rset_adj {X : Set V} {x z c : V} (hz : z ∈ RSet G X x) (hc : c ∈ X) (h : G.Adj z c) :
    c ∈ RSet G X x := by
  obtain ⟨hx, hzX, hr⟩ := hz
  exact ⟨hx, hc, hr.trans (reach_of_adj hzX hc h)⟩
theorem rset_reach {X : Set V} {x : V} (hx : x ∈ X) {z : V} (hz : z ∈ RSet G X x) :
    (G.induce (RSet G X x)).Reachable ⟨x, self_mem_rset hx⟩ ⟨z, hz⟩ := by
  obtain ⟨-, hzX, hr⟩ := hz
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ w : X, Relation.ReflTransGen (G.induce X).Adj ⟨x, hx⟩ w →
      ∃ hw : w.1 ∈ RSet G X x,
        (G.induce (RSet G X x)).Reachable ⟨x, self_mem_rset hx⟩ ⟨w.1, hw⟩ := by
    intro w hw
    induction hw with
    | refl => exact ⟨self_mem_rset hx, SimpleGraph.Reachable.refl _⟩
    | @tail b c hab hbc ih =>
      obtain ⟨hb, hrb⟩ := ih
      have hc : c.1 ∈ RSet G X x :=
        ⟨hx, c.2, (SimpleGraph.reachable_iff_reflTransGen _ _).2 (hab.tail hbc)⟩
      exact ⟨hc, hrb.trans (reach_of_adj hb hc hbc)⟩
  obtain ⟨_, h⟩ := key ⟨z, hzX⟩ hr
  exact h
theorem rset_conn {X : Set V} {x : V} (hx : x ∈ X) : IsConnectedSet G (RSet G X x) := by
  intro u hu v hv
  exact (rset_reach hx hu).symm.trans (rset_reach hx hv)
theorem not_conn_split {S P Q : Set V} (hS : S = P ∪ Q) (hPQ : Disjoint P Q)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hno : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) :
    ¬ IsConnectedSet G S := by
  intro hc
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  have hpS : p ∈ S := hS ▸ Or.inl hp
  have hqS : q ∈ S := hS ▸ Or.inr hq
  have := reach_inv (P := P) (fun b hb c hc' hbc => by
      rw [hS] at hc'
      rcases hc' with h | h
      · exact h
      · exact absurd hbc (hno b hb c h)) hpS hqS hp (hc p hpS q hqS)
  exact Set.disjoint_left.1 hPQ this hq
theorem reach_first {S : Set V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (h : (G.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩) : ∃ z ∈ S, G.Adj a z := by
  by_contra hno
  push Not at hno
  have := reach_inv (P := {a}) (fun x hx c hc hxc => by
    rw [Set.mem_singleton_iff] at hx; subst hx; exact absurd hxc (hno c hc)) ha hb rfl h
  exact hab (Set.mem_singleton_iff.1 this).symm
end comp
section fin
variable {W : Type*} [Fintype W]
theorem exists_not_mem [DecidableEq W] (s : Finset W) (h : s.card < Fintype.card W) : ∃ x, x ∉ s := by
  by_contra hc
  push Not at hc
  have := Finset.card_le_card (fun x _ => hc x : (Finset.univ : Finset W) ⊆ s)
  simp at this; omega
theorem three_nbrs [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J) (w : W) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ J.Adj w a ∧ J.Adj w b ∧ J.Adj w c := by
  classical
  by_contra hno
  set Nw : Finset W := Finset.univ.filter (fun x => J.Adj w x) with hNw
  have hc : Nw.card ≤ 2 := by
    by_contra h2
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 (show 2 < Nw.card by omega)
    rw [hNw, Finset.mem_filter] at ha hb hc
    exact hno ⟨a, b, c, hab, hac, hbc, ha.2, hb.2, hc.2⟩
  have hconn := hJ.2 Nw hc
  have hwT : w ∈ ((↑Nw : Set W)ᶜ) := by simp [hNw]
  obtain ⟨x, hx⟩ := exists_not_mem (insert w Nw)
    (lt_of_le_of_lt (Finset.card_insert_le _ _) (by have := hJ.1; omega))
  rw [Finset.mem_insert, not_or] at hx
  have hxT : x ∈ ((↑Nw : Set W)ᶜ) := by simpa using hx.2
  obtain ⟨z, hz, hwz⟩ := reach_first hwT hxT (Ne.symm hx.1) (hconn.preconnected ⟨w, hwT⟩ ⟨x, hxT⟩)
  apply hz
  simp [hNw, hwz]
theorem exists_outside [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J) (b1 b2 : W) :
    ∃ d d', d ≠ d' ∧ d ≠ b1 ∧ d ≠ b2 ∧ d' ≠ b1 ∧ d' ≠ b2 := by
  have h4 := hJ.1
  obtain ⟨d, hd⟩ := exists_not_mem ({b1, b2} : Finset W)
    (lt_of_le_of_lt (Finset.card_le_two) (by omega))
  obtain ⟨d', hd'⟩ := exists_not_mem ({b1, b2, d} : Finset W)
    (lt_of_le_of_lt (Finset.card_le_three) (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd hd'
  exact ⟨d, d', fun h => hd'.2.2 h.symm, hd.1, hd.2, hd'.1, hd'.2.1⟩
theorem edge_avoid [DecidableEq W] {J : SimpleGraph W} (hJ : IsThreeConn J) (b1 b2 : W) :
    ∃ d1 d2, J.Adj d1 d2 ∧ d1 ≠ b1 ∧ d1 ≠ b2 ∧ d2 ≠ b1 ∧ d2 ≠ b2 := by
  obtain ⟨d, d', hdd, h1, h2, h3, h4⟩ := exists_outside hJ b1 b2
  have hconn := hJ.2 {b1, b2} Finset.card_le_two
  have hd : d ∈ ((↑({b1, b2} : Finset W) : Set W)ᶜ) := by simp [h1, h2]
  have hd' : d' ∈ ((↑({b1, b2} : Finset W) : Set W)ᶜ) := by simp [h3, h4]
  obtain ⟨z, hz, hdz⟩ := reach_first hd hd' hdd (hconn.preconnected ⟨d, hd⟩ ⟨d', hd'⟩)
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at hz
  exact ⟨d, z, hdz, h1, h2, hz.1, hz.2⟩
theorem card_of_K4 {J : SimpleGraph W} (h : IsK4Graph J) : Fintype.card W = 4 := by
  obtain ⟨e⟩ := h; simpa using Fintype.card_congr e.toEquiv
theorem card_of_K33 {J : SimpleGraph W} (h : IsK33Graph J) : Fintype.card W = 6 := by
  obtain ⟨e⟩ := h; simpa using Fintype.card_congr e.toEquiv
end fin
theorem ncard_iso {W W' : Type*} [Fintype W] [Fintype W'] (G : SimpleGraph W)
    (H : SimpleGraph W') (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  classical
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← SimpleGraph.coe_edgeFinset,
    Set.ncard_coe_finset]
  exact e.card_edgeFinset_eq
theorem K33_edges : K33.edgeSet.ncard = 9 := by
  let _ : DecidableRel K33.Adj := fun a b =>
    decidable_of_iff ((a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft))
      (by simp [completeBipartiteGraph])
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; decide
theorem K4_edges : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]; decide
theorem K4nd_of_enl {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {J : SimpleGraph W} {G' : SimpleGraph V} (hK : IsK33Graph J)
    (h : EnlargementAppears J G') : AppearsK4Nondegenerate G' := by
  obtain ⟨m, J', R', hE, hA⟩ := h
  have hlt := SPGT.S58.enlargement_edge_lt J J' hE
  obtain ⟨e⟩ := hK
  rw [ncard_iso _ _ e, K33_edges] at hlt
  rcases SPGT.S58.crst_5_3 J' hE.1 G' R' hA with h1 | h1 | h1
  · obtain ⟨⟨e'⟩, -⟩ := h1; rw [ncard_iso _ _ e', K33_edges] at hlt; omega
  · obtain ⟨e'⟩ := h1; rw [ncard_iso _ _ e', K4_edges] at hlt; omega
  · exact h1
end S86a
namespace S86a
section strip
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {S : W → W → Set V}
  {N : W → Set V}
theorem ss_disj (hS : IsStripSystem J G S N) {u v w x : W} (h1 : J.Adj u v) (h2 : J.Adj w x)
    (hne : s(u, v) ≠ s(w, x)) {z : V} (hz1 : z ∈ S u v) (hz2 : z ∈ S w x) : False :=
  Set.disjoint_left.1 (hS.2.1 u v w x h1 h2 hne) hz1 hz2
theorem ss_eq_of_mem (hS : IsStripSystem J G S N) {u v w x : W} (h1 : J.Adj u v)
    (h2 : J.Adj w x) {z : V} (hz1 : z ∈ S u v) (hz2 : z ∈ S w x) : s(u, v) = s(w, x) := by
  by_contra h; exact ss_disj hS h1 h2 h hz1 hz2
theorem S_eq_of_sym2 (hS : IsStripSystem J G S N) {p q b1 b2 : W} (hpq : J.Adj p q)
    (h : s(p, q) = s(b1, b2)) : S p q = S b1 b2 := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact hS.1 p q hpq
theorem N_sub (hS : IsStripSystem J G S N) {u : W} {z : V} (hz : z ∈ N u) :
    ∃ v, J.Adj u v ∧ z ∈ S u v := hS.2.2.1 u z hz
theorem N_S_end (hS : IsStripSystem J G S N) {u v x : W} {z : V} (huv : J.Adj u v)
    (hzN : z ∈ N x) (hzS : z ∈ S u v) : x = u ∨ x = v := by
  obtain ⟨y, hxy, hzy⟩ := N_sub hS hzN
  rcases Sym2.eq_iff.1 (ss_eq_of_mem hS hxy huv hzy hzS) with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h
theorem adj_common_N (hS : IsStripSystem J G S N) {b1 b2 p q : W} {u v : V}
    (hb : J.Adj b1 b2) (hpq : J.Adj p q) (hne : s(b1, b2) ≠ s(p, q)) (hu : u ∈ S b1 b2)
    (hv : v ∈ S p q) (ha : G.Adj u v) : ∃ w, u ∈ N w ∧ v ∈ N w := by
  have h5 := hS.2.2.2.2.1
  have h6 := hS.2.2.2.2.2.1
  by_cases e1 : b1 = p
  · subst e1
    have hq : b2 ≠ q := fun h => hne (h ▸ rfl)
    exact ⟨b1, (h6 b1 b2 q hb hpq hq u hu v hv).1 ha⟩
  by_cases e2 : b1 = q
  · subst e2
    have hp : b2 ≠ p := fun h => hne (by rw [h, Sym2.eq_swap])
    have hv' : v ∈ S b1 p := by rw [← hS.1 p b1 hpq]; exact hv
    exact ⟨b1, (h6 b1 b2 p hb hpq.symm hp u hu v hv').1 ha⟩
  have hu' : u ∈ S b2 b1 := by rw [← hS.1 b1 b2 hb]; exact hu
  by_cases e3 : b2 = p
  · subst e3
    exact ⟨b2, (h6 b2 b1 q hb.symm hpq e2 u hu' v hv).1 ha⟩
  by_cases e4 : b2 = q
  · subst e4
    have hv' : v ∈ S b2 p := by rw [← hS.1 p b2 hpq]; exact hv
    exact ⟨b2, (h6 b2 b1 p hb.symm hpq.symm e1 u hu' v hv').1 ha⟩
  exact absurd ha (h5 b1 b2 p q hb hpq e1 e2 (fun h => e3 h) (fun h => e4 h) u hu v hv)
theorem rung_head {u v : W} {r : List V} (h : IsRung G S N u v r) :
    ∃ a, r.head? = some a ∧ a ∈ r ∧ a ∈ N u ∧ a ∈ S u v := by
  cases r with
  | nil => exact absurd rfl h.1.1
  | cons a t =>
    have ha : a ∈ a :: t := List.mem_cons_self
    exact ⟨a, rfl, ha, (h.2.2.1 a ha).2 rfl, h.2.1 a ha⟩
theorem len_one_of_head_last {l : List V} (hnd : l.Nodup) {z : V} (h1 : l.head? = some z)
    (h2 : l.getLast? = some z) : l.length = 1 := by
  cases l with
  | nil => simp at h1
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b t' =>
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      rw [List.getLast?_eq_getLast_of_ne_nil (by simp), Option.some.injEq] at h2
      have hm : (a :: b :: t').getLast (by simp) ∈ b :: t' := by
        rw [List.getLast_cons (by simp)]; exact List.getLast_mem _
      rw [h2] at hm
      exact absurd hm (List.nodup_cons.1 hnd).1
end strip
section rung
variable {W V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph W} {G : SimpleGraph V}
  {S : W → W → Set V} {N : W → Set V}
theorem rung_reverse (hS : IsStripSystem J G S N) {u v : W} (huv : J.Adj u v) {r : List V}
    (h : IsRung G S N u v r) : IsRung G S N v u r.reverse := by
  refine ⟨(Tools.isInducedPath_reverse G r).2 h.1, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  · rw [← hS.1 u v huv]; exact h.2.1 z (List.mem_reverse.1 hz)
  · rw [List.head?_reverse]; exact h.2.2.2 z (List.mem_reverse.1 hz)
  · rw [List.getLast?_reverse]; exact h.2.2.1 z (List.mem_reverse.1 hz)
variable [DecidableEq W]
def upd (R : W → W → List V) (u v : W) (r : List V) : W → W → List V :=
  fun p q => if p = u ∧ q = v then r else if p = v ∧ q = u then r.reverse else R p q
theorem upd_uv (R : W → W → List V) (u v : W) (r : List V) : upd R u v r u v = r := by
  simp [upd]
theorem upd_vu (R : W → W → List V) {u v : W} (r : List V) (hne : u ≠ v) :
    upd R u v r v u = r.reverse := by
  unfold upd
  rw [if_neg (fun h => hne h.2), if_pos ⟨rfl, rfl⟩]
theorem upd_other (R : W → W → List V) {u v p q : W} (r : List V) (h1 : ¬ (p = u ∧ q = v))
    (h2 : ¬ (p = v ∧ q = u)) : upd R u v r p q = R p q := by
  unfold upd; rw [if_neg h1, if_neg h2]
theorem upd_choice (hS : IsStripSystem J G S N) {R : W → W → List V}
    (hR : IsChoiceOfRungs J G S N R) {u v : W} (huv : J.Adj u v) {r : List V}
    (hr : IsRung G S N u v r) : IsChoiceOfRungs J G S N (upd R u v r) := by
  intro p q hpq
  have hne : u ≠ v := huv.ne
  by_cases h1 : p = u ∧ q = v
  · obtain ⟨rfl, rfl⟩ := h1
    rw [upd_uv, upd_vu R r hne]; exact ⟨hr, rfl⟩
  by_cases h2 : p = v ∧ q = u
  · obtain ⟨rfl, rfl⟩ := h2
    rw [upd_vu R r hne, upd_uv]
    exact ⟨rung_reverse hS huv hr, (List.reverse_reverse r).symm⟩
  rw [upd_other R r h1 h2, upd_other R r (fun h => h2 ⟨h.2, h.1⟩) (fun h => h1 ⟨h.2, h.1⟩)]
  exact hR p q hpq
end rung
section transfer
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V}
  {S : W → W → Set V} {N : W → Set V}
theorem appN_sub {R : W → W → List V} (hR : IsChoiceOfRungs J G S N R) {u : W} {z : V}
    (hz : z ∈ appN J R u) : z ∈ N u := by
  obtain ⟨v', hv', hh⟩ := hz
  exact ((hR u v' hv').1.2.2.1 z (List.mem_of_head? hh)).2 hh
theorem sat_transfer {R : W → W → List V} (hR : IsChoiceOfRungs J G S N R) {X : Set V}
    (h : Saturates J S N X) : Saturates J (appS R) (appN J R) X := by
  intro u v w huv huw h1 h2
  apply h u v w huv huw
  · intro hsub; apply h1; rintro z ⟨hzN, hzS⟩
    exact hsub ⟨appN_sub hR hzN, (hR u v huv).1.2.1 z hzS⟩
  · intro hsub; apply h2; rintro z ⟨hzN, hzS⟩
    exact hsub ⟨appN_sub hR hzN, (hR u w huw).1.2.1 z hzS⟩
theorem maj_transfer {R : W → W → List V} (hR : IsChoiceOfRungs J G S N R) {y : V}
    (h : IsMajor J G S N y) : IsMajor J G (appS R) (appN J R) y :=
  ⟨fun ⟨u, v, huv, hz⟩ => h.1 ⟨u, v, huv, (hR u v huv).1.2.1 _ hz⟩, sat_transfer hR h.2⟩
end transfer
section k4
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
theorem ncard_list {l : List V} (h : l.Nodup) : ({y | y ∈ l} : Set V).ncard = l.length := by
  have : ({y | y ∈ l} : Set V) = ↑l.toFinset := by ext; simp
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup h]
theorem k4_arith (a b c d e f x0 x1 x2 x3 : ℕ) (h0 : x0 < 2) (h1 : x1 < 2) (h2 : x2 < 2)
    (h3 : x3 < 2) (qa : 1 ≤ a) (qb : 1 ≤ b) (qc : 1 ≤ c) (qd : 1 ≤ d) (qe : 1 ≤ e) (qf : 1 ≤ f)
    (hs : a + b + c + d + e + f = 8) (pa : a % 2 = (x0 + x1) % 2) (pb : b % 2 = (x0 + x2) % 2)
    (pc : c % 2 = (x0 + x3) % 2) (pd : d % 2 = (x1 + x2) % 2) (pe : e % 2 = (x1 + x3) % 2)
    (pf : f % 2 = (x2 + x3) % 2) :
    (a = 1 ∧ d = 1 ∧ f = 1 ∧ c = 1) ∨ (a = 1 ∧ e = 1 ∧ f = 1 ∧ b = 1) ∨
      (b = 1 ∧ d = 1 ∧ e = 1 ∧ c = 1) := by
  interval_cases x0 <;> interval_cases x1 <;> interval_cases x2 <;> interval_cases x3 <;> omega
theorem k4_ncard8 (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
    (hK : IsK4Graph J) (hR : IsAppearance J G R) (h8 : (appVerts J R).ncard = 8) :
    IsDegenerateApp J R := by
  obtain ⟨e⟩ := hK
  have hK' : IsK4Graph J := ⟨e⟩
  let w : Fin 4 → W := fun i => e.symm i
  have hadj : ∀ i j : Fin 4, i ≠ j → J.Adj (w i) (w j) := by
    intro i j hij
    exact (e.symm.map_adj_iff).2 (by simpa using hij)
  have hw : Function.Injective w := e.symm.injective
  let T : Fin 4 → Fin 4 → Set V := fun i j => {y | y ∈ R (w i) (w j)}
  have hTsym : ∀ i j, i ≠ j → T j i = T i j := by
    intro i j hij; ext y
    simp only [T, Set.mem_setOf_eq]
    rw [(hR.1 (w i) (w j) (hadj i j hij)).2, List.mem_reverse]
  have hdisj : ∀ i j k l : Fin 4, i ≠ j → k ≠ l → s(i, j) ≠ s(k, l) → Disjoint (T i j) (T k l) := by
    intro i j k l hij hkl hne
    refine Set.disjoint_left.2 fun y h1 h2 => hR.2.1 (w i) (w j) (w k) (w l) (hadj i j hij)
      (hadj k l hkl) ?_ y h1 h2
    intro h; apply hne
    have := congrArg (Sym2.map e) h
    simpa [Sym2.map_pair_eq, w] using this
  have hcover : appVerts J R = T 0 1 ∪ T 0 2 ∪ T 0 3 ∪ T 1 2 ∪ T 1 3 ∪ T 2 3 := by
    ext y
    constructor
    · rintro ⟨u, v, huv, hy⟩
      have hu : u = w (e u) := by simp [w]
      have hv : v = w (e v) := by simp [w]
      have hne : e u ≠ e v := fun h => huv.ne (e.injective h)
      have hyT : y ∈ T (e u) (e v) := by show y ∈ R (w (e u)) (w (e v)); rw [← hu, ← hv]; exact hy
      generalize e u = i at hyT hne
      generalize e v = j at hyT hne
      fin_cases i <;> fin_cases j <;> simp only [Set.mem_union] <;>
        first
        | (exfalso; exact hne rfl)
        | tauto
        | (rw [hTsym _ _ (by decide)] at hyT; tauto)
    · intro hy
      simp only [Set.mem_union] at hy
      rcases hy with ((((h | h) | h) | h) | h) | h <;>
        exact ⟨_, _, hadj _ _ (by decide), h⟩
  have hnd : ∀ i j, i ≠ j → (T i j).ncard = (R (w i) (w j)).length := fun i j hij =>
    ncard_list (hR.1 (w i) (w j) (hadj i j hij)).1.2.1
  have hfin : ∀ i j, (T i j).Finite := fun i j => Set.toFinite _
  have hsum : (T 0 1 ∪ T 0 2 ∪ T 0 3 ∪ T 1 2 ∪ T 1 3 ∪ T 2 3).ncard =
      (T 0 1).ncard + (T 0 2).ncard + (T 0 3).ncard + (T 1 2).ncard + (T 1 3).ncard +
        (T 2 3).ncard := by
    repeat rw [Set.ncard_union_eq]
    all_goals first
      | exact Set.toFinite _
      | (try simp only [Set.disjoint_union_left]
         repeat' apply And.intro
         all_goals exact hdisj _ _ _ _ (by decide) (by decide) (by decide))
  rw [hcover, hsum, hnd 0 1 (by decide), hnd 0 2 (by decide), hnd 0 3 (by decide),
    hnd 1 2 (by decide), hnd 1 3 (by decide), hnd 2 3 (by decide)] at h8
  obtain ⟨col, hcol⟩ := hR.2.2.2.2
  have hpos : ∀ i j, i ≠ j → 1 ≤ (R (w i) (w j)).length := fun i j hij =>
    List.length_pos_of_ne_nil (hR.1 (w i) (w j) (hadj i j hij)).1.1
  have hpar : ∀ i j, i ≠ j → (R (w i) (w j)).length % 2 =
      ((col (w i)).val + (col (w j)).val) % 2 := by
    intro i j hij
    have h := hcol (w i) (w j) (hadj i j hij)
    rw [← ZMod.natCast_zmod_val (col (w i)), ← ZMod.natCast_zmod_val (col (w j)),
      ← Nat.cast_add, ZMod.natCast_eq_natCast_iff'] at h
    exact h.symm
  have hv : ∀ i, (col (w i)).val < 2 := fun i => ZMod.val_lt _
  have p01 := hpar 0 1 (by decide); have p02 := hpar 0 2 (by decide)
  have p03 := hpar 0 3 (by decide); have p12 := hpar 1 2 (by decide)
  have p13 := hpar 1 3 (by decide); have p23 := hpar 2 3 (by decide)
  have q01 := hpos 0 1 (by decide); have q02 := hpos 0 2 (by decide)
  have q03 := hpos 0 3 (by decide); have q12 := hpos 1 2 (by decide)
  have q13 := hpos 1 3 (by decide); have q23 := hpos 2 3 (by decide)
  have v0 := hv 0; have v1 := hv 1; have v2 := hv 2; have v3 := hv 3
  have hsym : ∀ i j, i ≠ j → (R (w j) (w i)).length = (R (w i) (w j)).length := by
    intro i j hij; rw [(hR.1 (w i) (w j) (hadj i j hij)).2, List.length_reverse]
  have key : ((R (w 0) (w 1)).length = 1 ∧ (R (w 1) (w 2)).length = 1 ∧
        (R (w 2) (w 3)).length = 1 ∧ (R (w 0) (w 3)).length = 1) ∨
      ((R (w 0) (w 1)).length = 1 ∧ (R (w 1) (w 3)).length = 1 ∧
        (R (w 2) (w 3)).length = 1 ∧ (R (w 0) (w 2)).length = 1) ∨
      ((R (w 0) (w 2)).length = 1 ∧ (R (w 1) (w 2)).length = 1 ∧
        (R (w 1) (w 3)).length = 1 ∧ (R (w 0) (w 3)).length = 1) :=
    k4_arith _ _ _ _ _ _ _ _ _ _ v0 v1 v2 v3 q01 q02 q03 q12 q13 q23 h8 p01 p02 p03 p12 p13 p23
  have i01 : w 0 ≠ w 1 := hw.ne (by decide)
  have i02 : w 0 ≠ w 2 := hw.ne (by decide)
  have i03 : w 0 ≠ w 3 := hw.ne (by decide)
  have i12 : w 1 ≠ w 2 := hw.ne (by decide)
  have i13 : w 1 ≠ w 3 := hw.ne (by decide)
  have i23 : w 2 ≠ w 3 := hw.ne (by decide)
  left
  refine ⟨hK', ?_⟩
  rcases key with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact ⟨w 0, w 1, w 2, w 3, i01, i02, i03, i12, i13, i23, a, b, c,
      by rw [hsym 0 3 (by decide)]; exact d⟩
  · refine ⟨w 0, w 1, w 3, w 2, i01, i03, i02, i13, i12, i23.symm, a, b, ?_, ?_⟩
    · rw [hsym 2 3 (by decide)]; exact c
    · rw [hsym 0 2 (by decide)]; exact d
  · refine ⟨w 0, w 2, w 1, w 3, i02, i01, i03, i12.symm, i23, i13, a, ?_, c, ?_⟩
    · rw [hsym 1 2 (by decide)]; exact b
    · rw [hsym 0 3 (by decide)]; exact d
end k4
end S86a
namespace S86a
section C
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {S : W → W → Set V}
  {N : W → Set V}
def Xs (J : SimpleGraph W) (S : W → W → Set V) (N : W → Set V) (b c : W) : Set V :=
  {x | ∃ v, J.Adj b v ∧ v ≠ c ∧ x ∈ N b ∧ x ∈ S b v}
theorem Xs_N {b c : W} {x : V} (h : x ∈ Xs J S N b c) : x ∈ N b := by
  obtain ⟨_, _, _, h, _⟩ := h; exact h
theorem Xs_strip (hS : IsStripSystem J G S N) {b c d : W} (hbd : J.Adj b d) {z : V}
    (hz : z ∈ Xs J S N b c) (hzS : z ∈ S b d) : d ≠ c := by
  obtain ⟨v, hbv, hvc, -, hzv⟩ := hz
  rcases Sym2.eq_iff.1 (ss_eq_of_mem hS hbv hbd hzv hzS) with ⟨-, h⟩ | ⟨h, -⟩
  · rw [← h]; exact hvc
  · exact absurd h hbd.ne
theorem mem_Xs {b c v : W} (hbv : J.Adj b v) (hvc : v ≠ c) {x : V} (hN : x ∈ N b)
    (hS' : x ∈ S b v) : x ∈ Xs J S N b c := ⟨v, hbv, hvc, hN, hS'⟩
theorem FC (hS : IsStripSystem J G S N) {b1 b2 c1 c2 w : W} (hb : J.Adj b1 b2) {u v : V}
    (hu : u ∈ S b1 b2) (hv : v ∉ S b1 b2) (hu1 : u ∉ Xs J S N b1 c1) (hu2 : u ∉ Xs J S N b2 c2)
    (hv1 : v ∉ Xs J S N b1 c1) (hv2 : v ∉ Xs J S N b2 c2) (huw : u ∈ N w) (hvw : v ∈ N w) :
    False := by
  rcases N_S_end hS hb huw hu with rfl | rfl
  · obtain ⟨d, hwd, hvd⟩ := N_sub hS hvw
    have hc1 : b2 = c1 := by
      by_contra h; exact hu1 (mem_Xs hb h huw hu)
    have hd : d = c1 := by
      by_contra h; exact hv1 (mem_Xs hwd h hvw hvd)
    exact hv (by rw [← hc1] at hd; rw [← hd]; exact hvd)
  · obtain ⟨d, hwd, hvd⟩ := N_sub hS hvw
    have hu' : u ∈ S w b1 := by rw [← hS.1 b1 w hb]; exact hu
    have hc2 : b1 = c2 := by
      by_contra h; exact hu2 (mem_Xs hb.symm h huw hu')
    have hd : d = c2 := by
      by_contra h; exact hv2 (mem_Xs hwd h hvw hvd)
    apply hv
    rw [hS.1 b1 w hb, ← hc2] at *
    rw [← hd]; exact hvd
theorem rung_len_one {u v : W} {r : List V} (h : IsRung G S N u v r) {z : V}
    (hh : r.head? = some z) (hz : z ∈ N v) : r.length = 1 :=
  len_one_of_head_last h.1.2.1 hh ((h.2.2.2 z (List.mem_of_head? hh)).1 hz)
end C
theorem k4_of_top {W : Type*} [Fintype W] [DecidableEq W] {J : SimpleGraph W}
    (hc : Fintype.card W = 4) (hadj : ∀ x y, x ≠ y → J.Adj x y) : IsK4Graph J := by
  have hJ : J = ⊤ := by
    ext x y; simp only [SimpleGraph.top_adj]
    exact ⟨fun h => h.ne, hadj x y⟩
  subst hJ
  exact ⟨SimpleGraph.Iso.completeGraph (Fintype.equivFinOfCardEq hc)⟩
end S86a
namespace S86a
section D
variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
theorem deg_transfer (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W) (hJ : IsThreeConn J)
    (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N) (R R2 : W → W → List V)
    (hR : IsChoiceOfRungs J G S N R) (hR2 : IsChoiceOfRungs J G S N R2)
    (hno : ¬ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R')
    (hd : IsDegenerateApp J R2) : IsDegenerateApp J R := by
  by_contra hnd
  exact (SPGT.S58.crst_8_3 G hG J hJ S N hS ⟨R, hR, hnd⟩ hno R2 hR2).2 hd
theorem k33_not_k4 {J : SimpleGraph W} (h1 : IsK33Graph J) (h2 : IsK4Graph J) : False := by
  have := card_of_K33 h1; rw [card_of_K4 h2] at this; omega
theorem stepA (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W) (hJ : IsThreeConn J)
    (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N) (R : W → W → List V)
    (hR : IsChoiceOfRungs J G S N R)
    (hdeg : IsDegenerateApp J R → IsK33App J R ∧ ¬ EnlargementAppears J G ∧
      ¬ AppearsK4Nondegenerate Gᶜ)
    (hno : ¬ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R')
    (hnb : ¬ AdmitsBalancedSkewPartition G) (Y' : Set V) (hY : IsConnectedSet Gᶜ Y')
    (hYm : ∀ y ∈ Y', IsMajor J G S N y) : Saturates J S N {x | IsCompleteTo G x Y'} := by
  intro u v w huv huw hv hw
  by_contra hvw
  obtain ⟨a, ⟨haN, haS⟩, haX⟩ := Set.not_subset.1 hv
  obtain ⟨b, ⟨hbN, hbS⟩, hbX⟩ := Set.not_subset.1 hw
  obtain ⟨ra, hra, hara⟩ := hS.2.2.2.1 u v huv a haS
  obtain ⟨rb, hrb, hbrb⟩ := hS.2.2.2.1 u w huw b hbS
  have hha : ra.head? = some a := (hra.2.2.1 a hara).1 haN
  have hhb : rb.head? = some b := (hrb.2.2.1 b hbrb).1 hbN
  let R1 := upd R u v ra
  let R2 := upd R1 u w rb
  have hR1 : IsChoiceOfRungs J G S N R1 := upd_choice hS hR huv hra
  have hR2 : IsChoiceOfRungs J G S N R2 := upd_choice hS hR1 huw hrb
  have h2v : R2 u v = ra := by
    show upd R1 u w rb u v = ra
    rw [upd_other R1 rb (fun h => hvw h.2) (fun h => huw.ne h.1)]
    exact upd_uv R u v ra
  have h2w : R2 u w = rb := upd_uv R1 u w rb
  have hA2 : IsAppearance J G R2 := SPGT.S58.choice_is_appearance G hG J hJ S N hS R2 hR2
  have hX2 : ¬ Saturates J (appS R2) (appN J R2) {x | IsCompleteTo G x Y'} := by
    intro h
    apply hvw
    refine h u v w huv huw ?_ ?_
    · intro hsub
      exact haX (hsub ⟨⟨v, huv, by rw [h2v]; exact hha⟩, show a ∈ R2 u v by rw [h2v]; exact hara⟩)
    · intro hsub
      exact hbX (hsub ⟨⟨w, huw, by rw [h2w]; exact hhb⟩, show b ∈ R2 u w by rw [h2w]; exact hbrb⟩)
  have hYm2 : ∀ y ∈ Y', IsMajor J G (appS R2) (appN J R2) y := fun y hy =>
    maj_transfer hR2 (hYm y hy)
  have hGc : IsBerge Gᶜ := (SPGT.Tools.isBerge_compl G).2 hG
  rcases SPGT.S58.crst_6_1c G hG J hJ R2 hA2 Y' hY hYm2 hX2 with
    ⟨-, R', hA', hO'⟩ | ⟨-, hd, R', hA', hO'⟩ | ⟨-, hd, hE⟩ | ⟨hK4, h8⟩ | ⟨hK4, hd, -⟩
  · exact hno ⟨R', hA', hO'⟩
  · obtain ⟨⟨hK33, -⟩, -, hnK⟩ := hdeg (deg_transfer G hG J hJ S N hS R R2 hR hR2 hno hd)
    rcases SPGT.S58.crst_7_5 Gᶜ hGc J hJ R' hA' hO' with ⟨m, J', R'', hE, hA'', -⟩ | hb
    · exact hnK (K4nd_of_enl hK33 ⟨m, J', R'', hE, hA''⟩)
    · exact hnb ((SPGT.Tools.bsp_compl G).1 hb)
  · obtain ⟨⟨hK33, -⟩, -, hnK⟩ := hdeg (deg_transfer G hG J hJ S N hS R R2 hR hR2 hno hd)
    exact hnK (K4nd_of_enl hK33 hE)
  · obtain ⟨⟨hK33, -⟩, -⟩ := hdeg (deg_transfer G hG J hJ S N hS R R2 hR hR2 hno
      (k4_ncard8 J G R2 hK4 hA2 h8))
    exact k33_not_k4 hK33 hK4
  · obtain ⟨⟨hK33, -⟩, -⟩ := hdeg (deg_transfer G hG J hJ S N hS R R2 hR hR2 hno hd)
    exact k33_not_k4 hK33 hK4
end D
end S86a
namespace S86a
theorem three {α : Type*} (b1 b2 a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : a ≠ b1 → a ≠ b2 → b ≠ b1 → b ≠ b2 → a = b)
    (h2 : a ≠ b1 → a ≠ b2 → c ≠ b1 → c ≠ b2 → a = c)
    (h3 : b ≠ b1 → b ≠ b2 → c ≠ b1 → c ≠ b2 → b = c) :
    (b1 = a ∨ b1 = b ∨ b1 = c) ∧ (b2 = a ∨ b2 = b ∨ b2 = c) ∧
      ∃ w', (w' = a ∨ w' = b ∨ w' = c) ∧ w' ≠ b1 ∧ w' ≠ b2 := by
  by_cases ea : a ≠ b1 ∧ a ≠ b2
  · have hb : b = b1 ∨ b = b2 := by
      by_contra hh; push Not at hh; exact hab (h1 ea.1 ea.2 hh.1 hh.2)
    have hc : c = b1 ∨ c = b2 := by
      by_contra hh; push Not at hh; exact hac (h2 ea.1 ea.2 hh.1 hh.2)
    refine ⟨?_, ?_, a, Or.inl rfl, ea.1, ea.2⟩ <;> grind
  by_cases eb : b ≠ b1 ∧ b ≠ b2
  · have ha : a = b1 ∨ a = b2 := by grind
    have hc : c = b1 ∨ c = b2 := by
      by_contra hh; push Not at hh; exact hbc (h3 eb.1 eb.2 hh.1 hh.2)
    refine ⟨?_, ?_, b, Or.inr (Or.inl rfl), eb.1, eb.2⟩ <;> grind
  have ha : a = b1 ∨ a = b2 := by grind
  have hb : b = b1 ∨ b = b2 := by grind
  by_cases ec : c ≠ b1 ∧ c ≠ b2
  · refine ⟨?_, ?_, c, Or.inr (Or.inr rfl), ec.1, ec.2⟩ <;> grind
  · have hc : c = b1 ∨ c = b2 := by grind
    exfalso; grind
end S86a
namespace S86a
theorem k4_case {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : SimpleGraph W) (hJ : IsThreeConn J)
    (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N) (R : W → W → List V)
    (hR : IsChoiceOfRungs J G S N R) (X : Set V) (hsat : Saturates J S N X) (b1 b2 : W)
    (hb : J.Adj b1 b2)
    (hNN : ∀ x ∈ X, x ∈ ssVerts J S → x ∈ N b1 ∨ x ∈ N b2) : IsK4Graph J ∧ IsDegenerateApp J R := by
  have F1 : ∀ w v, w ≠ b1 → w ≠ b2 → J.Adj w v → v ≠ b1 → v ≠ b2 → ¬ (N w ∩ S w v ⊆ X) := by
    intro w v hw1 hw2 hwv hv1 hv2 hsub
    obtain ⟨h, -, -, hhN, hhS⟩ := rung_head (hR w v hwv).1
    rcases hNN h (hsub ⟨hhN, hhS⟩) ⟨w, v, hwv, hhS⟩ with h1 | h1
    · rcases N_S_end hS hwv h1 hhS with e | e
      · exact hw1 e.symm
      · exact hv1 e.symm
    · rcases N_S_end hS hwv h1 hhS with e | e
      · exact hw2 e.symm
      · exact hv2 e.symm
  have F1u : ∀ w v v', w ≠ b1 → w ≠ b2 → J.Adj w v → v ≠ b1 → v ≠ b2 → J.Adj w v' →
      v' ≠ b1 → v' ≠ b2 → v = v' := fun w v v' hw1 hw2 hv h1 h2 hv' h1' h2' =>
    hsat w v v' hv hv' (F1 w v hw1 hw2 hv h1 h2) (F1 w v' hw1 hw2 hv' h1' h2')
  have F2 : ∀ w, w ≠ b1 → w ≠ b2 → J.Adj w b1 ∧ J.Adj w b2 ∧
      ∃ w', J.Adj w w' ∧ w' ≠ b1 ∧ w' ≠ b2 := by
    intro w hw1 hw2
    obtain ⟨a, b, c, hab, hac, hbc, ha, hb', hc⟩ := three_nbrs hJ w
    obtain ⟨e1, e2, w', hw', h1, h2⟩ := three b1 b2 a b c hab hac hbc
      (fun x1 x2 x3 x4 => F1u w a b hw1 hw2 ha x1 x2 hb' x3 x4)
      (fun x1 x2 x3 x4 => F1u w a c hw1 hw2 ha x1 x2 hc x3 x4)
      (fun x1 x2 x3 x4 => F1u w b c hw1 hw2 hb' x1 x2 hc x3 x4)
    have hadj : ∀ x, (x = a ∨ x = b ∨ x = c) → J.Adj w x := by
      rintro x (rfl | rfl | rfl) <;> assumption
    exact ⟨hadj b1 e1, hadj b2 e2, w', hadj w' hw', h1, h2⟩
  obtain ⟨w, -, -, hw1, hw2, -, -⟩ := exists_outside hJ b1 b2
  obtain ⟨hwb1, hwb2, w', hww', hw'1, hw'2⟩ := F2 w hw1 hw2
  obtain ⟨hw'b1, hw'b2, -⟩ := F2 w' hw'1 hw'2
  have hcov : ∀ x, x = b1 ∨ x = b2 ∨ x = w ∨ x = w' := by
    intro x
    by_contra hx
    push Not at hx
    have hconn := hJ.2 {b1, b2} Finset.card_le_two
    have hmem : ∀ z, z ∈ ((↑({b1, b2} : Finset W) : Set W))ᶜ ↔ z ≠ b1 ∧ z ≠ b2 := by
      intro z; simp
    have hwS := (hmem w).2 ⟨hw1, hw2⟩
    have hxS := (hmem x).2 ⟨hx.1, hx.2.1⟩
    have hr := hconn.preconnected ⟨w, hwS⟩ ⟨x, hxS⟩
    have hrr : (J.induce ((↑({b1, b2} : Finset W) : Set W))ᶜ).Reachable ⟨w, hwS⟩ ⟨x, hxS⟩ := hr
    have := reach_inv (P := {z | z = w ∨ z = w'}) ?_ hwS hxS (Or.inl rfl) hrr
    · rcases this with h | h
      · exact hx.2.2.1 h
      · exact hx.2.2.2 h
    · rintro z (rfl | rfl) v hv hzv
      · have := (hmem v).1 hv
        exact Or.inr (F1u z v w' hw1 hw2 hzv this.1 this.2 hww' hw'1 hw'2)
      · have := (hmem v).1 hv
        exact Or.inl (F1u z v w hw'1 hw'2 hzv this.1 this.2 hww'.symm hw1 hw2)
  have hcard : Fintype.card W = 4 := by
    apply le_antisymm _ hJ.1
    have : (Finset.univ : Finset W) ⊆ {b1, b2, w, w'} := by
      intro x _; rcases hcov x with h | h | h | h <;> simp [h]
    exact (Finset.card_le_card this).trans Finset.card_le_four
  have hK4 : IsK4Graph J := by
    apply k4_of_top hcard
    intro x y hxy
    rcases hcov x with rfl | rfl | rfl | rfl <;> rcases hcov y with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | assumption
      | exact SimpleGraph.Adj.symm (by assumption)
  have hlen : ∀ a a' bb, a ≠ b1 → a ≠ b2 → J.Adj a a' → a' ≠ b1 → a' ≠ b2 → J.Adj a bb →
      (bb = b1 ∨ bb = b2) → (R a bb).length = 1 := by
    intro a a' bb ha1 ha2 haa' ha'1 ha'2 habb hbb
    have hsub : N a ∩ S a bb ⊆ X := by
      by_contra hns
      have := hsat a bb a' habb haa' hns (F1 a a' ha1 ha2 haa' ha'1 ha'2)
      rcases hbb with rfl | rfl
      · exact ha'1 this.symm
      · exact ha'2 this.symm
    obtain ⟨h, hh, -, hhN, hhS⟩ := rung_head (hR a bb habb).1
    have key : h ∈ N bb := by
      rcases hNN h (hsub ⟨hhN, hhS⟩) ⟨a, bb, habb, hhS⟩ with h1 | h1
      · rcases N_S_end hS habb h1 hhS with e | e
        · exact absurd e.symm ha1
        · rw [← e]; exact h1
      · rcases N_S_end hS habb h1 hhS with e | e
        · exact absurd e.symm ha2
        · rw [← e]; exact h1
    exact rung_len_one (hR a bb habb).1 hh key
  have l1 := hlen w w' b1 hw1 hw2 hww' hw'1 hw'2 hwb1 (Or.inl rfl)
  have l2 := hlen w w' b2 hw1 hw2 hww' hw'1 hw'2 hwb2 (Or.inr rfl)
  have l3 := hlen w' w b1 hw'1 hw'2 hww'.symm hw1 hw2 hw'b1 (Or.inl rfl)
  have l4 := hlen w' w b2 hw'1 hw'2 hww'.symm hw1 hw2 hw'b2 (Or.inr rfl)
  refine ⟨hK4, Or.inl ⟨hK4, w, b1, w', b2, hw1, hww'.ne, hw2, hw'1.symm, hb.ne, hw'2, l1, ?_, l4, ?_⟩⟩
  · rw [(hR w' b1 hw'b1).2, List.length_reverse]; exact l3
  · rw [(hR w b2 hwb2).2, List.length_reverse]; exact l2
end S86a
namespace S86a
theorem main {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (hnoE : ¬ EnlargementAppearsNondeg J G)
    (S : W → W → Set V) (N : W → Set V) (hmax : IsMaximalSS J G S N)
    (R : W → W → List V) (hR : IsChoiceOfRungs J G S N R)
    (hdeg : IsDegenerateApp J R → IsK33App J R ∧ ¬ EnlargementAppears J G ∧
      ¬ AppearsK4Nondegenerate Gᶜ)
    (hno : ¬ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R')
    (y : V) (hy : IsMajor J G S N y) :
    AdmitsBalancedSkewPartition G := by
  by_contra hnb
  have hS := hmax.1
  obtain ⟨Y, hYd⟩ : ∃ Y : Set V, Y = {v | IsMajor J G S N v} := ⟨_, rfl⟩
  have hyY : y ∈ Y := by rw [hYd]; exact hy
  obtain ⟨Y', hY'd⟩ : ∃ Y' : Set V, Y' = RSet Gᶜ Y y := ⟨_, rfl⟩
  have hY'c : IsConnectedSet Gᶜ Y' := by rw [hY'd]; exact rset_conn hyY
  have hY'm : ∀ z ∈ Y', IsMajor J G S N z := by
    intro z hz
    have : z ∈ Y := rset_sub (by rw [hY'd] at hz; exact hz)
    rw [hYd] at this; exact this
  have hyY' : y ∈ Y' := by rw [hY'd]; exact self_mem_rset hyY
  obtain ⟨X, hXd⟩ : ∃ X : Set V, X = {x | IsCompleteTo G x Y'} := ⟨_, rfl⟩
  have hsat : Saturates J S N X := by
    rw [hXd]; exact stepA G hG J hJ S N hS R hR hdeg hno hnb Y' hY'c hY'm
  have hXc : ∀ x ∈ X, ∀ z ∈ Y', G.Adj x z := by
    intro x hx; rw [hXd] at hx; exact hx
  have hYX : ∀ m, IsMajor J G S N m → m ∉ Y' → m ∈ X := by
    intro m hm hmY
    rw [hXd]; intro z hz
    by_contra hnadj
    apply hmY
    have hzm : z ≠ m := fun h => hmY (h ▸ hz)
    rw [hY'd] at hz ⊢
    exact rset_adj hz (show m ∈ Y by rw [hYd]; exact hm)
      ((SimpleGraph.compl_adj G z m).2 ⟨hzm, fun h => hnadj h.symm⟩)
  have hUmem : ∀ {p q : W} {x : V}, J.Adj p q → x ∈ S p q → x ∈ ssVerts J S :=
    fun hpq hx => ⟨_, _, hpq, hx⟩
  obtain ⟨b1, b2, hb, hbX⟩ : ∃ b1 b2, J.Adj b1 b2 ∧
      (¬ S b1 b2 ⊆ X ∨ ∀ p q, J.Adj p q → S p q ⊆ X) := by
    by_cases hex : ∃ p q, J.Adj p q ∧ ¬ S p q ⊆ X
    · obtain ⟨p, q, hpq, h⟩ := hex; exact ⟨p, q, hpq, Or.inl h⟩
    · push Not at hex
      have h4 := hJ.1
      obtain ⟨w0⟩ : Nonempty W := Fintype.card_pos_iff.1 (by omega)
      obtain ⟨a, -, -, -, -, -, ha, -, -⟩ := three_nbrs hJ w0
      exact ⟨w0, a, ha, Or.inr hex⟩
  have cexist : ∀ b d : W, ∃ c, (∀ v, J.Adj b v → ¬ (N b ∩ S b v ⊆ X) → v = c) ∧
      ((∀ v, J.Adj b v → N b ∩ S b v ⊆ X) → c = d) := by
    intro b d
    by_cases h : ∃ v, J.Adj b v ∧ ¬ (N b ∩ S b v ⊆ X)
    · obtain ⟨v0, hv0, hn⟩ := h
      exact ⟨v0, fun v hv hnv => hsat b v v0 hv hv0 hnv hn, fun hall => absurd (hall v0 hv0) hn⟩
    · push Not at h
      exact ⟨d, fun v hv hnv => absurd (h v hv) hnv, fun _ => rfl⟩
  obtain ⟨c1, hc1, hc1'⟩ := cexist b1 b2
  obtain ⟨c2, hc2, hc2'⟩ := cexist b2 b1
  have hXsX : ∀ b c, (∀ v, J.Adj b v → ¬ (N b ∩ S b v ⊆ X) → v = c) →
      ∀ x ∈ Xs J S N b c, x ∈ X := by
    rintro b c hc x ⟨v, hv, hvc, hxN, hxS⟩
    by_contra hx
    exact hvc (hc v hv (fun hsub => hx (hsub ⟨hxN, hxS⟩)))
  have hX1 := hXsX b1 c1 hc1
  have hX2 := hXsX b2 c2 hc2
  have hXsU : ∀ b c x, x ∈ Xs J S N b c → x ∈ ssVerts J S := by
    rintro b c x ⟨v, hv, -, -, hxS⟩; exact hUmem hv hxS
  obtain ⟨z0, hz0S, hz01, hz02⟩ : ∃ z0 ∈ S b1 b2, z0 ∉ Xs J S N b1 c1 ∧
      z0 ∉ Xs J S N b2 c2 := by
    rcases hbX with h | hall
    · obtain ⟨z, hz, hzX⟩ := Set.not_subset.1 h
      exact ⟨z, hz, fun h1 => hzX (hX1 z h1), fun h2 => hzX (hX2 z h2)⟩
    · have e1 : c1 = b2 := hc1' (fun v hv x hx => hall b1 v hv hx.2)
      have e2 : c2 = b1 := hc2' (fun v hv x hx => hall b2 v hv hx.2)
      obtain ⟨a, -, -, -, haS⟩ := rung_head (hR b1 b2 hb).1
      refine ⟨a, haS, fun h1 => Xs_strip hS hb h1 haS e1.symm,
        fun h2 => Xs_strip hS hb.symm h2 ?_ e2.symm⟩
      rw [← hS.1 b1 b2 hb]; exact haS
  obtain ⟨C, hCd⟩ : ∃ C : Set V, C = {x | x ∈ Y' ∨ (x ∈ X ∧ x ∉ ssVerts J S) ∨
      x ∈ Xs J S N b1 c1 ∨ x ∈ Xs J S N b2 c2} := ⟨_, rfl⟩
  have hCmem : ∀ x, x ∈ C ↔ (x ∈ Y' ∨ (x ∈ X ∧ x ∉ ssVerts J S) ∨
      x ∈ Xs J S N b1 c1 ∨ x ∈ Xs J S N b2 c2) := by
    intro x; rw [hCd]; rfl
  have hKX : ∀ x ∈ Cᶜ, x ∉ Xs J S N b1 c1 ∧ x ∉ Xs J S N b2 c2 := by
    intro x hx
    rw [Set.mem_compl_iff, hCmem] at hx
    exact ⟨fun h => hx (Or.inr (Or.inr (Or.inl h))), fun h => hx (Or.inr (Or.inr (Or.inr h)))⟩
  have hUK : ∀ x ∈ ssVerts J S, x ∉ Xs J S N b1 c1 → x ∉ Xs J S N b2 c2 → x ∈ Cᶜ := by
    intro x hxU h1 h2 hC
    rw [hCmem] at hC
    rcases hC with h | h | h | h
    · exact (hY'm x h).1 hxU
    · exact h.2 hxU
    · exact h1 h
    · exact h2 h
  have hmajC : ∀ m, IsMajor J G S N m → m ∈ C := by
    intro m hm
    rw [hCmem]
    by_cases hmY : m ∈ Y'
    · exact Or.inl hmY
    · exact Or.inr (Or.inl ⟨hYX m hm hmY, hm.1⟩)
  have hCX : ∀ q ∈ C, q ∉ Y' → q ∈ X := by
    intro q hq hqY
    rw [hCmem] at hq
    rcases hq with h | h | h | h
    · exact absurd h hqY
    · exact h.1
    · exact hX1 q h
    · exact hX2 q h
  have hY'C : Y' ⊆ C := fun z hz => (hCmem z).2 (Or.inl hz)
  obtain ⟨B, hBd⟩ : ∃ B : Set V, B = {x | ∃ s, s ∈ ssVerts J S ∧ s ∉ S b1 b2 ∧
      ∃ (hs : s ∈ Cᶜ) (hx : x ∈ Cᶜ), (G.induce Cᶜ).Reachable ⟨s, hs⟩ ⟨x, hx⟩} := ⟨_, rfl⟩
  have hBK : B ⊆ Cᶜ := by
    intro x hx; rw [hBd] at hx; obtain ⟨_, _, _, _, hx, _⟩ := hx; exact hx
  obtain ⟨s0, hs0B⟩ : B.Nonempty := by
    obtain ⟨d1, d2, hd, h1, h2, h3, h4⟩ := edge_avoid hJ b1 b2
    obtain ⟨s, -, -, -, hsS⟩ := rung_head (hR d1 d2 hd).1
    have hne : s(d1, d2) ≠ s(b1, b2) := by
      intro h
      rcases Sym2.eq_iff.1 h with ⟨e, -⟩ | ⟨e, -⟩
      · exact h1 e
      · exact h2 e
    have hsn : s ∉ S b1 b2 := fun h => ss_disj hS hd hb hne hsS h
    have hs1 : s ∉ Xs J S N b1 c1 := by
      intro h
      rcases N_S_end hS hd (Xs_N h) hsS with e | e
      · exact h1 e.symm
      · exact h3 e.symm
    have hs2 : s ∉ Xs J S N b2 c2 := by
      intro h
      rcases N_S_end hS hd (Xs_N h) hsS with e | e
      · exact h2 e.symm
      · exact h4 e.symm
    have hsK := hUK s (hUmem hd hsS) hs1 hs2
    refine ⟨s, ?_⟩
    rw [hBd]
    exact ⟨s, hUmem hd hsS, hsn, hsK, hsK, SimpleGraph.Reachable.refl _⟩
  by_cases hA : ∃ a ∈ Cᶜ, a ∉ B
  · 
    have hsk : IsSkewPartition G Cᶜ C := by
      refine ⟨disjoint_compl_left, Set.compl_union_self C, ?_, ?_⟩
      · obtain ⟨a, haK, haB⟩ := hA
        refine not_conn_split (P := Cᶜ \ B) (Q := B) (Set.diff_union_of_subset hBK).symm
          Set.disjoint_sdiff_left ⟨a, haK, haB⟩ ⟨s0, hs0B⟩ ?_
        rintro p ⟨hpK, hpB⟩ q hqB hpq
        apply hpB
        rw [hBd] at hqB ⊢
        obtain ⟨s', hs'U, hs'S, hs'K, hqK, hr⟩ := hqB
        exact ⟨s', hs'U, hs'S, hs'K, hpK, hr.trans (reach_of_adj hqK hpK hpq.symm)⟩
      · obtain ⟨x1, hx1⟩ : ∃ x1, x1 ∈ Xs J S N b1 c1 := by
          obtain ⟨a, b, c, hab, -, -, ha, hb', -⟩ := three_nbrs hJ b1
          obtain ⟨v, hv, hvc⟩ : ∃ v, J.Adj b1 v ∧ v ≠ c1 := by
            by_cases h : a = c1
            · exact ⟨b, hb', fun h' => hab (h.trans h'.symm)⟩
            · exact ⟨a, ha, h⟩
          obtain ⟨h, -, -, hhN, hhS⟩ := rung_head (hR b1 v hv).1
          exact ⟨h, mem_Xs hv hvc hhN hhS⟩
        have hx1C : x1 ∈ C := (hCmem x1).2 (Or.inr (Or.inr (Or.inl hx1)))
        have hx1Y : x1 ∉ Y' := fun h => (hY'm x1 h).1 (hXsU _ _ _ hx1)
        refine not_conn_split (P := Y') (Q := C \ Y') (Set.union_diff_cancel hY'C).symm
          Set.disjoint_sdiff_right ⟨y, hyY'⟩ ⟨x1, hx1C, hx1Y⟩ ?_
        rintro p hp q ⟨hqC, hqY⟩ hpq
        exact ((SimpleGraph.compl_adj G p q).1 hpq).2 (hXc q (hCX q hqC hqY) p hp).symm
    by_cases h3 : ∃ x ∈ X, x ∈ ssVerts J S ∧ x ∉ Xs J S N b1 c1 ∧ x ∉ Xs J S N b2 c2
    · obtain ⟨x, hxX, hxU, hx1, hx2⟩ := h3
      have hcomp : IsComponentOf Gᶜ C Y' := by
        refine ⟨⟨y, hyY'⟩, hY'C, hY'c, fun D hD1 hD2 hDc d hd => ?_⟩
        have hr := hDc y (hD1 hyY') d hd
        refine reach_inv (P := Y') ?_ (hD1 hyY') hd hyY' hr
        intro b hbY c hcD hbc
        by_contra hcY
        exact ((SimpleGraph.compl_adj G b c).1 hbc).2
          (hXc c (hCX c (hD2 hcD) hcY) b hbY).symm
      exact hnb (SPGT.Tools.lemma_4_2 G hG Cᶜ C hsk
        (Or.inr ⟨x, hUK x hxU hx1 hx2, Y', hcomp, fun z hz => hXc x hxX z hz⟩))
    · have hNN : ∀ x ∈ X, x ∈ ssVerts J S → x ∈ N b1 ∨ x ∈ N b2 := by
        intro x hxX hxU
        by_cases h1 : x ∈ Xs J S N b1 c1
        · exact Or.inl (Xs_N h1)
        by_cases h2 : x ∈ Xs J S N b2 c2
        · exact Or.inr (Xs_N h2)
        exact absurd ⟨x, hxX, hxU, h1, h2⟩ h3
      obtain ⟨hK4, hd⟩ := k4_case G J hJ S N hS R hR X hsat b1 b2 hb hNN
      exact k33_not_k4 (hdeg hd).1.1 hK4
  · push Not at hA
    have hz0K : z0 ∈ Cᶜ := hUK z0 (hUmem hb hz0S) hz01 hz02
    have hz0B := hA z0 hz0K
    rw [hBd] at hz0B
    obtain ⟨s, hsU, hsS, hsK, hz0K', hr⟩ := hz0B
    have hK4' : IsK4Graph J → IsNondegenerateSS J G S N ∧
        ¬ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R' :=
      fun hK => ⟨⟨R, hR, fun hd => k33_not_k4 (hdeg hd).1.1 hK⟩, hno⟩
    have hcl : ∀ b ∈ {x | x ∈ Cᶜ ∧ (x ∈ S b1 b2 ∨ (x ∉ ssVerts J S ∧ ∃ k p, p ∈ S b1 b2 ∧
        p ∈ Cᶜ ∧ G.Adj k p ∧ x ∈ RSet G (Cᶜ \ ssVerts J S) k))}, ∀ c ∈ Cᶜ, G.Adj b c →
        c ∈ {x | x ∈ Cᶜ ∧ (x ∈ S b1 b2 ∨ (x ∉ ssVerts J S ∧ ∃ k p, p ∈ S b1 b2 ∧
        p ∈ Cᶜ ∧ G.Adj k p ∧ x ∈ RSet G (Cᶜ \ ssVerts J S) k))} := by
      rintro b ⟨hbK, hb'⟩ c hcK hbc
      refine ⟨hcK, ?_⟩
      by_cases hcU : c ∈ ssVerts J S
      · by_cases hcS : c ∈ S b1 b2
        · exact Or.inl hcS
        exfalso
        obtain ⟨p, q, hpq, hcpq⟩ := hcU
        have hne : s(b1, b2) ≠ s(p, q) := fun h => hcS (S_eq_of_sym2 hS hpq h.symm ▸ hcpq)
        rcases hb' with hbS | ⟨-, k, p', hp'S, hp'K, hkp, hbF⟩
        · obtain ⟨w, h1, h2⟩ := adj_common_N hS hb hpq hne hbS hcpq hbc
          exact FC hS hb hbS hcS (hKX b hbK).1 (hKX b hbK).2 (hKX c hcK).1 (hKX c hcK).2 h1 h2
        · have hkKU : k ∈ Cᶜ \ ssVerts J S := hbF.1
          have hloc := SPGT.S58.crst_8_5 G hG J hJ S N hmax hnoE hK4'
            (RSet G (Cᶜ \ ssVerts J S) k) (rset_conn hkKU)
            (fun f hf => (rset_sub hf).2) (fun f hf hfm => (rset_sub hf).1 (hmajC f hfm))
          have hpA : p' ∈ attachments G (RSet G (Cᶜ \ ssVerts J S) k) (ssVerts J S) :=
            ⟨hUmem hb hp'S, k, self_mem_rset hkKU, hkp⟩
          have hcA : c ∈ attachments G (RSet G (Cᶜ \ ssVerts J S) k) (ssVerts J S) :=
            ⟨⟨p, q, hpq, hcpq⟩, b, hbF, hbc⟩
          rcases hloc with ⟨v, hv⟩ | ⟨u, v, huv, hsub⟩
          · exact FC hS hb hp'S hcS (hKX p' hp'K).1 (hKX p' hp'K).2 (hKX c hcK).1
              (hKX c hcK).2 (hv hpA) (hv hcA)
          · have e := ss_eq_of_mem hS huv hb (hsub hpA) hp'S
            exact hcS (S_eq_of_sym2 hS huv e ▸ hsub hcA)
      · right
        refine ⟨hcU, ?_⟩
        rcases hb' with hbS | ⟨-, k, p', hp'S, hp'K, hkp, hbF⟩
        · exact ⟨c, b, hbS, hbK, hbc.symm, self_mem_rset ⟨hcK, hcU⟩⟩
        · exact ⟨k, p', hp'S, hp'K, hkp, rset_adj hbF ⟨hcK, hcU⟩ hbc⟩
    have hsR := reach_inv hcl hz0K' hsK ⟨hz0K', Or.inl hz0S⟩ hr.symm
    rcases hsR.2 with h | ⟨h, -⟩
    · exact hsS h
    · exact h hsU
end S86a
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (hnoE : ¬ EnlargementAppearsNondeg J G)
    (S : W → W → Set V) (N : W → Set V) (hmax : IsMaximalSS J G S N)
    (R : W → W → List V) (hR : IsChoiceOfRungs J G S N R)
    (hdeg : IsDegenerateApp J R → IsK33App J R ∧ ¬ EnlargementAppears J G ∧ ¬ AppearsK4Nondegenerate Gᶜ)
    (hno : ¬ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R')
    (y : V) (hy : IsMajor J G S N y) :
    AdmitsBalancedSkewPartition G :=
  S86a.main G hG J hJ hnoE S N hmax R hR hdeg hno y hy
