-- Prove2me | solution 1 for SPGT.S10.lemma_10_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:50:28.205792+00:00
-- url     : https://prove2.me/submissions/08df3943-48d2-4d51-9fe7-c3b9be4a1e44

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Theorems.hex_d6.hex_66.Thm_SPGT_Tools_prism_parity
import Theorems.hex_94.hex_39.Thm_SPGT_S10_lemma_10_1
import Theorems.hex_7a.hex_5e.Thm_SPGT_S10_lemma_10_3

open StrongPerfectGraph.Main SPGT SPGT.S10

namespace SPGT.S10A4
variable {V : Type*}

theorem fin3 : ∀ x y z w : Fin 3, x ≠ y → x ≠ z → y ≠ z → w ≠ z → w = x ∨ w = y := by decide

theorem fin3ex : ∀ l : Fin 3, ∃ p q : Fin 3, p ≠ q ∧ p ≠ l ∧ q ≠ l := by decide

theorem ip_append_single {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj x w ↔ l.getLast? = some x) :
    IsInducedPath G (l ++ [w]) := by
  obtain ⟨hne, hnd, hA⟩ := h
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne
  refine ⟨by simp, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, by simp, ?_⟩
    intro x hx z hz
    simp at hz
    subst hz
    rintro rfl
    exact hw hx
  · have key : ∀ i : ℕ, ∀ hi : i < l.length, (G.Adj l[i] w ↔ i + 1 = l.length) := by
      intro i hi
      rw [hadj _ (List.getElem_mem hi), List.getLast?_eq_getElem?]
      constructor
      · intro h
        rw [List.getElem?_eq_getElem (by omega)] at h
        have := (hnd.getElem_inj_iff).mp (Option.some_inj.mp h)
        omega
      · intro h
        rw [List.getElem?_eq_getElem (by omega)]
        congr 1
        congr 1
        omega
    intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_append, List.length_singleton] at hi hj
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i.1 l.length with hil | hil <;>
      rcases Nat.lt_or_ge j.1 l.length with hjl | hjl
    · rw [List.getElem_append_left hil, List.getElem_append_left hjl]
      exact hA ⟨i, hil⟩ ⟨j, hjl⟩
    · have hj' : j.1 = l.length := by omega
      rw [List.getElem_append_left hil, List.getElem_append_right hjl]
      simp only [hj', Nat.sub_self, List.getElem_singleton]
      rw [key _ hil]
      omega
    · have hi' : i.1 = l.length := by omega
      rw [List.getElem_append_right hil, List.getElem_append_left hjl]
      simp only [hi', Nat.sub_self, List.getElem_singleton]
      rw [G.adj_comm, key _ hjl]
      omega
    · have hi' : i.1 = l.length := by omega
      have hj' : j.1 = l.length := by omega
      rw [List.getElem_append_right hil, List.getElem_append_right hjl]
      simp [hi', hj']

theorem ip_cons {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj w x ↔ l.head? = some x) :
    IsInducedPath G (w :: l) := by
  obtain ⟨hne, hnd, hA⟩ := h
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne
  refine ⟨by simp, List.nodup_cons.mpr ⟨hw, hnd⟩, ?_⟩
  have key : ∀ i : ℕ, ∀ hi : i < l.length, (G.Adj w l[i] ↔ i = 0) := by
    intro i hi
    rw [hadj _ (List.getElem_mem hi), List.head?_eq_getElem?]
    constructor
    · intro h
      rw [List.getElem?_eq_getElem (by omega)] at h
      have := (hnd.getElem_inj_iff).mp (Option.some_inj.mp h)
      omega
    · intro h
      subst h
      rw [List.getElem?_eq_getElem (by omega)]
  intro i j
  have hi := i.2
  have hj := j.2
  simp only [List.length_cons] at hi hj
  simp only [List.get_eq_getElem]
  rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩
  · simp
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [key j (by simp at hj; omega)]
    omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [G.adj_comm, key i (by simp at hi; omega)]
    omega
  · simp only [List.getElem_cons_succ]
    have := hA ⟨i, by simp at hi; omega⟩ ⟨j, by simp at hj; omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    omega

theorem mem_of_head {l : List V} {x : V} (h : l.head? = some x) : x ∈ l :=
  List.mem_of_mem_head? h

theorem mem_of_last {l : List V} {x : V} (h : l.getLast? = some x) : x ∈ l :=
  List.mem_of_getLast? h

theorem head_ne_last {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) (h2 : 2 ≤ l.length)
    {x z : V} (hx : l.head? = some x) (hz : l.getLast? = some z) : x ≠ z := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hz
  rintro rfl
  have := (h.2.1.getElem_inj_iff).mp ((Option.some_inj.mp hx).trans (Option.some_inj.mp hz).symm)
  omega

theorem pr_adj {G : SimpleGraph V} {R : Fin 3 → List V} {a b : Fin 3 → V} (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i)) {i j : Fin 3}
    (hij : i ≠ j) {x y : V} (hx : x ∈ R i) (hy : y ∈ R j) :
    G.Adj x y ↔ (x = a i ∧ y = a j) ∨ (x = b i ∧ y = b j) := by
  rw [hR.2.2 i j hij x hx y hy, ha i, ha j, hb i, hb j]
  simp only [Option.some.injEq]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all

theorem list_apex {G : SimpleGraph V} (hG : IsBerge G) {L : List V} (hL : IsInducedPath G L)
    (h3 : 3 ≤ L.length) {x z : V} (hx : L.head? = some x) (hz : L.getLast? = some z) {v : V}
    (hv : v ∉ L) (hadj : ∀ w ∈ L, (G.Adj v w ↔ w = x ∨ w = z)) : Even (L.length - 1) := by
  have hIP := SPGT.RR.IP_of_isInducedPath hL x
  have hmem : ∀ t, t ≤ L.length - 1 → L.getD t x ∈ L := by
    intro t ht
    rw [SPGT.RR.getD_eq_getElem' x (by omega)]
    exact List.getElem_mem _
  have hq0 : L.getD 0 x = x := by
    have := SPGT.RR.getElem?_getD_of_lt (l := L) (i := 0) x (by omega)
    rw [← List.head?_eq_getElem?, hx] at this
    exact (Option.some_inj.mp this).symm
  have hql : L.getD (L.length - 1) x = z := by
    have := SPGT.RR.getElem?_getD_of_lt (l := L) (i := L.length - 1) x (by omega)
    rw [← List.getLast?_eq_getElem?, hz] at this
    exact (Option.some_inj.mp this).symm
  refine SPGT.RR.apex_even hG.1 hIP (by omega) v ?_ ?_ ?_ ?_
  · intro t ht h
    exact hv (h ▸ hmem t ht)
  · rw [hq0, hadj x (by rw [← hq0]; exact hmem 0 (by omega))]
    exact Or.inl rfl
  · rw [hql, hadj z (by rw [← hql]; exact hmem _ le_rfl)]
    exact Or.inr rfl
  · intro t h0 hl hA
    rw [hadj _ (hmem t (by omega))] at hA
    rcases hA with hA | hA
    · have := hIP.inj t 0 (by omega) (by omega) (hA.trans hq0.symm)
      omega
    · have := hIP.inj t _ (by omega) le_rfl (hA.trans hql.symm)
      omega

theorem main {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (hnd : ¬ AppearsK4Nondegenerate G)
    (F : Set V) (hFK : ∀ v ∈ F, v ∉ pverts R) (hF : IsConnectedSet G F)
    (hmaj : (∀ i, Even ((R i).length - 1)) → ∀ v ∈ F, ¬ IsMajor G a b v)
    (hloc : ¬ IsLocal R a b (attach G (pverts R) F)) (l : Fin 3)
    (hl : ∀ x ∈ attach G (pverts R) F, x ∉ R l) :
    2 ≤ F.ncard ∧ attach G (pverts R) F = {v | ∃ i, i ≠ l ∧ (v = a i ∨ v = b i)} := by
  have haR : ∀ i, a i ∈ R i := fun i => mem_of_head (ha i)
  have hbR : ∀ i, b i ∈ R i := fun i => mem_of_last (hb i)
  have hab : ∀ i, a i ≠ b i := fun i => head_ne_last (hR.1 i).1 (hR.1 i).2 (ha i) (hb i)
  have hpv : ∀ i, ∀ x ∈ R i, x ∈ pverts R := fun i x hx => ⟨i, hx⟩
  -- a vertex of `F` adjacent to a prism vertex makes it an attachment
  have hatt : ∀ v ∈ F, ∀ i, ∀ x ∈ R i, G.Adj v x → x ∈ attach G (pverts R) F :=
    fun v hv i x hx hvx => ⟨hpv i x hx, v, hv, hvx⟩
  have hnotl : ∀ v ∈ F, ∀ i, ∀ x ∈ R i, G.Adj v x → i ≠ l := by
    intro v hv i x hx hvx hil
    subst hil
    exact hl x (hatt v hv _ x hx hvx) hx
  -- Step 1: no vertex of `F` is major.
  have hmaj' : ∀ v ∈ F, ¬ IsMajor G a b v := by
    intro v hv hM
    obtain ⟨⟨p, q, hpq, hvp, hvq⟩, ⟨p2, q2, hpq2, hvp2, hvq2⟩⟩ := hM
    have hvp : G.Adj v (a p) := hvp
    have hvq : G.Adj v (a q) := hvq
    have hpl : p ≠ l := hnotl v hv p _ (haR p) hvp
    have hql : q ≠ l := hnotl v hv q _ (haR q) hvq
    have hp2l : p2 ≠ l := hnotl v hv p2 _ (hbR p2) hvp2
    have hq2l : q2 ≠ l := hnotl v hv q2 _ (hbR q2) hvq2
    have hvbq : G.Adj v (b q) := by
      rcases fin3 p2 q2 l q hpq2 hp2l hq2l hql with h | h
      · rw [h]; exact hvp2
      · rw [h]; exact hvq2
    apply hmaj _ v hv ⟨⟨p, q, hpq, hvp, hvq⟩, ⟨p2, q2, hpq2, hvp2, hvq2⟩⟩
    -- the hole v - a p - R l - b q - v
    have hbq : b q ∉ R l := hR.2.1 q l hql _ (hbR q)
    have h1 : IsInducedPath G (R l ++ [b q]) := by
      refine ip_append_single (hR.1 l).1 hbq ?_
      intro x hx
      rw [pr_adj hR ha hb (Ne.symm hql) hx (hbR q), hb l]
      constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact absurd h (hab q).symm
        · rw [h]
      · intro h
        exact Or.inr ⟨(Option.some_inj.mp h).symm, rfl⟩
    have hhead : (R l ++ [b q]).head? = some (a l) := by
      rw [List.head?_append, ha l]; rfl
    have hapq : a p ∉ R l ++ [b q] := by
      simp only [List.mem_append, List.mem_singleton, not_or]
      refine ⟨hR.2.1 p l hpl _ (haR p), ?_⟩
      intro h
      exact hR.2.1 p q hpq _ (haR p) (h ▸ hbR q)
    have h2 : IsInducedPath G (a p :: (R l ++ [b q])) := by
      refine ip_cons h1 hapq ?_
      intro x hx
      rw [hhead]
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · rw [pr_adj hR ha hb hpl (haR p) hx]
        constructor
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · rw [h]
          · exact absurd h (hab p)
        · intro h
          exact Or.inl ⟨rfl, (Option.some_inj.mp h).symm⟩
      · rw [pr_adj hR ha hb hpq (haR p) (hbR q)]
        constructor
        · rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact absurd h (hab q).symm
          · exact absurd h (hab p)
        · intro h
          exact absurd ((Option.some_inj.mp h).symm ▸ haR l) hbq
    have hlen : 3 ≤ (a p :: (R l ++ [b q])).length := by
      have := (hR.1 l).2
      simp; omega
    have hlast : (a p :: (R l ++ [b q])).getLast? = some (b q) := by
      simp [List.getLast?_cons]
    have hev := list_apex hG h2 hlen rfl hlast (v := v) ?_ ?_
    · have hlen' : Even ((R l).length - 1) := by
        simp at hev
        rw [Nat.even_add_one] at hev
        have := (hR.1 l).2
        obtain ⟨k, hk⟩ := Nat.even_or_odd' (R l).length
        rcases hk with hk | hk
        · exact absurd ⟨k, by omega⟩ hev
        · exact ⟨k, by omega⟩
      intro i
      exact (SPGT.Tools.prism_parity G hG R hR l i).mp hlen'
    · intro hm
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h
      · exact hFK v hv (h ▸ hpv p _ (haR p))
      · exact hFK v hv (hpv l v h)
      · exact hFK v hv (h ▸ hpv q _ (hbR q))
    · intro w hw
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | hw | rfl
      · simp [hvp]
      · constructor
        · intro hvw
          exact absurd rfl (hnotl v hv l w hw hvw)
        · rintro (rfl | rfl)
          · exact absurd hw (hR.2.1 p l hpl _ (haR p))
          · exact absurd hw hbq
      · simp [hvbq]
  -- Step 2: attachments in `R m` (m ≠ l) are ends.
  have hend : ∀ m, ∀ x ∈ attach G (pverts R) F, x ∈ R m → x = a m ∨ x = b m := by
    intro m x hx hxm
    by_contra hne
    push Not at hne
    have hml : m ≠ l := by
      rintro rfl; exact hl x hx hxm
    have : ∃ x2 ∈ attach G (pverts R) F, x2 ∉ R m := by
      by_contra hc
      push Not at hc
      exact hloc (Or.inl ⟨m, hc⟩)
    obtain ⟨x2, hx2, hx2m⟩ := this
    obtain ⟨f, hf, hfF, h4⟩ := lemma_10_3 G hG R a b hR ha hb hnd F hFK hF hmaj' m x hx hxm
      hne.1 hne.2 x2 hx2 hx2m
    obtain ⟨v, hv⟩ : ∃ v, f.head? = some v := by
      cases f with
      | nil => exact absurd rfl hf.1
      | cons w t => exact ⟨w, rfl⟩
    have hvF := hfF v (mem_of_head hv)
    rcases h4 with ⟨i, j, hij, him, hjm, hh, -⟩ | ⟨i, j, hij, him, hjm, hh, -⟩
    · obtain ⟨hvi, hvj⟩ := hh v hv
      rcases fin3 i j m l hij him hjm hml.symm with h | h
      · subst h; exact hl _ (hatt v hvF _ _ (haR _) hvi) (haR _)
      · subst h; exact hl _ (hatt v hvF _ _ (haR _) hvj) (haR _)
    · obtain ⟨hvi, hvj⟩ := hh v hv
      rcases fin3 i j m l hij him hjm hml.symm with h | h
      · subst h; exact hl _ (hatt v hvF _ _ (hbR _) hvi) (hbR _)
      · subst h; exact hl _ (hatt v hvF _ _ (hbR _) hvj) (hbR _)
  -- Step 3: both ends of the two other paths are attachments (via 10.1).
  have hboth : ∀ i, i ≠ l → a i ∈ attach G (pverts R) F ∧ b i ∈ attach G (pverts R) F := by
    -- it suffices to find two distinct i j ≠ l with both ends attached
    suffices hs : ∃ i j, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ (a i ∈ attach G (pverts R) F ∧
        b i ∈ attach G (pverts R) F) ∧ (a j ∈ attach G (pverts R) F ∧ b j ∈ attach G (pverts R) F) by
      obtain ⟨i, j, hij, hil, hjl, hi, hj⟩ := hs
      intro m hm
      rcases fin3 i j l m hij hil hjl hm with h | h
      · subst h; exact hi
      · subst h; exact hj
    -- two consecutive attached vertices of `R i` are its two ends
    have hcons : ∀ i (t : ℕ) (k1 k2 : V), (R i)[t]? = some k1 → (R i)[t + 1]? = some k2 →
        k1 ∈ attach G (pverts R) F → k2 ∈ attach G (pverts R) F →
        i ≠ l ∧ a i ∈ attach G (pverts R) F ∧ b i ∈ attach G (pverts R) F := by
      intro i t k1 k2 h1 h2 hk1 hk2
      have hk1R : k1 ∈ R i := List.mem_of_getElem? h1
      have hk2R : k2 ∈ R i := List.mem_of_getElem? h2
      have hne : k1 ≠ k2 := by
        rintro rfl
        rw [List.getElem?_eq_some_iff] at h1 h2
        obtain ⟨ht1, h1⟩ := h1
        obtain ⟨ht2, h2⟩ := h2
        have := ((hR.1 i).1.2.1.getElem_inj_iff).mp (h1.trans h2.symm)
        omega
      have hil : i ≠ l := by rintro rfl; exact hl k1 hk1 hk1R
      refine ⟨hil, ?_⟩
      rcases hend i k1 hk1 hk1R with e1 | e1 <;> rcases hend i k2 hk2 hk2R with e2 | e2
      · exact absurd (e1.trans e2.symm) hne
      · exact ⟨e1 ▸ hk1, e2 ▸ hk2⟩
      · exact ⟨e2 ▸ hk2, e1 ▸ hk1⟩
      · exact absurd (e1.trans e2.symm) hne
    obtain ⟨f, hf, hfF, hout⟩ := lemma_10_1 G hG R a b hR ha hb F hFK hF hloc hmaj'
    obtain ⟨v, hv⟩ : ∃ v, f.head? = some v := by
      cases f with
      | nil => exact absurd rfl hf.1
      | cons w t => exact ⟨w, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, f.getLast? = some w := by
      cases hf' : f.getLast? with
      | none => rw [List.getLast?_eq_none_iff] at hf'; exact absurd hf' hf.1
      | some w => exact ⟨w, rfl⟩
    have hvf := mem_of_head hv
    have hwf := mem_of_last hw
    have hvF := hfF v hvf
    have hwF := hfF w hwf
    rcases hout with ⟨i, j, t, s, hij, ht, hs, hO⟩ | ⟨-, hO⟩ | ⟨-, i, j, hij, hO⟩ |
        ⟨l', hO | hO⟩
    · obtain ⟨k1, hk1⟩ : ∃ k, (R i)[t]? = some k := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨k2, hk2⟩ : ∃ k, (R i)[t + 1]? = some k := ⟨_, List.getElem?_eq_getElem ht⟩
      obtain ⟨k3, hk3⟩ : ∃ k, (R j)[s]? = some k := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨k4, hk4⟩ : ∃ k, (R j)[s + 1]? = some k := ⟨_, List.getElem?_eq_getElem hs⟩
      have m1 := List.mem_of_getElem? hk1
      have m2 := List.mem_of_getElem? hk2
      have m3 := List.mem_of_getElem? hk3
      have m4 := List.mem_of_getElem? hk4
      have a1 : G.Adj v k1 := (hO v hvf k1 (hpv i _ m1)).mpr (Or.inl ⟨hv, Or.inl hk1⟩)
      have a2 : G.Adj v k2 := (hO v hvf k2 (hpv i _ m2)).mpr (Or.inl ⟨hv, Or.inr hk2⟩)
      have a3 : G.Adj w k3 := (hO w hwf k3 (hpv j _ m3)).mpr (Or.inr ⟨hw, Or.inl hk3⟩)
      have a4 : G.Adj w k4 := (hO w hwf k4 (hpv j _ m4)).mpr (Or.inr ⟨hw, Or.inr hk4⟩)
      obtain ⟨hil, hi1, hi2⟩ := hcons i t k1 k2 hk1 hk2 (hatt v hvF i _ m1 a1)
        (hatt v hvF i _ m2 a2)
      obtain ⟨hjl, hj1, hj2⟩ := hcons j s k3 k4 hk3 hk4 (hatt w hwF j _ m3 a3)
        (hatt w hwF j _ m4 a4)
      exact ⟨i, j, hij, hil, hjl, ⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
    · exfalso
      have : G.Adj v (a l) := (hO v hvf (a l) (hpv l _ (haR l))).mpr (Or.inl ⟨hv, l, rfl⟩)
      exact hl _ (hatt v hvF l _ (haR l) this) (haR l)
    · have e1 : G.Adj v (a i) := (hO v hvf _ (hpv i _ (haR i))).mpr (Or.inl ⟨hv, Or.inl rfl⟩)
      have e2 : G.Adj v (a j) := (hO v hvf _ (hpv j _ (haR j))).mpr (Or.inl ⟨hv, Or.inr rfl⟩)
      have e3 : G.Adj w (b i) := (hO w hwf _ (hpv i _ (hbR i))).mpr (Or.inr ⟨hw, Or.inl rfl⟩)
      have e4 : G.Adj w (b j) := (hO w hwf _ (hpv j _ (hbR j))).mpr (Or.inr ⟨hw, Or.inr rfl⟩)
      exact ⟨i, j, hij, hnotl v hvF i _ (haR i) e1, hnotl v hvF j _ (haR j) e2,
        ⟨hatt v hvF i _ (haR i) e1, hatt w hwF i _ (hbR i) e3⟩,
        ⟨hatt v hvF j _ (haR j) e2, hatt w hwF j _ (hbR j) e4⟩⟩
    · exfalso
      obtain ⟨i, j, hij, hil', hjl', hh, ⟨w', k, hw', hk, -, hwk⟩, -⟩ := hO
      obtain ⟨e1, e2⟩ := hh v hv
      have n1 := hnotl v hvF i _ (haR i) e1
      have n2 := hnotl v hvF j _ (haR j) e2
      have hll : l' = l := by
        by_contra hne
        rcases fin3 i j l' l hij hil' hjl' (Ne.symm hne) with h | h
        · exact n1 h.symm
        · exact n2 h.symm
      subst hll
      exact hl k (hatt w' (hfF w' (mem_of_last hw')) l' k hk hwk) hk
    · exfalso
      obtain ⟨i, j, hij, hil', hjl', hh, ⟨w', k, hw', hk, -, hwk⟩, -⟩ := hO
      obtain ⟨e1, e2⟩ := hh v hv
      have n1 := hnotl v hvF i _ (hbR i) e1
      have n2 := hnotl v hvF j _ (hbR j) e2
      have hk' : k ∈ R l' := by simpa [revP] using hk
      have hll : l' = l := by
        by_contra hne
        rcases fin3 i j l' l hij hil' hjl' (Ne.symm hne) with h | h
        · exact n1 h.symm
        · exact n2 h.symm
      subst hll
      exact hl k (hatt w' (hfF w' (mem_of_last hw')) l' k hk' hwk) hk'
  -- Step 4: conclude.
  have hset : attach G (pverts R) F = {v | ∃ i, i ≠ l ∧ (v = a i ∨ v = b i)} := by
    ext x
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := hx.1
      exact ⟨m, fun h => hl x hx (h ▸ hm), hend m x hx hm⟩
    · rintro ⟨i, hil, rfl | rfl⟩
      · exact (hboth i hil).1
      · exact (hboth i hil).2
  refine ⟨?_, hset⟩
  by_contra hlt
  push Not at hlt
  have h1 : F.ncard ≤ 1 := by omega
  rw [Set.ncard_le_one_iff] at h1
  -- pick the two other indices
  obtain ⟨p, q, hpq, hpl, hql⟩ : ∃ p q : Fin 3, p ≠ q ∧ p ≠ l ∧ q ≠ l := by
    exact fin3ex l
  obtain ⟨-, u, hu, hup⟩ := (hboth p hpl).1
  have get : ∀ x, x ∈ attach G (pverts R) F → G.Adj u x := by
    rintro x ⟨-, u', hu', hux⟩
    rwa [h1 hu' hu] at hux
  apply hmaj' u hu
  exact ⟨⟨p, q, hpq, get _ (hboth p hpl).1, get _ (hboth q hql).1⟩,
    ⟨p, q, hpq, get _ (hboth p hpl).2, get _ (hboth q hql).2⟩⟩

end SPGT.S10A4

open SPGT.S10A4 in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (R : Fin 3 → List V) (a b : Fin 3 → V) (hR : IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (hnd : ¬ AppearsK4Nondegenerate G)
    (F : Set V) (hFK : ∀ v ∈ F, v ∉ pverts R) (hF : IsConnectedSet G F)
    (hmaj : (∀ i, Even ((R i).length - 1)) → ∀ v ∈ F, ¬ IsMajor G a b v)
    (hloc : ¬ IsLocal R a b (attach G (pverts R) F)) (l : Fin 3)
    (hl : ∀ x ∈ attach G (pverts R) F, x ∉ R l) :
    2 ≤ F.ncard ∧ attach G (pverts R) F = {v | ∃ i, i ≠ l ∧ (v = a i ∨ v = b i)} :=
  SPGT.S10A4.main G hG R a b hR ha hb hnd F hFK hF hmaj hloc l hl
