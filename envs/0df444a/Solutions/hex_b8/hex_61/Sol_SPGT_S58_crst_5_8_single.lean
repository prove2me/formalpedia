-- Prove2me | solution 1 for SPGT.S58.crst_5_8_single
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:13:05.020313+00:00
-- url     : https://prove2.me/submissions/bcfc4fe8-dbbc-4cf6-860f-8ad45603334b

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_83.hex_74.Def_SPGT_S58d
import Theorems.hex_69.hex_cf.Thm_SPGT_S58_lemma_5_7
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
namespace S58dSg
theorem hole_of_path {V : Type*} (G : SimpleGraph V) (y : V) (Q : List V)
    (hQ : IsInducedPath G Q) (h3 : 3 ≤ Q.length) (hy : y ∉ Q)
    (hadj : ∀ k (hk : k < Q.length), (G.Adj y Q[k] ↔ k = 0 ∨ k = Q.length - 1)) :
    IsHole G (y :: Q) := by
  refine ⟨by simp; omega, List.nodup_cons.mpr ⟨hy, hQ.2.1⟩, ?_⟩
  intro i j
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only [List.length_cons] at hi hj
  simp only [List.get_eq_getElem, List.length_cons]
  rcases i with _ | i <;> rcases j with _ | j
  · simp only [List.getElem_cons_zero, SimpleGraph.irrefl, false_iff]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [hadj j (by omega), Nat.mod_eq_of_lt (by omega)]
    constructor
    · rintro (h | h)
      · left; omega
      · right; rw [show j + 1 + 1 = Q.length + 1 by omega, Nat.mod_self]
    · rintro (h | h)
      · left; omega
      · right
        by_contra hne
        rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [G.adj_comm, hadj i (by omega), Nat.mod_eq_of_lt (show 0 + 1 < Q.length + 1 by omega)]
    constructor
    · rintro (h | h)
      · right; omega
      · left; rw [show i + 1 + 1 = Q.length + 1 by omega, Nat.mod_self]
    · rintro (h | h)
      · by_contra hne
        rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      · left; omega
  · simp only [List.getElem_cons_succ]
    have := hQ.2.2 ⟨i, by omega⟩ ⟨j, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    constructor
    · rintro (h | h)
      · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rintro (h | h)
      · left
        rcases Nat.lt_or_ge (i + 1 + 1) (Q.length + 1) with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at h; omega
        · rw [show i + 1 + 1 = Q.length + 1 by omega, Nat.mod_self] at h; omega
      · right
        rcases Nat.lt_or_ge (j + 1 + 1) (Q.length + 1) with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at h; omega
        · rw [show j + 1 + 1 = Q.length + 1 by omega, Nat.mod_self] at h; omega
end S58dSg
open S58dSg
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G)
    (J : SimpleGraph W) (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R)
    (y : V) (hy : y ∉ appVerts J R)
    (hnl : ¬ IsLocal J (appS R) (appN J R) (attachments G {y} (appVerts J R)))
    (hnm : ¬ IsMajor J G (appS R) (appN J R) y) :
    SPGT.S58.Outcome58 J G R [y] := by
  classical
  set X := attachments G {y} (appVerts J R) with hXdef
  have hXmem : ∀ x, x ∈ X ↔ x ∈ appVerts J R ∧ G.Adj y x := by
    intro x; simp [hXdef, attachments]
  have hXsub : X ⊆ appVerts J R := fun x hx => ((hXmem x).mp hx).1
  have hpath := hR.1
  have hdisj := hR.2.1
  have hS : ∀ u v a b, J.Adj u v → J.Adj a b → ∀ x, x ∈ R u v → x ∈ R a b → s(u, v) = s(a, b) := by
    intro u v a b huv hab x hx1 hx2
    by_contra hne
    exact hdisj u v a b huv hab hne x hx1 hx2
  have hhead : ∀ a b x, J.Adj a b → x ∈ R a b → x ∈ appN J R a → (R a b).head? = some x := by
    rintro a b x hab hx ⟨t, hat, ht⟩
    have := hS a t a b hat hab x (List.mem_of_head? ht) hx
    rcases Sym2.eq_iff.mp this with ⟨-, h⟩ | ⟨h1, -⟩
    · rw [← h]; exact ht
    · exact absurd h1 hab.ne
  have hlast : ∀ a b x, J.Adj a b → x ∈ R a b → x ∈ appN J R b → (R a b).getLast? = some x := by
    intro a b x hab hx hxb
    have hx' : x ∈ R b a := by rw [(hpath a b hab).2]; simpa using hx
    have := hhead b a x hab.symm hx' hxb
    rw [(hpath a b hab).2, List.head?_reverse] at this; exact this
  have hno : ∀ Q : List V, IsInducedPath G Q → (∀ z ∈ Q, z ∈ appVerts J R) → Even Q.length →
      4 ≤ Q.length → ∀ a b, Q.head? = some a → Q.getLast? = some b → a ∈ X → b ∈ X →
      ∃ z ∈ Q.tail.dropLast, z ∈ X := by
    intro Q hQ hQV hev h4 a b ha hb haX hbX
    by_contra hcon
    push Not at hcon
    have hyQ : y ∉ Q := fun h => hy (hQV y h)
    have hhole : IsHole G (y :: Q) := by
      refine hole_of_path G y Q hQ (by omega) hyQ ?_
      intro k hk
      constructor
      · intro hyk
        by_contra hne
        push Not at hne
        apply hcon Q[k]
        · rw [List.mem_iff_getElem]
          refine ⟨k - 1, by simp; omega, ?_⟩
          simp only [List.getElem_dropLast, List.getElem_tail]
          congr 1; omega
        · exact (hXmem _).mpr ⟨hQV _ (List.getElem_mem hk), hyk⟩
      · rintro (rfl | rfl)
        · have : Q[0] = a := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk] at ha; simpa using ha
          rw [this]; exact ((hXmem a).mp haX).2
        · have : Q[Q.length - 1] = b := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hk] at hb; simpa using hb
          rw [this]; exact ((hXmem b).mp hbX).2
    have := hG.1 _ hhole
    simp only [List.length_cons] at this
    rcases hev with ⟨m, hm⟩
    rcases this with ⟨m', hm'⟩
    omega
  have hNnotS : ∀ a b x, J.Adj a b → x ∈ appN J R a → (R a b).head? ≠ some x → x ∉ R a b :=
    fun a b x hab hxa hne hx => hne (hhead a b x hab hx hxa)
  have hNnotS2 : ∀ a b x, J.Adj a b → x ∈ appN J R b → (R a b).getLast? ≠ some x → x ∉ R a b :=
    fun a b x hab hxb hne hx => hne (hlast a b x hab hx hxb)
  have hne : ∀ a b, J.Adj a b → R a b ≠ [] := fun a b hab => (hpath a b hab).1.1
  rcases SPGT.S58.lemma_5_7 G J hJ R hR X hXsub hno with hsat | ⟨b, hb⟩ | ⟨b₁, b₂, hb, hsub⟩ |
      ⟨b₁, b₂, hb, heq⟩ | ⟨b₁, b₂, hb, hodd, heq⟩ | ⟨c₁, c₂, hc₁, hc₂, hnb, -, heq⟩
  · exfalso; apply hnm
    refine ⟨fun ⟨u, v, huv, h⟩ => hy ⟨u, v, huv, h⟩, ?_⟩
    intro u v w huv huw h1 h2
    apply hsat u v w huv huw
    · intro hc; apply h1; intro x hx; exact ((hXmem x).mp (hc hx)).2
    · intro hc; apply h2; intro x hx; exact ((hXmem x).mp (hc hx)).2
  · exact absurd (Or.inl ⟨b, hb⟩) hnl
  · exact absurd (Or.inr ⟨b₁, b₂, hb, hsub⟩) hnl
  · 
    obtain ⟨r₁, hr₁⟩ : ∃ r, (R b₁ b₂).head? = some r := by
      rcases h : R b₁ b₂ with _ | ⟨r, t⟩
      · exact absurd h (hne b₁ b₂ hb)
      · exact ⟨r, rfl⟩
    obtain ⟨r₂, hr₂⟩ : ∃ r, (R b₁ b₂).getLast? = some r := List.getLast?_isSome.mpr (hne b₁ b₂ hb) |> Option.isSome_iff_exists.mp
    refine ⟨y, y, rfl, rfl, Or.inr ⟨b₁, b₂, r₁, r₂, hb, hr₁, hr₂, Or.inl ⟨?_, ?_, ?_⟩⟩⟩
    · intro x hx hxr
      have hxS : x ∉ appS R b₁ b₂ := hNnotS b₁ b₂ x hb hx (by rw [hr₁]; simpa using Ne.symm hxr)
      have : x ∈ X \ appS R b₁ b₂ := by rw [heq]; exact ⟨hx, hxS⟩
      exact ((hXmem x).mp this.1).2
    · obtain ⟨x, hxX, hxN⟩ : ∃ x ∈ X, x ∉ appN J R b₁ := by
        by_contra h; push Not at h; exact hnl (Or.inl ⟨b₁, h⟩)
      have hxS : x ∈ R b₁ b₂ := by
        by_contra hxS
        have : x ∈ X \ appS R b₁ b₂ := ⟨hxX, hxS⟩
        rw [heq] at this; exact hxN this.1
      refine ⟨x, hxS, ?_, ((hXmem x).mp hxX).2⟩
      rintro rfl
      exact hxN ⟨b₂, hb, hr₁⟩
    · intro z hz x hx hxr hzx
      simp only [List.mem_singleton] at hz; subst hz
      have hxX : x ∈ X := (hXmem x).mpr ⟨hx, hzx⟩
      by_cases hxS : x ∈ R b₁ b₂
      · exact Or.inr ⟨rfl, hxS⟩
      · have : x ∈ X \ appS R b₁ b₂ := ⟨hxX, hxS⟩
        rw [heq] at this; exact Or.inl ⟨rfl, this.1⟩
  · 
    obtain ⟨r₁, hr₁⟩ : ∃ r, (R b₁ b₂).head? = some r := by
      rcases h : R b₁ b₂ with _ | ⟨r, t⟩
      · exact absurd h (hne b₁ b₂ hb)
      · exact ⟨r, rfl⟩
    obtain ⟨r₂, hr₂⟩ : ∃ r, (R b₁ b₂).getLast? = some r := List.getLast?_isSome.mpr (hne b₁ b₂ hb) |> Option.isSome_iff_exists.mp
    refine ⟨y, y, rfl, rfl, Or.inr ⟨b₁, b₂, r₁, r₂, hb, hr₁, hr₂, Or.inr (Or.inr (Or.inl ⟨rfl, ?_, ?_, ?_⟩))⟩⟩
    · intro x hx hx1 hx2
      have hxS : x ∉ appS R b₁ b₂ := by
        rcases hx with hx | hx
        · exact hNnotS b₁ b₂ x hb hx (by rw [hr₁]; simpa using Ne.symm hx1)
        · exact hNnotS2 b₁ b₂ x hb hx (by rw [hr₂]; simpa using Ne.symm hx2)
      have : x ∈ X \ appS R b₁ b₂ := by rw [heq]; exact ⟨hx, hxS⟩
      exact ((hXmem x).mp this.1).2
    · intro x hx hyx
      have hxX : x ∈ X := (hXmem x).mpr ⟨hx, hyx⟩
      by_cases hxS : x ∈ R b₁ b₂
      · exact Or.inr (Or.inr hxS)
      · have : x ∈ X \ appS R b₁ b₂ := ⟨hxX, hxS⟩
        rw [heq] at this
        rcases this.1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · obtain ⟨m, hm⟩ := hodd
      exact ⟨m, by omega⟩
  · 
    refine ⟨y, y, rfl, rfl, Or.inl ⟨c₁, c₂, hc₁, hc₂, hnb, ?_, ?_, ?_⟩⟩
    · intro x hx
      have : x ∈ X := by rw [heq]; exact Or.inl hx
      exact ((hXmem x).mp this).2
    · intro x hx
      have : x ∈ X := by rw [heq]; exact Or.inr hx
      exact ((hXmem x).mp this).2
    · intro z hz x hx hzx
      simp only [List.mem_singleton] at hz; subst hz
      have hxX : x ∈ X := (hXmem x).mpr ⟨hx, hzx⟩
      rw [heq] at hxX
      rcases hxX with h | h
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr ⟨rfl, h⟩
