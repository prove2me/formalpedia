-- Prove2me | solution 1 for SPGT.S58.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:21:41.089994+00:00
-- url     : https://prove2.me/submissions/12edb9b7-a091-445f-a2db-5c939e49e2b1

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_83.hex_74.Def_SPGT_S58d
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Theorems.hex_a2.hex_59.Thm_SPGT_S58_lemma_5_7_abs
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
namespace S58hB
noncomputable def ord {W : Type*} [Fintype W] (w : W) : ℕ := (Fintype.equivFin W w : ℕ)
theorem ord_inj {W : Type*} [Fintype W] : Function.Injective (ord (W := W)) :=
  fun _ _ h => (Fintype.equivFin W).injective (Fin.ext h)
noncomputable def pos {W V : Type*} [Fintype W] (R : W → W → List V) (u v : W) (t : ℕ) :
    W ⊕ (W × W × ℕ) :=
  if t = 0 then Sum.inl u else if (R u v).length ≤ t then Sum.inl v
  else if ord u < ord v then Sum.inr (u, v, t) else Sum.inr (v, u, (R u v).length - t)
theorem pos_zero {W V : Type*} [Fintype W] (R : W → W → List V) (u v : W) :
    pos R u v 0 = Sum.inl u := by simp [pos]
theorem pos_ge {W V : Type*} [Fintype W] (R : W → W → List V) (u v : W) (t : ℕ)
    (h0 : t ≠ 0) (h : (R u v).length ≤ t) : pos R u v t = Sum.inl v := by
  simp [pos, h0, h]
theorem pos_lt {W V : Type*} [Fintype W] (R : W → W → List V) (u v : W) (t : ℕ)
    (h0 : t ≠ 0) (h : t < (R u v).length) (ho : ord u < ord v) : pos R u v t = Sum.inr (u, v, t) := by
  simp [pos, h0, Nat.not_le.mpr h, ho]
theorem pos_gt {W V : Type*} [Fintype W] (R : W → W → List V) (u v : W) (t : ℕ)
    (h0 : t ≠ 0) (h : t < (R u v).length) (ho : ¬ ord u < ord v) :
    pos R u v t = Sum.inr (v, u, (R u v).length - t) := by
  simp [pos, h0, Nat.not_le.mpr h, ho]
def Valid {W V : Type*} [Fintype W] (J : SimpleGraph W) (R : W → W → List V) :
    W ⊕ (W × W × ℕ) → Prop
  | Sum.inl _ => True
  | Sum.inr (u, v, t) => J.Adj u v ∧ ord u < ord v ∧ 0 < t ∧ t < (R u v).length
section
variable {W V : Type*} [Fintype W] (J : SimpleGraph W) (R : W → W → List V)
  (hrev : ∀ u v, J.Adj u v → R v u = (R u v).reverse) (hne0 : ∀ u v, J.Adj u v → R u v ≠ [])
include hrev in
theorem len_symm {u v : W} (huv : J.Adj u v) : (R v u).length = (R u v).length := by
  rw [hrev u v huv, List.length_reverse]
theorem ord_ne {u v : W} (huv : J.Adj u v) : ord u ≠ ord v := fun h => huv.ne (ord_inj h)
include hrev in
theorem pos_valid {u v : W} (huv : J.Adj u v) (t : ℕ) : Valid J R (pos R u v t) := by
  have hL := len_symm J R hrev huv
  have hne := ord_ne J huv
  by_cases h0 : t = 0
  · rw [h0, pos_zero]; trivial
  by_cases hl : (R u v).length ≤ t
  · rw [pos_ge R u v t h0 hl]; trivial
  by_cases ho : ord u < ord v
  · rw [pos_lt R u v t h0 (by omega) ho]; exact ⟨huv, ho, by omega, by omega⟩
  · rw [pos_gt R u v t h0 (by omega) ho]; exact ⟨huv.symm, by omega, by omega, by omega⟩
theorem pos_inj {u v : W} (huv : J.Adj u v) {t t' : ℕ} (ht : t ≤ (R u v).length)
    (ht' : t' ≤ (R u v).length) (h : pos R u v t = pos R u v t') : t = t' := by
  have hne : u ≠ v := huv.ne
  unfold pos at h
  by_cases h0 : t = 0 <;> by_cases h0' : t' = 0 <;>
    by_cases hl : (R u v).length ≤ t <;> by_cases hl' : (R u v).length ≤ t' <;>
    by_cases ho : ord u < ord v <;> simp [h0, h0', hl, hl', ho] at h <;>
    first | omega | exact absurd h hne | exact absurd h.symm hne
include hrev hne0 in
theorem pos_rev {u v : W} (huv : J.Adj u v) {t : ℕ} (ht : t ≤ (R u v).length) :
    pos R v u t = pos R u v ((R u v).length - t) := by
  have hL := len_symm J R hrev huv
  have hne := ord_ne J huv
  have h1 : 1 ≤ (R u v).length := List.length_pos_iff.mpr (hne0 u v huv)
  by_cases ht0 : t = 0
  · subst ht0; rw [pos_zero, Nat.sub_zero, pos_ge R u v _ (by omega) le_rfl]
  by_cases htL : (R u v).length ≤ t
  · have : t = (R u v).length := by omega
    subst this; rw [Nat.sub_self, pos_zero, pos_ge R v u _ ht0 (by omega)]
  by_cases ho : ord v < ord u
  · rw [pos_lt R v u t ht0 (by omega) ho, pos_gt R u v _ (by omega) (by omega) (by omega)]
    congr 3; omega
  · rw [pos_gt R v u t ht0 (by omega) ho, pos_lt R u v _ (by omega) (by omega) (by omega), hL]
include hrev in
theorem pos_interior {u v w x : W} (huv : J.Adj u v) (hwx : J.Adj w x) {t t' : ℕ}
    (h0 : 0 < t) (hL : t < (R u v).length) (ht' : t' ≤ (R w x).length)
    (h : pos R u v t = pos R w x t') :
    (w = u ∧ x = v ∧ t' = t) ∨ (w = v ∧ x = u ∧ t' = (R u v).length - t) := by
  have hne1 := ord_ne J huv
  have hne2 := ord_ne J hwx
  have hL1 := len_symm J R hrev huv
  have hL2 := len_symm J R hrev hwx
  by_cases h0' : t' = 0
  · subst h0'; rw [pos_zero] at h
    by_cases ho : ord u < ord v
    · rw [pos_lt R u v t (by omega) hL ho] at h; cases h
    · rw [pos_gt R u v t (by omega) hL ho] at h; cases h
  by_cases hl' : (R w x).length ≤ t'
  · rw [pos_ge R w x t' h0' hl'] at h
    by_cases ho : ord u < ord v
    · rw [pos_lt R u v t (by omega) hL ho] at h; cases h
    · rw [pos_gt R u v t (by omega) hL ho] at h; cases h
  have hlt' : t' < (R w x).length := by omega
  by_cases ho : ord u < ord v <;> by_cases ho' : ord w < ord x
  · rw [pos_lt R u v t (by omega) hL ho, pos_lt R w x t' h0' hlt' ho'] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl, rfl⟩
  · rw [pos_lt R u v t (by omega) hL ho, pos_gt R w x t' h0' hlt' ho'] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h; right; refine ⟨rfl, rfl, ?_⟩; omega
  · rw [pos_gt R u v t (by omega) hL ho, pos_lt R w x t' h0' hlt' ho'] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h; right; refine ⟨rfl, rfl, ?_⟩; omega
  · rw [pos_gt R u v t (by omega) hL ho, pos_gt R w x t' h0' hlt' ho'] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h; left; refine ⟨rfl, rfl, ?_⟩; omega
include hne0 in
theorem pos_inl {u v : W} (huv : J.Adj u v) {t : ℕ} (ht : t ≤ (R u v).length) (z : W) :
    pos R u v t = Sum.inl z ↔ (t = 0 ∧ z = u) ∨ (t = (R u v).length ∧ z = v) := by
  by_cases h0 : t = 0
  · subst h0; rw [pos_zero]; simp only [Sum.inl.injEq, true_and]
    constructor
    · intro h; exact Or.inl h.symm
    · rintro (h | ⟨h1, h2⟩)
      · exact h.symm
      · exfalso; exact hne0 u v huv (List.eq_nil_of_length_eq_zero h1.symm)
  by_cases hl : (R u v).length ≤ t
  · rw [pos_ge R u v t h0 hl]; simp only [Sum.inl.injEq, h0, false_and, false_or]
    constructor
    · intro h; exact ⟨by omega, h.symm⟩
    · rintro ⟨-, h⟩; exact h.symm
  by_cases ho : ord u < ord v
  · rw [pos_lt R u v t h0 (by omega) ho]; simp; omega
  · rw [pos_gt R u v t h0 (by omega) ho]; simp; omega
end
theorem mem_tel {U : Type*} (p : List U) (e : Sym2 U) :
    e ∈ trackEdgeList p ↔ ∃ (i : ℕ) (h : i + 1 < p.length), e = s(p[i], p[i + 1]) := by
  unfold trackEdgeList
  rw [List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    simp only [List.length_zip, List.length_tail] at hi
    refine ⟨i, by omega, ?_⟩
    simp [List.getElem_zip]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(p[i], p[i + 1]), ?_, rfl⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨i, by simp; omega, ?_⟩
    simp [List.getElem_zip]
theorem tel_length {U : Type*} (p : List U) : (trackEdgeList p).length = p.length - 1 := by
  simp [trackEdgeList]
theorem tel_getElem {U : Type*} (p : List U) (i : ℕ) (h : i < (trackEdgeList p).length) :
    (trackEdgeList p)[i] = s(p[i]'(by rw [tel_length] at h; omega), p[i + 1]'(by rw [tel_length] at h; omega)) := by
  simp [trackEdgeList, List.getElem_zip]
theorem mem_tail_dropLast {U : Type*} (p : List U) (z : U) :
    z ∈ p.tail.dropLast ↔ ∃ (i : ℕ) (h : i + 1 < p.length), 0 < i ∧ p[i] = z := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_dropLast, List.length_tail] at hi
    refine ⟨i + 1, by omega, by omega, ?_⟩
    simp
  · rintro ⟨i, hi, h0, rfl⟩
    refine ⟨i - 1, by simp; omega, ?_⟩
    simp only [List.getElem_dropLast, List.getElem_tail]
    congr 1; omega
section
variable {W V : Type*} [Fintype W] (J : SimpleGraph W) (R : W → W → List V)
  (hrev : ∀ u v, J.Adj u v → R v u = (R u v).reverse) (hne0 : ∀ u v, J.Adj u v → R u v ≠ [])
abbrev UU := {z : W ⊕ (W × W × ℕ) // Valid J R z}
open Classical in
noncomputable def PP (u v : W) : List (UU J R) :=
  if h : J.Adj u v then (List.range ((R u v).length + 1)).map
    (fun t => ⟨pos R u v t, pos_valid J R hrev h t⟩) else []
def phi (w : W) : UU J R := ⟨Sum.inl w, trivial⟩
def HH : SimpleGraph (UU J R) := SimpleGraph.fromRel (fun a b => ∃ u v t, J.Adj u v ∧
  t < (R u v).length ∧ a.1 = pos R u v t ∧ b.1 = pos R u v (t + 1))
theorem PP_length {u v : W} (huv : J.Adj u v) : (PP J R hrev u v).length = (R u v).length + 1 := by
  simp [PP, huv]
theorem PP_get {u v : W} (huv : J.Adj u v) (t : ℕ) (ht : t < (PP J R hrev u v).length) :
    ((PP J R hrev u v)[t]).1 = pos R u v t := by
  simp [PP, huv]
theorem PP_mem {u v : W} (huv : J.Adj u v) (z : UU J R) :
    z ∈ PP J R hrev u v ↔ ∃ t, t ≤ (R u v).length ∧ z.1 = pos R u v t := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [PP_length J R hrev huv] at hi
    exact ⟨i, by omega, PP_get J R hrev huv i _⟩
  · rintro ⟨t, ht, hz⟩
    refine ⟨t, by rw [PP_length J R hrev huv]; omega, ?_⟩
    apply Subtype.ext; rw [PP_get J R hrev huv]; exact hz.symm
theorem HH_adj_pos {u v : W} (huv : J.Adj u v) (t : ℕ) (ht : t < (R u v).length) :
    (HH J R).Adj ⟨pos R u v t, pos_valid J R hrev huv t⟩ ⟨pos R u v (t + 1), pos_valid J R hrev huv (t + 1)⟩ := by
  rw [HH, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨u, v, t, huv, ht, rfl, rfl⟩⟩
  intro h
  have := pos_inj J R huv (t := t) (t' := t + 1) (by omega) (by omega) (congrArg Subtype.val h)
  omega
include hne0 in
theorem subdiv : IsSubdivisionVia J (HH J R) (phi J R) (PP J R hrev) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b h; have := congrArg Subtype.val h; simpa [phi] using this
  · intro u v huv
    have hL := PP_length J R hrev huv
    have h1 : 1 ≤ (R u v).length := List.length_pos_iff.mpr (hne0 u v huv)
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro h; rw [h] at hL; simp at hL
    · rw [List.nodup_iff_injective_getElem]
      intro i j hij
      simp only at hij
      have := congrArg Subtype.val hij
      rw [PP_get J R hrev huv, PP_get J R hrev huv] at this
      have hi : (i : ℕ) < (R u v).length + 1 := hL ▸ i.2
      have hj : (j : ℕ) < (R u v).length + 1 := hL ▸ j.2
      exact Fin.ext (pos_inj J R huv (by omega) (by omega) this)
    · rw [List.isChain_iff_getElem]
      intro i hi
      rw [hL] at hi
      have e1 : (PP J R hrev u v)[i] = ⟨pos R u v i, pos_valid J R hrev huv i⟩ :=
        Subtype.ext (PP_get J R hrev huv i _)
      have e2 : (PP J R hrev u v)[i + 1] = ⟨pos R u v (i + 1), pos_valid J R hrev huv (i + 1)⟩ :=
        Subtype.ext (PP_get J R hrev huv (i + 1) _)
      rw [e1, e2]; exact HH_adj_pos J R hrev huv i (by omega)
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      congr 1; apply Subtype.ext; rw [PP_get J R hrev huv]; simp [pos_zero, phi]
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      congr 1; apply Subtype.ext; rw [PP_get J R hrev huv]; simp only [phi]
      rw [hL, Nat.add_sub_cancel, pos_ge R u v _ (by omega) le_rfl]
    · apply List.ext_getElem
      · rw [List.length_reverse, hL, PP_length J R hrev huv.symm, len_symm J R hrev huv]
      · intro i h1' h2'
        rw [List.getElem_reverse]
        apply Subtype.ext
        rw [PP_get J R hrev huv.symm, PP_get J R hrev huv]
        rw [PP_length J R hrev huv.symm, len_symm J R hrev huv] at h1'
        rw [pos_rev J R hrev hne0 huv (by omega), hL, Nat.add_sub_cancel]
    · intro z hz hzr
      obtain ⟨i, hi, h0, rfl⟩ := (mem_tail_dropLast _ _).mp hz
      obtain ⟨w, hw⟩ := hzr
      rw [hL] at hi
      have := congrArg Subtype.val hw
      rw [PP_get J R hrev huv] at this
      simp only [phi] at this
      rcases (pos_inl J R hne0 huv (by omega) w).mp this.symm with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · intro u v w x huv hwx hne z hz hz'
    obtain ⟨i, hi, h0, rfl⟩ := (mem_tail_dropLast _ _).mp hz
    rw [PP_length J R hrev huv] at hi
    obtain ⟨t', ht', heq⟩ := (PP_mem J R hrev hwx _).mp hz'
    rw [PP_get J R hrev huv] at heq
    rcases pos_interior J R hrev huv hwx h0 (by omega) ht' heq with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact hne rfl
    · exact hne Sym2.eq_swap
  · rintro ⟨z, hz⟩
    rcases z with w | ⟨u, v, t⟩
    · exact Or.inl ⟨w, rfl⟩
    · obtain ⟨huv, ho, h0, hL⟩ := hz
      right; refine ⟨u, v, huv, (PP_mem J R hrev huv _).mpr ⟨t, by omega, ?_⟩⟩
      simp only; rw [pos_lt R u v t (by omega) hL ho]
  · intro a b hab
    rw [HH, SimpleGraph.fromRel_adj] at hab
    obtain ⟨-, ⟨u, v, t, huv, ht, ha, hb⟩ | ⟨u, v, t, huv, ht, hb, ha⟩⟩ := hab
    · refine ⟨u, v, huv, ?_⟩
      show _ ∈ trackEdgeList _
      rw [mem_tel]
      refine ⟨t, by rw [PP_length J R hrev huv]; omega, ?_⟩
      congr 1
      · apply Subtype.ext; rw [PP_get J R hrev huv]; exact ha
      · apply Subtype.ext; rw [PP_get J R hrev huv]; exact hb
    · refine ⟨u, v, huv, ?_⟩
      show _ ∈ trackEdgeList _
      rw [mem_tel]
      refine ⟨t, by rw [PP_length J R hrev huv]; omega, ?_⟩
      rw [Sym2.eq_swap]
      congr 1
      · apply Subtype.ext; rw [PP_get J R hrev huv]; exact hb
      · apply Subtype.ext; rw [PP_get J R hrev huv]; exact ha
end
section
variable {W V : Type*} [Fintype W] (J : SimpleGraph W) (R : W → W → List V)
  (hrev : ∀ u v, J.Adj u v → R v u = (R u v).reverse) (hne0 : ∀ u v, J.Adj u v → R u v ≠ [])
def colU (col0 : W → ZMod 2) (z : W ⊕ (W × W × ℕ)) : ZMod 2 :=
  match z with
  | Sum.inl w => col0 w
  | Sum.inr (u, _, t) => col0 u + t
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
include hrev in
theorem colU_pos (col0 : W → ZMod 2)
    (hc : ∀ u v, J.Adj u v → col0 u + col0 v = ((R u v).length : ZMod 2))
    {u v : W} (huv : J.Adj u v) {t : ℕ} (ht : t ≤ (R u v).length) :
    colU col0 (pos R u v t) = col0 u + t := by
  have hcv : col0 v = ((R u v).length : ZMod 2) + col0 u := by
    have := hc u v huv
    linear_combination this - zmod2_add_self (col0 u)
  have hL := len_symm J R hrev huv
  have hne := ord_ne J huv
  by_cases h0 : t = 0
  · subst h0; simp [pos_zero, colU]
  by_cases hl : (R u v).length ≤ t
  · rw [pos_ge R u v t h0 hl]
    have : t = (R u v).length := by omega
    subst this; simp only [colU]; rw [hcv]; ring
  by_cases ho : ord u < ord v
  · rw [pos_lt R u v t h0 (by omega) ho]; rfl
  · rw [pos_gt R u v t h0 (by omega) ho]; simp only [colU]
    rw [hcv, Nat.cast_sub (by omega)]
    linear_combination zmod2_add_self ((R u v).length : ZMod 2) - zmod2_add_self (t : ZMod 2)
include hrev in
theorem colU_proper (col0 : W → ZMod 2)
    (hc : ∀ u v, J.Adj u v → col0 u + col0 v = ((R u v).length : ZMod 2))
    (a b : UU J R) (hab : (HH J R).Adj a b) : colU col0 a.1 ≠ colU col0 b.1 := by
  rw [HH, SimpleGraph.fromRel_adj] at hab
  have key : ∀ u v t, J.Adj u v → t < (R u v).length →
      colU col0 (pos R u v t) ≠ colU col0 (pos R u v (t + 1)) := by
    intro u v t huv ht
    rw [colU_pos J R hrev col0 hc huv (by omega), colU_pos J R hrev col0 hc huv (by omega)]
    push_cast
    intro h
    have : (1 : ZMod 2) = 0 := by linear_combination -h
    exact absurd this (by decide)
  obtain ⟨-, ⟨u, v, t, huv, ht, ha, hb⟩ | ⟨u, v, t, huv, ht, hb, ha⟩⟩ := hab
  · rw [ha, hb]; exact key u v t huv ht
  · rw [ha, hb]; exact (key u v t huv ht).symm
noncomputable def Ends (u v : W) (t : ℕ) : Sym2 (W ⊕ (W × W × ℕ)) := s(pos R u v t, pos R u v (t + 1))
include hrev hne0 in
theorem Ends_flip {u v : W} (huv : J.Adj u v) {t : ℕ} (ht : t < (R u v).length) :
    Ends R v u ((R u v).length - 1 - t) = Ends R u v t ∧
      (R v u)[(R u v).length - 1 - t]? = (R u v)[t]? := by
  constructor
  · unfold Ends
    rw [pos_rev J R hrev hne0 huv (by omega), pos_rev J R hrev hne0 huv (by omega), Sym2.eq_swap]
    congr 2 <;> omega
  · rw [hrev u v huv, List.getElem?_reverse (by omega)]; congr 1; omega
include hrev hne0 in
theorem Ends_eq {u v w x : W} (huv : J.Adj u v) (hwx : J.Adj w x) {t t' : ℕ}
    (ht : t < (R u v).length) (ht' : t' < (R w x).length)
    (h : Ends R u v t = Ends R w x t') :
    (w = u ∧ x = v ∧ t' = t) ∨ (w = v ∧ x = u ∧ t' = (R u v).length - 1 - t) := by
  have hL := len_symm J R hrev huv
  have hint : ∀ s, 0 < s → s < (R u v).length → ∀ s', s' ≤ (R w x).length →
      pos R u v s = pos R w x s' →
      (w = u ∧ x = v ∧ s' = s) ∨ (w = v ∧ x = u ∧ s' = (R u v).length - s) :=
    fun s h0 hs s' hs' hh => pos_interior J R hrev huv hwx h0 hs hs' hh
  unfold Ends at h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases h0 : 0 < t
    · rcases hint t h0 ht t' (by omega) h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, h3⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exfalso; subst h3
        rw [pos_rev J R hrev hne0 huv (by omega)] at h2
        have := pos_inj J R huv (by omega) (by omega) h2; omega
    · have ht0 : t = 0 := by omega
      subst ht0
      by_cases h1L : 1 < (R u v).length
      · rcases hint 1 one_pos h1L (t' + 1) (by omega) h2 with ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩
        · exact Or.inl ⟨rfl, rfl, by omega⟩
        · exfalso
          rw [pos_rev J R hrev hne0 huv (by omega)] at h1
          have := pos_inj J R huv (by omega) (by omega) h1; omega
      · have hL1 : (R u v).length = 1 := by omega
        rw [pos_zero] at h1
        rcases (pos_inl J R hne0 hwx (by omega) u).mp h1.symm with ⟨h3, rfl⟩ | ⟨h3, -⟩
        · subst h3
          rw [pos_ge R u v 1 one_ne_zero (by omega)] at h2
          rcases (pos_inl J R hne0 hwx (by omega) v).mp h2.symm with ⟨h4, -⟩ | ⟨-, rfl⟩
          · omega
          · exact Or.inl ⟨rfl, rfl, rfl⟩
        · omega
  · 
    by_cases h0 : 0 < t
    · rcases hint t h0 ht (t' + 1) (by omega) h1 with ⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩
      · exfalso
        have := pos_inj J R huv (t := t + 1) (t' := t') (by omega) (by omega) (by rw [h2])
        omega
      · right; refine ⟨rfl, rfl, by omega⟩
    · have ht0 : t = 0 := by omega
      subst ht0
      rw [pos_zero] at h1
      rcases (pos_inl J R hne0 hwx (by omega) u).mp h1.symm with ⟨h3, -⟩ | ⟨h3, hux⟩
      · omega
      · have h2' : pos R u v 1 = pos R w x t' := by simpa using h2
        by_cases h1L : 1 < (R u v).length
        · rcases pos_interior J R hrev huv hwx (t := 1) (t' := t') one_pos h1L (by omega) h2'
            with ⟨-, hxv, -⟩ | ⟨hwv, -, h4⟩
          · exact absurd (hux.trans hxv) huv.ne
          · right; refine ⟨hwv, hux.symm, by omega⟩
        · have hL1 : (R u v).length = 1 := by omega
          rw [pos_ge R u v 1 one_ne_zero (by omega)] at h2'
          rcases (pos_inl J R hne0 hwx (by omega) v).mp h2'.symm with ⟨h4, hvw⟩ | ⟨h4, hvx⟩
          · right; refine ⟨hvw.symm, hux.symm, by omega⟩
          · exact absurd (hux.trans hvx.symm) huv.ne
end
section
variable {W V : Type*} [Fintype W] (J : SimpleGraph W) (R : W → W → List V)
  (hrev : ∀ u v, J.Adj u v → R v u = (R u v).reverse) (hne0 : ∀ u v, J.Adj u v → R u v ≠ [])
include hrev hne0 in
theorem orient {u v : W} (huv : J.Adj u v) {t : ℕ} (ht : t < (R u v).length) (c : W)
    (hc : c = u ∨ c = v) : ∃ v₁ t₁, J.Adj c v₁ ∧ t₁ < (R c v₁).length ∧
      Ends R c v₁ t₁ = Ends R u v t ∧ (R c v₁)[t₁]? = (R u v)[t]? ∧ s(c, v₁) = s(u, v) := by
  rcases hc with h | h <;> rw [h]
  · exact ⟨v, t, huv, ht, rfl, rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := Ends_flip J R hrev hne0 huv ht
    refine ⟨u, (R u v).length - 1 - t, huv.symm, ?_, h1, h2, Sym2.eq_swap⟩
    rw [len_symm J R hrev huv]; omega
include hrev in
theorem mem_Ends_inl {u v : W} (huv : J.Adj u v) {t : ℕ} (ht : t < (R u v).length)
    (z : W ⊕ (W × W × ℕ)) (hz : z ∈ Ends R u v t) (w x : W) (hwx : J.Adj w x) {t' : ℕ}
    (ht' : t' < (R w x).length) (hz' : z ∈ Ends R w x t') (hne : s(u, v) ≠ s(w, x)) :
    ∃ c, z = Sum.inl c ∧ (c = u ∨ c = v) ∧ (c = w ∨ c = x) := by
  have key : ∀ s, s ≤ (R u v).length → z = pos R u v s → ∀ s', s' ≤ (R w x).length →
      z = pos R w x s' → ∃ c, z = Sum.inl c ∧ (c = u ∨ c = v) ∧ (c = w ∨ c = x) := by
    intro s hs hzs s' hs' hzs'
    by_cases hint : 0 < s ∧ s < (R u v).length
    · exfalso
      rcases pos_interior J R hrev huv hwx hint.1 hint.2 hs' (hzs.symm.trans hzs') with
        ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · exact hne rfl
      · exact hne Sym2.eq_swap
    · have : s = 0 ∨ s = (R u v).length := by omega
      have hz1 : ∃ c, z = Sum.inl c ∧ (c = u ∨ c = v) := by
        rcases this with rfl | rfl
        · exact ⟨u, by rw [hzs, pos_zero], Or.inl rfl⟩
        · by_cases h0 : (R u v).length = 0
          · exact ⟨u, by rw [hzs, h0, pos_zero], Or.inl rfl⟩
          · exact ⟨v, by rw [hzs, pos_ge R u v _ h0 le_rfl], Or.inr rfl⟩
      obtain ⟨c, rfl, hc⟩ := hz1
      have h2 : pos R w x s' = Sum.inl c := hzs'.symm
      by_cases h0' : s' = 0
      · subst h0'; rw [pos_zero] at h2; cases h2; exact ⟨w, rfl, hc, Or.inl rfl⟩
      by_cases hl' : (R w x).length ≤ s'
      · rw [pos_ge R w x s' h0' hl'] at h2; cases h2; exact ⟨x, rfl, hc, Or.inr rfl⟩
      · by_cases ho : ord w < ord x
        · rw [pos_lt R w x s' h0' (by omega) ho] at h2; cases h2
        · rw [pos_gt R w x s' h0' (by omega) ho] at h2; cases h2
  unfold Ends at hz hz'
  rw [Sym2.mem_iff] at hz hz'
  rcases hz with h | h <;> rcases hz' with h' | h' <;>
    exact key _ (by omega) h _ (by omega) h'
end
section
variable {W V : Type*} [Fintype W] (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
  (hpath : ∀ u v, J.Adj u v → IsInducedPath G (R u v) ∧ R v u = (R u v).reverse)
  (hdisj : ∀ u v w x, J.Adj u v → J.Adj w x → s(u, v) ≠ s(w, x) → ∀ y ∈ R u v, y ∉ R w x)
  (hfar : ∀ u v w x, J.Adj u v → J.Adj w x → u ≠ w → u ≠ x → v ≠ w → v ≠ x →
    ∀ y ∈ R u v, ∀ z ∈ R w x, ¬ G.Adj y z)
  (hnear : ∀ u v w, J.Adj u v → J.Adj u w → v ≠ w → ∀ y ∈ R u v, ∀ z ∈ R u w,
    (G.Adj y z ↔ (R u v).head? = some y ∧ (R u w).head? = some z))
theorem hrevOf (hpath : ∀ u v, J.Adj u v → IsInducedPath G (R u v) ∧ R v u = (R u v).reverse) :
    ∀ u v, J.Adj u v → R v u = (R u v).reverse := fun u v h => (hpath u v h).2
theorem hne0Of (hpath : ∀ u v, J.Adj u v → IsInducedPath G (R u v) ∧ R v u = (R u v).reverse) :
    ∀ u v, J.Adj u v → R u v ≠ [] := fun u v h => (hpath u v h).1.1
include hpath in
theorem same_branch_adj {u v : W} (huv : J.Adj u v) {t t' : ℕ} (ht : t < (R u v).length)
    (ht' : t' < (R u v).length) {y y' : V} (hy : (R u v)[t]? = some y)
    (hy' : (R u v)[t']? = some y') :
    G.Adj y y' ↔ (Ends R u v t ≠ Ends R u v t' ∧
      ∃ z, z ∈ Ends R u v t ∧ z ∈ Ends R u v t') := by
  have hrev := hrevOf J G R hpath
  have hne0 := hne0Of J G R hpath
  have hP := (hpath u v huv).1
  rw [List.getElem?_eq_some_iff] at hy hy'
  obtain ⟨_, rfl⟩ := hy; obtain ⟨_, rfl⟩ := hy'
  have hadj : G.Adj (R u v)[t] (R u v)[t'] ↔ (t + 1 = t' ∨ t' + 1 = t) := hP.2.2 ⟨t, ht⟩ ⟨t', ht'⟩
  rw [hadj]
  have hEq : Ends R u v t = Ends R u v t' ↔ t = t' := by
    constructor
    · intro h
      rcases Ends_eq J R hrev hne0 huv huv ht ht' h with ⟨-, -, h'⟩ | ⟨h', -, -⟩
      · exact h'.symm
      · exact absurd h' huv.ne
    · rintro rfl; rfl
  have hcom : (∃ z, z ∈ Ends R u v t ∧ z ∈ Ends R u v t') ↔
      (t = t' ∨ t = t' + 1 ∨ t + 1 = t' ∨ t + 1 = t' + 1) := by
    unfold Ends
    simp only [Sym2.mem_iff]
    constructor
    · rintro ⟨z, h1, h2⟩
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;>
        have := pos_inj J R huv (by omega) (by omega) h2 <;> omega
    · rintro (h | h | h | h)
      · exact ⟨_, Or.inl rfl, Or.inl (by rw [h])⟩
      · exact ⟨_, Or.inl rfl, Or.inr (by rw [h])⟩
      · exact ⟨_, Or.inr rfl, Or.inl (by rw [h])⟩
      · exact ⟨_, Or.inr rfl, Or.inr (by rw [h])⟩
  rw [hcom, Ne, hEq]
  omega
include hpath hdisj hfar hnear in
theorem edge_adj {u v w x : W} (huv : J.Adj u v) (hwx : J.Adj w x) {t t' : ℕ}
    (ht : t < (R u v).length) (ht' : t' < (R w x).length) {y y' : V}
    (hy : (R u v)[t]? = some y) (hy' : (R w x)[t']? = some y') :
    G.Adj y y' ↔ (Ends R u v t ≠ Ends R w x t' ∧
      ∃ z, z ∈ Ends R u v t ∧ z ∈ Ends R w x t') := by
  have hrev := hrevOf J G R hpath
  have hne0 := hne0Of J G R hpath
  by_cases hs : s(u, v) = s(w, x)
  · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact same_branch_adj J G R hpath huv ht ht' hy hy'
    · obtain ⟨h1, h2⟩ := Ends_flip J R hrev hne0 hwx ht'
      rw [← h1]
      rw [← h2] at hy'
      have hl := len_symm J R hrev hwx
      exact same_branch_adj J G R hpath huv ht (by omega) hy hy'
  · 
    have hEne : Ends R u v t ≠ Ends R w x t' := by
      intro h
      rcases Ends_eq J R hrev hne0 huv hwx ht ht' h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · exact hs rfl
      · exact hs Sym2.eq_swap
    have hyR : y ∈ R u v := List.mem_of_getElem? hy
    have hyR' : y' ∈ R w x := List.mem_of_getElem? hy'
    by_cases hcv : ∃ c, (c = u ∨ c = v) ∧ (c = w ∨ c = x)
    · obtain ⟨c, hc1, hc2⟩ := hcv
      obtain ⟨v₁, t₁, hcv₁, ht₁, hE₁, hR₁, hs₁⟩ := orient J R hrev hne0 huv ht c hc1
      obtain ⟨v₂, t₂, hcv₂, ht₂, hE₂, hR₂, hs₂⟩ := orient J R hrev hne0 hwx ht' c hc2
      rw [← hE₁, ← hE₂]
      rw [← hR₁] at hy; rw [← hR₂] at hy'
      have hv12 : v₁ ≠ v₂ := by
        rintro rfl; exact hs (hs₁.symm.trans hs₂)
      have hy1 : y ∈ R c v₁ := List.mem_of_getElem? hy
      have hy2 : y' ∈ R c v₂ := List.mem_of_getElem? hy'
      rw [hnear c v₁ v₂ hcv₁ hcv₂ hv12 y hy1 y' hy2]
      have hhead : ∀ v₀ t₀ y₀, J.Adj c v₀ → (R c v₀)[t₀]? = some y₀ →
          ((R c v₀).head? = some y₀ ↔ t₀ = 0) := by
        intro v₀ t₀ y₀ hcv₀ hy₀
        have hnd := (hpath c v₀ hcv₀).1.2.1
        rw [List.head?_eq_getElem?]
        constructor
        · intro h
          rw [List.getElem?_eq_some_iff] at h hy₀
          obtain ⟨h0, e0⟩ := h; obtain ⟨h1, e1⟩ := hy₀
          exact ((List.Nodup.getElem_inj_iff hnd).mp (e0.trans e1.symm)).symm
        · rintro rfl; exact hy₀
      rw [hhead v₁ t₁ y hcv₁ hy, hhead v₂ t₂ y' hcv₂ hy']
      have hmemc : ∀ v₀ t₀, J.Adj c v₀ → t₀ < (R c v₀).length →
          (Sum.inl c ∈ Ends R c v₀ t₀ ↔ t₀ = 0) := by
        intro v₀ t₀ hcv₀ ht₀
        have hne := hcv₀.ne
        have e1 : pos R c v₀ t₀ = Sum.inl c ↔ t₀ = 0 := by
          rw [pos_inl J R hne0 hcv₀ (by omega)]
          constructor
          · rintro (⟨h, -⟩ | ⟨-, h⟩)
            · exact h
            · exact absurd h hne
          · intro h; exact Or.inl ⟨h, rfl⟩
        have e2 : pos R c v₀ (t₀ + 1) = Sum.inl c ↔ False := by
          rw [pos_inl J R hne0 hcv₀ (by omega)]
          constructor
          · rintro (⟨h, -⟩ | ⟨-, h⟩)
            · omega
            · exact hne h
          · intro h; exact h.elim
        unfold Ends; rw [Sym2.mem_iff]
        rw [show (Sum.inl c = pos R c v₀ t₀) ↔ (pos R c v₀ t₀ = Sum.inl c) from eq_comm,
          show (Sum.inl c = pos R c v₀ (t₀ + 1)) ↔ (pos R c v₀ (t₀ + 1) = Sum.inl c) from eq_comm,
          e1, e2, or_false]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by rw [hE₁, hE₂]; exact hEne, Sum.inl c, (hmemc v₁ t₁ hcv₁ ht₁).mpr h1,
          (hmemc v₂ t₂ hcv₂ ht₂).mpr h2⟩
      · rintro ⟨-, z, hz1, hz2⟩
        have hs12 : s(c, v₁) ≠ s(c, v₂) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩
          · exact hv12 h
          · exact hcv₁.ne h.symm
        obtain ⟨c', rfl, hc1', hc2'⟩ := mem_Ends_inl J R hrev hcv₁ ht₁ z hz1 c v₂ hcv₂ ht₂ hz2 hs12
        have hcc : c' = c := by
          rcases hc1' with h | h
          · exact h
          · rcases hc2' with h' | h'
            · exact h'
            · exact absurd (h.symm.trans h') hv12
        subst hcc
        exact ⟨(hmemc v₁ t₁ hcv₁ ht₁).mp hz1, (hmemc v₂ t₂ hcv₂ ht₂).mp hz2⟩
    · push Not at hcv
      have hfar' : ¬ G.Adj y y' := hfar u v w x huv hwx (hcv u (Or.inl rfl)).1
        (hcv u (Or.inl rfl)).2 (hcv v (Or.inr rfl)).1 (hcv v (Or.inr rfl)).2 y hyR y' hyR'
      simp only [hfar', false_iff, not_and, not_exists]
      intro _ z hz1 hz2
      obtain ⟨c, -, hc1, hc2⟩ := mem_Ends_inl J R hrev huv ht z hz1 w x hwx ht' hz2 hs
      have := hcv c hc1
      rcases hc2 with h | h
      · exact this.1 h
      · exact this.2 h
end
section
variable {W V : Type*} [Fintype W] (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
  (hpath : ∀ u v, J.Adj u v → IsInducedPath G (R u v) ∧ R v u = (R u v).reverse)
  (hdisj : ∀ u v w x, J.Adj u v → J.Adj w x → s(u, v) ≠ s(w, x) → ∀ y ∈ R u v, y ∉ R w x)
include hpath in
theorem rep_unique {u v w x : W} (huv : J.Adj u v) (hwx : J.Adj w x) {t t' : ℕ}
    (ht : t < (R u v).length) (ht' : t' < (R w x).length) (h : Ends R u v t = Ends R w x t') :
    (R u v)[t]? = (R w x)[t']? := by
  have hrev := hrevOf J G R hpath
  have hne0 := hne0Of J G R hpath
  rcases Ends_eq J R hrev hne0 huv hwx ht ht' h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rfl
  · exact (Ends_flip J R hrev hne0 huv ht).2.symm
include hpath hdisj in
theorem rep_inj {u v w x : W} (huv : J.Adj u v) (hwx : J.Adj w x) {t t' : ℕ}
    (ht : t < (R u v).length) (ht' : t' < (R w x).length) {y : V}
    (hy : (R u v)[t]? = some y) (hy' : (R w x)[t']? = some y) : Ends R u v t = Ends R w x t' := by
  have hrev := hrevOf J G R hpath
  have hne0 := hne0Of J G R hpath
  have hs : s(u, v) = s(w, x) := by
    by_contra hne
    exact hdisj u v w x huv hwx hne y (List.mem_of_getElem? hy) (List.mem_of_getElem? hy')
  have nd : ∀ a b, J.Adj a b → ∀ i j : ℕ, (R a b)[i]? = some y → (R a b)[j]? = some y → i = j := by
    intro a b hab i j hi hj
    rw [List.getElem?_eq_some_iff] at hi hj
    obtain ⟨hi1, e1⟩ := hi; obtain ⟨hj1, e2⟩ := hj
    exact (List.Nodup.getElem_inj_iff (hpath a b hab).1.2.1).mp (e1.trans e2.symm)
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [nd u v huv t t' hy hy']
  · obtain ⟨h1, h2⟩ := Ends_flip J R hrev hne0 huv ht
    rw [← h1, nd v u hwx t' _ hy' (h2.trans hy)]
theorem memN_head (hdisj : ∀ u v w x, J.Adj u v → J.Adj w x → s(u, v) ≠ s(w, x) → ∀ y ∈ R u v, y ∉ R w x)
    {u v : W} (huv : J.Adj u v) {y : V} (hy : y ∈ R u v) (hN : y ∈ appN J R u) :
    (R u v).head? = some y := by
  obtain ⟨w, huw, hh⟩ := hN
  by_cases hvw : v = w
  · subst hvw; exact hh
  · exfalso
    have hne : s(u, v) ≠ s(u, w) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
      · exact hvw h
      · exact huw.ne h
    exact hdisj u v u w huv huw hne y hy (List.mem_of_head? hh)
include hpath in
theorem head_appN {u v : W} (huv : J.Adj u v) {y : V} (hy : (R u v)[0]? = some y) :
    y ∈ appN J R u := ⟨v, huv, by rw [List.head?_eq_getElem?]; exact hy⟩
include hpath in
theorem last_appN {u v : W} (huv : J.Adj u v) {y : V}
    (hy : (R u v)[(R u v).length - 1]? = some y) : y ∈ appN J R v := by
  refine ⟨u, huv.symm, ?_⟩
  rw [(hpath u v huv).2, List.head?_reverse, List.getLast?_eq_getElem?]; exact hy
theorem track_to_path {U : Type*} (H : SimpleGraph U) (f : Sym2 U → V)
    (hA : ∀ a b c d, H.Adj a b → H.Adj c d →
      (G.Adj (f s(a, b)) (f s(c, d)) ↔ s(a, b) ≠ s(c, d) ∧ (a = c ∨ a = d ∨ b = c ∨ b = d)))
    (hB : ∀ a b c d, H.Adj a b → H.Adj c d → f s(a, b) = f s(c, d) → s(a, b) = s(c, d))
    (p : List U) (hp : IsTrack H p) (h2 : 2 ≤ p.length) :
    IsInducedPath G ((trackEdgeList p).map f) := by
  obtain ⟨-, hnd, hch⟩ := hp
  rw [List.isChain_iff_getElem] at hch
  have hlen : ((trackEdgeList p).map f).length = p.length - 1 := by
    rw [List.length_map, tel_length]
  have hget : ∀ i (hi : i < ((trackEdgeList p).map f).length),
      ((trackEdgeList p).map f)[i] = f s(p[i]'(by rw [hlen] at hi; omega),
        p[i + 1]'(by rw [hlen] at hi; omega)) := by
    intro i hi
    rw [List.getElem_map, tel_getElem]
  have hinj : ∀ i j (hi : i + 1 < p.length) (hj : j + 1 < p.length),
      s(p[i], p[i + 1]) = s(p[j], p[j + 1]) → i = j := by
    intro i j hi hj h
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact (List.Nodup.getElem_inj_iff hnd).mp h1
    · have e1 := (List.Nodup.getElem_inj_iff hnd).mp h1
      have e2 := (List.Nodup.getElem_inj_iff hnd).mp h2
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro h; have := congrArg List.length h; rw [hlen] at this; simp at this; omega
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only at hij
    rw [hget, hget] at hij
    have hi' : i + 1 < p.length := by rw [hlen] at hi; omega
    have hj' : j + 1 < p.length := by rw [hlen] at hj; omega
    exact Fin.ext (hinj i j hi' hj' (hB _ _ _ _ (hch i hi') (hch j hj') hij))
  · intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [List.get_eq_getElem]
    rw [hget, hget]
    have hi' : i + 1 < p.length := by rw [hlen] at hi; omega
    have hj' : j + 1 < p.length := by rw [hlen] at hj; omega
    rw [hA _ _ _ _ (hch i hi') (hch j hj')]
    have hne : s(p[i], p[i + 1]) ≠ s(p[j], p[j + 1]) ↔ i ≠ j := by
      constructor
      · intro h e; subst e; exact h rfl
      · intro h e; exact h (hinj i j hi' hj' e)
    rw [hne]
    have g := fun a b (ha : a < p.length) (hb : b < p.length) =>
      (List.Nodup.getElem_inj_iff hnd (i := a) (hi := ha) (j := b) (hj := hb))
    rw [g, g, g, g]
    omega
end
theorem map_val_inj {α : Type*} {P : α → Prop} {e e' : Sym2 {a // P a}}
    (h : e.map Subtype.val = e'.map Subtype.val) : e = e' :=
  Sym2.map.injective Subtype.val_injective h
theorem mem_map_val {α : Type*} {P : α → Prop} (c : {a // P a}) (e : Sym2 {a // P a}) :
    c ∈ e ↔ c.1 ∈ e.map Subtype.val := by
  rw [Sym2.mem_map]
  constructor
  · intro h; exact ⟨c, h, rfl⟩
  · rintro ⟨a, ha, h⟩; rwa [← Subtype.ext h]
section
variable {W V : Type*} [Fintype W] (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
def EdgeRep (e : Sym2 (UU J R)) (y : V) : Prop :=
  ∃ u v t, J.Adj u v ∧ t < (R u v).length ∧ e.map Subtype.val = Ends R u v t ∧ (R u v)[t]? = some y
variable (hpath : ∀ u v, J.Adj u v → IsInducedPath G (R u v) ∧ R v u = (R u v).reverse)
  (hdisj : ∀ u v w x, J.Adj u v → J.Adj w x → s(u, v) ≠ s(w, x) → ∀ y ∈ R u v, y ∉ R w x)
  (hfar : ∀ u v w x, J.Adj u v → J.Adj w x → u ≠ w → u ≠ x → v ≠ w → v ≠ x →
    ∀ y ∈ R u v, ∀ z ∈ R w x, ¬ G.Adj y z)
  (hnear : ∀ u v w, J.Adj u v → J.Adj u w → v ≠ w → ∀ y ∈ R u v, ∀ z ∈ R u w,
    (G.Adj y z ↔ (R u v).head? = some y ∧ (R u w).head? = some z))
theorem ed_rep {u v : W} (huv : J.Adj u v) {t : ℕ} (ht : t < (R u v).length)
    (hrev : ∀ u v, J.Adj u v → R v u = (R u v).reverse) :
    EdgeRep J R s(⟨pos R u v t, pos_valid J R hrev huv t⟩, ⟨pos R u v (t + 1), pos_valid J R hrev huv (t + 1)⟩)
      (R u v)[t] :=
  ⟨u, v, t, huv, ht, by simp [Ends], List.getElem?_eq_getElem ht⟩
theorem HH_rep (hrev : ∀ u v, J.Adj u v → R v u = (R u v).reverse) {a b : UU J R}
    (hab : (HH J R).Adj a b) : ∃ y, EdgeRep J R s(a, b) y := by
  rw [HH, SimpleGraph.fromRel_adj] at hab
  rcases hab.2 with ⟨u, v, t, huv, ht, ha, hb⟩ | ⟨u, v, t, huv, ht, hb, ha⟩
  · exact ⟨(R u v)[t], u, v, t, huv, ht, by simp [Ends, ha, hb], List.getElem?_eq_getElem ht⟩
  · exact ⟨(R u v)[t], u, v, t, huv, ht, by simp [Ends, ha, hb, Sym2.eq_swap],
      List.getElem?_eq_getElem ht⟩
theorem rep_edge (hrev : ∀ u v, J.Adj u v → R v u = (R u v).reverse) {e : Sym2 (UU J R)} {y : V}
    (h : EdgeRep J R e y) : e ∈ (HH J R).edgeSet := by
  obtain ⟨u, v, t, huv, ht, he, -⟩ := h
  have : e = s(⟨pos R u v t, pos_valid J R hrev huv t⟩, ⟨pos R u v (t + 1), pos_valid J R hrev huv (t + 1)⟩) :=
    map_val_inj (by rw [he]; simp [Ends])
  rw [this]; exact HH_adj_pos J R hrev huv t ht
theorem rep_app {e : Sym2 (UU J R)} {y : V} (h : EdgeRep J R e y) : y ∈ appVerts J R := by
  obtain ⟨u, v, t, huv, ht, -, hy⟩ := h
  exact ⟨u, v, huv, List.mem_of_getElem? hy⟩
include hpath in
theorem rep_uniq {e : Sym2 (UU J R)} {y y' : V} (h : EdgeRep J R e y) (h' : EdgeRep J R e y') :
    y = y' := by
  obtain ⟨u, v, t, huv, ht, he, hy⟩ := h
  obtain ⟨w, x, t', hwx, ht', he', hy'⟩ := h'
  have := rep_unique J G R hpath huv hwx ht ht' (he.symm.trans he')
  rw [hy, hy'] at this; exact Option.some_inj.mp this
include hpath hdisj in
theorem rep_inj' {e e' : Sym2 (UU J R)} {y : V} (h : EdgeRep J R e y) (h' : EdgeRep J R e' y) :
    e = e' := by
  obtain ⟨u, v, t, huv, ht, he, hy⟩ := h
  obtain ⟨w, x, t', hwx, ht', he', hy'⟩ := h'
  exact map_val_inj (by rw [he, he']; exact rep_inj J G R hpath hdisj huv hwx ht ht' hy hy')
theorem rep_exists (hrev : ∀ u v, J.Adj u v → R v u = (R u v).reverse) {y : V}
    (hy : y ∈ appVerts J R) : ∃ e, EdgeRep J R e y := by
  obtain ⟨u, v, huv, hm⟩ := hy
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hm
  exact ⟨_, ed_rep J R huv ht hrev⟩
include hpath hdisj hfar hnear in
theorem rep_adj {e e' : Sym2 (UU J R)} {y y' : V} (h : EdgeRep J R e y) (h' : EdgeRep J R e' y') :
    G.Adj y y' ↔ (e ≠ e' ∧ ∃ z, z ∈ e ∧ z ∈ e') := by
  obtain ⟨u, v, t, huv, ht, he, hy⟩ := h
  obtain ⟨w, x, t', hwx, ht', he', hy'⟩ := h'
  rw [edge_adj J G R hpath hdisj hfar hnear huv hwx ht ht' hy hy', ← he, ← he']
  apply and_congr
  · exact not_congr ⟨map_val_inj, fun h => by rw [h]⟩
  · constructor
    · rintro ⟨z, hz, hz'⟩
      obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hz
      exact ⟨a, ha, (mem_map_val a e').mpr hz'⟩
    · rintro ⟨z, hz, hz'⟩
      exact ⟨z.1, (mem_map_val z e).mp hz, (mem_map_val z e').mp hz'⟩
end
def Tr {W : Type*} : W ⊕ (W × W × ℕ) → W ⊕ (W × W × ℕ)
  | Sum.inl w => Sum.inl w
  | Sum.inr (u, v, t) => Sum.inr (u, v, t - 1)
section
variable {W V : Type*} [Fintype W] (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
  (hpath : ∀ u v, J.Adj u v → IsInducedPath G (R u v) ∧ R v u = (R u v).reverse)
  (hdisj : ∀ u v w x, J.Adj u v → J.Adj w x → s(u, v) ≠ s(w, x) → ∀ y ∈ R u v, y ∉ R w x)
include hpath hdisj in
theorem incN {e : Sym2 (UU J R)} {y : V} (h : EdgeRep J R e y) (b : W) :
    phi J R b ∈ e ↔ y ∈ appN J R b := by
  have hrev := hrevOf J G R hpath
  have hne0 := hne0Of J G R hpath
  constructor
  · obtain ⟨u, v, t, huv, ht, he, hy⟩ := h
    intro hb
    rw [mem_map_val, he] at hb
    simp only [phi, Ends, Sym2.mem_iff] at hb
    rcases hb with hb | hb
    · rw [eq_comm, pos_inl J R hne0 huv (by omega)] at hb
      rcases hb with ⟨rfl, rfl⟩ | ⟨h1, -⟩
      · exact head_appN J G R hpath huv hy
      · omega
    · rw [eq_comm, pos_inl J R hne0 huv (by omega)] at hb
      rcases hb with ⟨h1, -⟩ | ⟨h1, rfl⟩
      · omega
      · exact last_appN J G R hpath huv (by rw [show (R u b).length - 1 = t by omega]; exact hy)
  · rintro ⟨x, hbx, hh⟩
    have hL : 0 < (R b x).length := List.length_pos_iff.mpr (hne0 b x hbx)
    have hy0 : (R b x)[0] = y := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hL] at hh; exact Option.some_inj.mp hh
    have h2 := ed_rep J R hbx hL hrev
    rw [hy0] at h2
    rw [rep_inj' J G R hpath hdisj h h2]
    apply Sym2.mem_iff.mpr
    left
    exact Subtype.ext (pos_zero R b x).symm
include hpath hdisj in
theorem rep_ends {e : Sym2 (UU J R)} {y : V} (h : EdgeRep J R e y) {u v : W} (huv : J.Adj u v)
    {t : ℕ} (ht : t < (R u v).length) (hy : (R u v)[t]? = some y) : e.map Subtype.val = Ends R u v t := by
  obtain ⟨w, x, s, hwx, hs, he, hy'⟩ := h
  rw [he]; exact rep_inj J G R hpath hdisj hwx huv hs ht hy' hy
include hpath hdisj in
theorem incS {e : Sym2 (UU J R)} {y : V} (h : EdgeRep J R e y) {u v : W} (huv : J.Adj u v) :
    e ∈ trackEdges (PP J R (hrevOf J G R hpath) u v) ↔ y ∈ R u v := by
  have hrev := hrevOf J G R hpath
  constructor
  · intro hm
    obtain ⟨i, hi, rfl⟩ := (mem_tel _ _).mp hm
    rw [PP_length J R hrev huv] at hi
    have h2 : EdgeRep J R s((PP J R hrev u v)[i], (PP J R hrev u v)[i + 1]) (R u v)[i] :=
      ⟨u, v, i, huv, by omega, by simp [Ends, PP_get J R hrev huv], List.getElem?_eq_getElem _⟩
    rw [rep_uniq J G R hpath h h2]; exact List.getElem_mem _
  · intro hm
    obtain ⟨i, hi, hiy⟩ := List.mem_iff_getElem.mp hm
    have he := rep_ends J G R hpath hdisj h huv hi (by rw [List.getElem?_eq_getElem hi, hiy])
    show e ∈ trackEdgeList _
    rw [mem_tel]
    refine ⟨i, by rw [PP_length J R hrev huv]; omega, map_val_inj ?_⟩
    rw [he]; simp [Ends, PP_get J R hrev huv]
include hpath hdisj in
theorem incC {e : Sym2 (UU J R)} {y : V} (h : EdgeRep J R e y) (c : UU J R) :
    c ∈ e ↔ y ∈ HDelta J R (Tr c.1) := by
  have hrev := hrevOf J G R hpath
  have hne0 := hne0Of J G R hpath
  obtain ⟨z, hz⟩ := c
  cases z with
  | inl w =>
    exact incN J G R hpath hdisj h w
  | inr q =>
    obtain ⟨u, v, t⟩ := q
    obtain ⟨huv, ho, h0, htL⟩ := hz
    have hc : pos R u v t = Sum.inr (u, v, t) := pos_lt R u v t (by omega) htL ho
    simp only [Tr, HDelta, Set.mem_setOf_eq]
    rw [show t - 1 + 1 = t by omega]
    constructor
    · intro hm
      rw [mem_map_val] at hm
      obtain ⟨w, x, s, hwx, hs, he, hy⟩ := h
      rw [he] at hm
      simp only [Ends, Sym2.mem_iff] at hm
      rcases hm with hm | hm
      · rw [← hc] at hm
        rcases pos_interior J R hrev huv hwx (by omega) htL (by omega) hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · right; rw [h1, h2, h3] at hy; exact hy
        · left; rw [h1, h2, h3] at hy
          have := (Ends_flip J R hrev hne0 huv (t := t - 1) (by omega)).2
          rw [show (R u v).length - 1 - (t - 1) = (R u v).length - t by omega] at this
          rw [← this]; exact hy
      · rw [← hc] at hm
        rcases pos_interior J R hrev huv hwx (by omega) htL (by omega) hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · left; rw [h1, h2, show s = t - 1 by omega] at hy; exact hy
        · right; rw [h1, h2, show s = (R u v).length - 1 - t by omega] at hy
          rw [← (Ends_flip J R hrev hne0 huv (t := t) htL).2]; exact hy
    · intro hm
      rw [mem_map_val]
      rcases hm with hm | hm
      · rw [rep_ends J G R hpath hdisj h huv (t := t - 1) (by omega) hm]
        simp only [Ends, Sym2.mem_iff]
        right; rw [show t - 1 + 1 = t by omega, hc]
      · rw [rep_ends J G R hpath hdisj h huv htL hm]
        simp only [Ends, Sym2.mem_iff]
        left; rw [hc]
theorem Tr_isH (c : UU J R) : IsHVertex J R (Tr c.1) := by
  obtain ⟨z, hz⟩ := c
  cases z with
  | inl w => trivial
  | inr q =>
    obtain ⟨u, v, t⟩ := q
    obtain ⟨huv, ho, h0, htL⟩ := hz
    exact ⟨huv, by omega⟩
theorem Tr_app (c : UU J R) {y : V} (hy : y ∈ HDelta J R (Tr c.1)) : y ∈ appVerts J R := by
  obtain ⟨z, hz⟩ := c
  cases z with
  | inl w =>
    obtain ⟨x, hwx, hh⟩ := hy
    exact ⟨w, x, hwx, List.mem_of_head? hh⟩
  | inr q =>
    obtain ⟨u, v, t⟩ := q
    obtain ⟨huv, ho, h0, htL⟩ := hz
    rcases hy with hy | hy
    · exact ⟨u, v, huv, List.mem_of_getElem? hy⟩
    · exact ⟨u, v, huv, List.mem_of_getElem? hy⟩
include hpath in
theorem Tr_branch (c : UU J R) {a b : W} (hab : J.Adj a b) (hc : HOnBranch (Tr c.1) a b) :
    c ∈ PP J R (hrevOf J G R hpath) a b := by
  have hrev := hrevOf J G R hpath
  have hne0 := hne0Of J G R hpath
  rw [PP_mem J R hrev hab]
  obtain ⟨z, hz⟩ := c
  cases z with
  | inl w =>
    rcases hc with rfl | rfl
    · exact ⟨0, by omega, (pos_zero R w b).symm⟩
    · have hL : 0 < (R a w).length := List.length_pos_iff.mpr (hne0 a w hab)
      exact ⟨(R a w).length, le_refl _, (pos_ge R a w _ (by omega) le_rfl).symm⟩
  | inr q =>
    obtain ⟨u, v, t⟩ := q
    obtain ⟨huv, ho, h0, htL⟩ := hz
    have hc' : pos R u v t = Sum.inr (u, v, t) := pos_lt R u v t (by omega) htL ho
    simp only [Tr, HOnBranch] at hc
    rcases Sym2.eq_iff.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact ⟨t, by omega, hc'.symm⟩
    · rw [← h1, ← h2]
      refine ⟨(R u v).length - t, by rw [len_symm J R hrev huv]; omega, ?_⟩
      rw [pos_rev J R hrev hne0 huv (by omega), show (R u v).length - ((R u v).length - t) = t by omega, hc']
theorem Tr_hcol (col : W → ZMod 2) (c : UU J R) : SPGT.S58.hcol col (Tr c.1) = colU col c.1 := by
  obtain ⟨z, hz⟩ := c
  cases z with
  | inl w => rfl
  | inr q =>
    obtain ⟨u, v, t⟩ := q
    obtain ⟨huv, ho, h0, htL⟩ := hz
    simp only [Tr, SPGT.S58.hcol, colU]
    rw [show t - 1 + 1 = t by omega]
end
end S58hB
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
namespace S58hB
theorem exists_four {α : Type*} (a b c d : α) :
    (∃ z, (z = a ∨ z = b) ∧ (z = c ∨ z = d)) ↔ (a = c ∨ a = d ∨ b = c ∨ b = d) := by
  constructor
  · rintro ⟨z, h1 | h1, h2 | h2⟩ <;> subst h1 <;> subst h2 <;> simp
  · rintro (h | h | h | h)
    · exact ⟨a, Or.inl rfl, Or.inl h⟩
    · exact ⟨a, Or.inl rfl, Or.inr h⟩
    · exact ⟨b, Or.inr rfl, Or.inl h⟩
    · exact ⟨b, Or.inr rfl, Or.inr h⟩
theorem colU_shift {W : Type*} (col col0 : W → ZMod 2) (hd : ∀ a b, col a - col0 a = col b - col0 b)
    (z : W ⊕ (W × W × ℕ)) (w0 : W) : colU col z = colU col0 z + (col w0 - col0 w0) := by
  cases z with
  | inl w => simp only [colU]; rw [← hd w w0]; ring
  | inr q =>
    obtain ⟨u, v, t⟩ := q
    simp only [colU]; rw [← hd u w0]; ring
end S58hB
open S58hB in
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (X : Set V)
    (hX : X ⊆ appVerts J R)
    (hno : ∀ Q : List V, IsInducedPath G Q → (∀ z ∈ Q, z ∈ appVerts J R) → Even Q.length →
      4 ≤ Q.length → ∀ a b, Q.head? = some a → Q.getLast? = some b → a ∈ X → b ∈ X →
      ∃ z ∈ Q.tail.dropLast, z ∈ X) :
    Saturates J (appS R) (appN J R) X ∨
    (∃ b, X ⊆ appN J R b) ∨
    (∃ b₁ b₂, J.Adj b₁ b₂ ∧ X ⊆ appS R b₁ b₂) ∨
    (∃ b₁ b₂, J.Adj b₁ b₂ ∧ X \ appS R b₁ b₂ = appN J R b₁ \ appS R b₁ b₂) ∨
    (∃ b₁ b₂, J.Adj b₁ b₂ ∧ Odd (R b₁ b₂).length ∧
      X \ appS R b₁ b₂ = (appN J R b₁ ∪ appN J R b₂) \ appS R b₁ b₂) ∨
    (∃ c₁ c₂, IsHVertex J R c₁ ∧ IsHVertex J R c₂ ∧
      ¬ (∃ a b, J.Adj a b ∧ HOnBranch c₁ a b ∧ HOnBranch c₂ a b) ∧
      (∀ col : W → ZMod 2, (∀ u v, J.Adj u v → col u + col v = ((R u v).length : ZMod 2)) →
        SPGT.S58.hcol col c₁ ≠ SPGT.S58.hcol col c₂) ∧
      X = HDelta J R c₁ ∪ HDelta J R c₂) := by
  obtain ⟨hpath, hdisj, hfar, hnear, col0, hcol0⟩ := hR
  have hrev := hrevOf J G R hpath
  have hne0 := hne0Of J G R hpath
  have hfin : Finite (UU J R) := by
    let g : UU J R → W ⊕ (W × W × Fin (Fintype.card V + 1)) := fun z =>
      Sum.map id (fun q => (q.1, q.2.1, (⟨min q.2.2 (Fintype.card V), by omega⟩ : Fin _))) z.1
    refine Finite.of_injective g ?_
    rintro ⟨w | ⟨u, v, t⟩, hz⟩ ⟨w' | ⟨u', v', t'⟩, hz'⟩ h
    · apply Subtype.ext; simpa [g] using h
    · simp [g] at h
    · simp [g] at h
    · apply Subtype.ext
      simp only [g, Sum.map_inr, id, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨huv, -, -, htL⟩ := hz
      obtain ⟨huv', -, -, htL'⟩ := hz'
      have l1 := (hpath u v huv).1.2.1.length_le_card
      have l2 := (hpath u' v' huv').1.2.1.length_le_card
      obtain ⟨rfl, rfl, h3⟩ := h
      have : t = t' := by
        rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at h3; exact h3
      show (Sum.inr (_, _, t) : W ⊕ (W × W × ℕ)) = Sum.inr (_, _, t')
      rw [this]
  let _ : Fintype (UU J R) := Fintype.ofFinite _
  set P := PP J R (hrevOf J G R hpath) with hP
  set X' : Set (Sym2 (UU J R)) := {e | ∃ y ∈ X, EdgeRep J R e y} with hX'
  have hX'm : ∀ e y, EdgeRep J R e y → (e ∈ X' ↔ y ∈ X) := by
    intro e y h
    constructor
    · rintro ⟨y', hy', h'⟩; rwa [rep_uniq J G R hpath h h']
    · intro hy; exact ⟨y, hy, h⟩
  have hX'E : X' ⊆ (HH J R).edgeSet := by
    rintro e ⟨y, -, h⟩; exact rep_edge J R hrev h
  have hS := subdiv J R (hrevOf J G R hpath) hne0
  have hcolp := colU_proper J R hrev col0 hcol0
  have hNapp : ∀ b y, y ∈ appN J R b → y ∈ appVerts J R := by
    rintro b y ⟨x, hbx, hh⟩; exact ⟨b, x, hbx, List.mem_of_head? hh⟩
  have hno' : ∀ p : List (UU J R), IsTrack (HH J R) p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 (UU J R), (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X' → g ∈ X' → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X' := by
    intro p hp hev h4 f g hf hg hfX hgX
    obtain ⟨y0, hy0X, hy0⟩ := hfX
    classical
    let F : Sym2 (UU J R) → V := fun e => if h : ∃ y, EdgeRep J R e y then h.choose else y0
    have hF : ∀ e y, EdgeRep J R e y → F e = y := by
      intro e y h
      have hex : ∃ y, EdgeRep J R e y := ⟨y, h⟩
      simp only [F, dif_pos hex]
      exact rep_uniq J G R hpath hex.choose_spec h
    have hrep : ∀ e ∈ trackEdgeList p, EdgeRep J R e (F e) := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := (mem_tel _ _).mp he
      have hadj : (HH J R).Adj p[i] p[i + 1] := List.isChain_iff_getElem.mp hp.2.2 i hi
      obtain ⟨y, hy⟩ := HH_rep J R hrev hadj
      rw [hF _ _ hy]; exact hy
    have hpath' := track_to_path G (HH J R) F
      (by
        intro a b c d hab hcd
        obtain ⟨y, hy⟩ := HH_rep J R hrev hab
        obtain ⟨y', hy'⟩ := HH_rep J R hrev hcd
        rw [hF _ _ hy, hF _ _ hy', rep_adj J G R hpath hdisj hfar hnear hy hy']
        apply and_congr Iff.rfl
        simp only [Sym2.mem_iff]
        exact exists_four a b c d)
      (by
        intro a b c d hab hcd he
        obtain ⟨y, hy⟩ := HH_rep J R hrev hab
        obtain ⟨y', hy'⟩ := HH_rep J R hrev hcd
        rw [hF _ _ hy, hF _ _ hy'] at he
        subst he
        exact rep_inj' J G R hpath hdisj hy hy')
      p hp (by omega)
    have hlenQ : ((trackEdgeList p).map F).length = p.length - 1 := by
      rw [List.length_map, tel_length]
    obtain ⟨z, hz, hzX⟩ := hno ((trackEdgeList p).map F) hpath'
      (by
        intro z hz
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
        exact rep_app J R (hrep e he))
      (by rw [hlenQ]; exact hev) (by rw [hlenQ]; exact h4) (F f) (F g)
      (by rw [List.head?_map, hf]; rfl) (by rw [List.getLast?_map, hg]; rfl)
      (by rw [hF _ _ hy0]; exact hy0X)
      (by
        obtain ⟨y1, hy1X, hy1⟩ := hgX
        rw [hF _ _ hy1]; exact hy1X)
    rw [← List.map_tail, ← List.map_dropLast] at hz
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
    have he' : e ∈ trackEdgeList p := List.mem_of_mem_tail (List.dropLast_subset _ he)
    exact ⟨e, he, F e, hzX, hrep e he'⟩
  have main := SPGT.S58.lemma_5_7_abs J hJ (HH J R) (phi J R) P hS (fun z => colU col0 z.1)
    hcolp X' hX'E hno'
  have repOf : ∀ y ∈ X, ∃ e, EdgeRep J R e y := fun y hy => rep_exists J R hrev (hX hy)
  rcases main with h1 | h2 | h3 | h4 | h5 | h6
  · left
    intro u v w huv huw hn1 hn2
    obtain ⟨y1, ⟨hy1N, hy1S⟩, hy1X⟩ := Set.not_subset.mp hn1
    obtain ⟨y2, ⟨hy2N, hy2S⟩, hy2X⟩ := Set.not_subset.mp hn2
    obtain ⟨e1, he1⟩ := rep_exists J R hrev (hNapp u y1 hy1N)
    obtain ⟨e2, he2⟩ := rep_exists J R hrev (hNapp u y2 hy2N)
    have m1 : e1 ∈ (HH J R).incidenceSet (phi J R u) \ X' :=
      ⟨⟨rep_edge J R hrev he1, (incN J G R hpath hdisj he1 u).mpr hy1N⟩,
        fun h => hy1X ((hX'm e1 y1 he1).mp h)⟩
    have m2 : e2 ∈ (HH J R).incidenceSet (phi J R u) \ X' :=
      ⟨⟨rep_edge J R hrev he2, (incN J G R hpath hdisj he2 u).mpr hy2N⟩,
        fun h => hy2X ((hX'm e2 y2 he2).mp h)⟩
    have he : e1 = e2 := h1 u m1 m2
    subst he
    have hy : y1 = y2 := rep_uniq J G R hpath he1 he2
    subst hy
    by_contra hvw
    have hne : s(u, v) ≠ s(u, w) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
      · exact hvw h
      · exact huw.ne h
    exact hdisj u v u w huv huw hne y1 hy1S hy2S
  · right; left
    obtain ⟨b, hb⟩ := h2
    refine ⟨b, fun y hy => ?_⟩
    obtain ⟨e, he⟩ := repOf y hy
    exact (incN J G R hpath hdisj he b).mp (hb ((hX'm e y he).mpr hy)).2
  · right; right; left
    obtain ⟨u, v, huv, hs⟩ := h3
    refine ⟨u, v, huv, fun y hy => ?_⟩
    obtain ⟨e, he⟩ := repOf y hy
    exact (incS J G R hpath hdisj he huv).mp (hs ((hX'm e y he).mpr hy))
  · right; right; right; left
    obtain ⟨u, v, huv, hs⟩ := h4
    refine ⟨u, v, huv, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyS⟩
      obtain ⟨e, he⟩ := repOf y hy
      have : e ∈ X' \ trackEdges (P u v) :=
        ⟨(hX'm e y he).mpr hy, fun h => hyS ((incS J G R hpath hdisj he huv).mp h)⟩
      rw [hs] at this
      exact ⟨(incN J G R hpath hdisj he u).mp this.1.2, hyS⟩
    · rintro ⟨hy, hyS⟩
      obtain ⟨e, he⟩ := rep_exists J R hrev (hNapp u y hy)
      have : e ∈ (HH J R).incidenceSet (phi J R u) \ trackEdges (P u v) :=
        ⟨⟨rep_edge J R hrev he, (incN J G R hpath hdisj he u).mpr hy⟩,
          fun h => hyS ((incS J G R hpath hdisj he huv).mp h)⟩
      rw [← hs] at this
      exact ⟨(hX'm e y he).mp this.1, hyS⟩
  · right; right; right; right; left
    obtain ⟨u, v, huv, hodd, hs⟩ := h5
    refine ⟨u, v, huv, ?_, ?_⟩
    · rw [hP, PP_length J R _ huv] at hodd; simpa using hodd
    ext y
    constructor
    · rintro ⟨hy, hyS⟩
      obtain ⟨e, he⟩ := repOf y hy
      have : e ∈ X' \ trackEdges (P u v) :=
        ⟨(hX'm e y he).mpr hy, fun h => hyS ((incS J G R hpath hdisj he huv).mp h)⟩
      rw [hs] at this
      refine ⟨?_, hyS⟩
      rcases this.1 with h | h
      · exact Or.inl ((incN J G R hpath hdisj he u).mp h.2)
      · exact Or.inr ((incN J G R hpath hdisj he v).mp h.2)
    · rintro ⟨hy, hyS⟩
      have hyA : y ∈ appVerts J R := by
        rcases hy with h | h
        · exact hNapp u y h
        · exact hNapp v y h
      obtain ⟨e, he⟩ := rep_exists J R hrev hyA
      have : e ∈ ((HH J R).incidenceSet (phi J R u) ∪ (HH J R).incidenceSet (phi J R v)) \
          trackEdges (P u v) := by
        refine ⟨?_, fun h => hyS ((incS J G R hpath hdisj he huv).mp h)⟩
        rcases hy with h | h
        · exact Or.inl ⟨rep_edge J R hrev he, (incN J G R hpath hdisj he u).mpr h⟩
        · exact Or.inr ⟨rep_edge J R hrev he, (incN J G R hpath hdisj he v).mpr h⟩
      rw [← hs] at this
      exact ⟨(hX'm e y he).mp this.1, hyS⟩
  · right; right; right; right; right
    obtain ⟨c₁, c₂, hcne, hnb, hXe⟩ := h6
    refine ⟨Tr c₁.1, Tr c₂.1, Tr_isH J R c₁, Tr_isH J R c₂, ?_, ?_, ?_⟩
    · rintro ⟨a, b, hab, ha, hb⟩
      exact hnb ⟨a, b, hab, Tr_branch J G R hpath c₁ hab ha, Tr_branch J G R hpath c₂ hab hb⟩
    · intro col hcol
      have hreach : ∀ u v : W, J.Reachable u v := by
        intro u v
        have hc := hJ.2 ∅ (by simp)
        have := hc.preconnected ⟨u, by simp⟩ ⟨v, by simp⟩
        exact this.map (SimpleGraph.Embedding.induce _).toHom
      have hadj : ∀ u v, J.Adj u v → col u - col0 u = col v - col0 v := by
        intro u v huv
        have h1 := hcol u v huv
        have h2 := hcol0 u v huv
        linear_combination h1 - h2 - (col v - col0 v) * zmod2_add_self 1
      have hd : ∀ a b, col a - col0 a = col b - col0 b := by
        intro a b
        obtain ⟨p⟩ := hreach a b
        induction p with
        | nil => rfl
        | cons h _ ih => exact (hadj _ _ h).trans ih
      have w0 : W := (Fintype.card_pos_iff.mp (by have := hJ.1; omega)).some
      rw [Tr_hcol, Tr_hcol, colU_shift col col0 hd c₁.1 w0, colU_shift col col0 hd c₂.1 w0]
      intro h
      exact hcne (add_right_cancel h)
    · ext y
      constructor
      · intro hy
        obtain ⟨e, he⟩ := repOf y hy
        have : e ∈ X' := (hX'm e y he).mpr hy
        rw [hXe] at this
        rcases this with h | h
        · exact Or.inl ((incC J G R hpath hdisj he c₁).mp h.2)
        · exact Or.inr ((incC J G R hpath hdisj he c₂).mp h.2)
      · intro hy
        have hyA : y ∈ appVerts J R := by
          rcases hy with h | h
          · exact Tr_app J R c₁ h
          · exact Tr_app J R c₂ h
        obtain ⟨e, he⟩ := rep_exists J R hrev hyA
        have : e ∈ X' := by
          rw [hXe]
          rcases hy with h | h
          · exact Or.inl ⟨rep_edge J R hrev he, (incC J G R hpath hdisj he c₁).mpr h⟩
          · exact Or.inr ⟨rep_edge J R hrev he, (incC J G R hpath hdisj he c₂).mpr h⟩
        exact (hX'm e y he).mp this
