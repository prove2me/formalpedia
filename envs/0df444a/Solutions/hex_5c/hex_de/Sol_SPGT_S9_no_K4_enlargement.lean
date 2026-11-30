-- Prove2me | solution 1 for SPGT.S9.no_K4_enlargement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:49:11.33979+00:00
-- url     : https://prove2.me/submissions/17de607b-2cb8-45dd-9de7-c9b8a537d4b1

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation
import Theorems.hex_97.hex_b4.Thm_SPGT_S58_crst_5_3
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit
theorem S9b_interior_iff {W : Type*} (p : List W) (hnd : p.Nodup) (hl : 2 ≤ p.length) (a b : W)
    (ha : p.head? = some a) (hb : p.getLast? = some b) (z : W) :
    z ∈ p.tail.dropLast ↔ z ∈ p ∧ z ≠ a ∧ z ≠ b := by
  rcases p with _ | ⟨x, t⟩
  · simp at hl
  · simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    have ht : t ≠ [] := by rintro rfl; simp at hl
    obtain ⟨t', y, rfl⟩ : ∃ t' y, t = t' ++ [y] := by
      rcases List.eq_nil_or_concat t with h | ⟨t', y, h⟩
      · exact absurd h ht
      · exact ⟨t', y, by simpa using h⟩
    have hy : y = b := by
      rw [← List.cons_append, List.getLast?_append] at hb; simpa using hb
    subst hy
    simp only [List.tail_cons, List.dropLast_concat]
    have hnd' := hnd
    rw [List.nodup_cons, List.nodup_append] at hnd'
    simp only [List.mem_append, List.mem_singleton, not_or] at hnd'
    obtain ⟨⟨hxt, hxy⟩, -, -, hdis⟩ := hnd'
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false]
    constructor
    · intro hz
      refine ⟨Or.inr (Or.inl hz), fun h => hxt (h ▸ hz), fun h => ?_⟩
      exact hdis z hz y (by simp) h
    · rintro ⟨h1 | h1 | h1, h2, h3⟩
      · exact absurd h1 h2
      · exact h1
      · exact absurd h1 h3
theorem S9b_tel_cons_cons {W : Type*} (x y : W) (r : List W) :
    trackEdgeList (x :: y :: r) = s(x, y) :: trackEdgeList (y :: r) := by
  simp [trackEdgeList]
theorem S9b_mem_tel {W : Type*} :
    ∀ (p : List W) (t : ℕ) (a b : W), p[t]? = some a → p[t + 1]? = some b →
      s(a, b) ∈ trackEdgeList p
  | [], t, a, b, h, _ => by simp at h
  | [x], t, a, b, _, h => by simp at h
  | x :: y :: r, 0, a, b, h1, h2 => by
      simp at h1 h2; subst h1; subst h2; rw [S9b_tel_cons_cons]; simp
  | x :: y :: r, t + 1, a, b, h1, h2 => by
      rw [S9b_tel_cons_cons]
      exact List.mem_cons_of_mem _ (S9b_mem_tel (y :: r) t a b (by simpa using h1) (by simpa using h2))
theorem S9b_of_mem_tel {W : Type*} :
    ∀ (p : List W) (e : Sym2 W), e ∈ trackEdgeList p →
      ∃ t a b, p[t]? = some a ∧ p[t + 1]? = some b ∧ e = s(a, b)
  | [], e, h => by simp [trackEdgeList] at h
  | [x], e, h => by simp [trackEdgeList] at h
  | x :: y :: r, e, h => by
      rw [S9b_tel_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · exact ⟨0, x, y, by simp, by simp, h⟩
      · obtain ⟨t, a, b, h1, h2, h3⟩ := S9b_of_mem_tel (y :: r) e h
        exact ⟨t + 1, a, b, by simpa using h1, by simpa using h2, h3⟩
theorem S9b_chain_adj {V : Type*} (H : SimpleGraph V) (p : List V) (hc : p.IsChain H.Adj)
    (t : ℕ) (a b : V) (h1 : p[t]? = some a) (h2 : p[t + 1]? = some b) : H.Adj a b := by
  have ht : t + 1 < p.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at h2; simp at h2
  have := List.isChain_iff_getElem.mp hc t ht
  rw [List.getElem?_eq_getElem (by omega)] at h1
  rw [List.getElem?_eq_getElem ht] at h2
  simp only [Option.some.injEq] at h1 h2
  rwa [← h1, ← h2]
theorem S9b_rev_idx {W : Type*} (p : List W) (t : ℕ) (a b : W) (h1 : p.reverse[t]? = some a)
    (h2 : p.reverse[t + 1]? = some b) :
    ∃ t', p[t']? = some b ∧ p[t' + 1]? = some a := by
  have ht : t + 1 < p.length := by
    by_contra h; rw [List.getElem?_eq_none (by simp; omega)] at h2; simp at h2
  rw [List.getElem?_reverse (by omega)] at h1
  rw [List.getElem?_reverse ht] at h2
  refine ⟨p.length - 1 - (t + 1), h2, ?_⟩
  have : p.length - 1 - (t + 1) + 1 = p.length - 1 - t := by omega
  rw [this]; exact h1
theorem S9b_len2 {W : Type*} (p : List W) (a b : W) (ha : p.head? = some a)
    (hb : p.getLast? = some b) (hab : a ≠ b) : 2 ≤ p.length := by
  rcases p with _ | ⟨x, _ | ⟨y, r⟩⟩
  · simp at ha
  · simp at ha hb; exact absurd (ha.symm.trans hb) hab
  · simp
theorem S9b_subdiv {n : ℕ} (H : SimpleGraph (Fin n)) (br : Fin 4 → Fin n)
    (R : Fin 4 → Fin 4 → List (Fin n)) (hK : SPGT.IsK4Subdivision H br R) :
    ∃ P, IsSubdivisionVia (⊤ : SimpleGraph (Fin 4)) H br P := by
  obtain ⟨hinj, hpath, hcov, hbr, hint, hadj⟩ := hK
  have hchain : ∀ i j, i < j → (R i j).IsChain H.Adj := by
    intro i j hij
    rw [List.isChain_iff_getElem]
    intro t ht
    rw [hadj]
    exact ⟨i, j, hij, t, ht, Or.inl ⟨by simp [List.getElem?_eq_getElem (show t < (R i j).length by omega)],
      by simp [List.getElem?_eq_getElem ht]⟩⟩
  have hintr : ∀ i j, i < j → ∀ z, z ∈ (R i j).tail.dropLast ↔ z ∈ R i j ∧ z ≠ br i ∧ z ≠ br j :=
    fun i j hij z => S9b_interior_iff _ (hpath i j hij).2.1 (hpath i j hij).1 _ _
      (hpath i j hij).2.2.1 (hpath i j hij).2.2.2 z
  have hnotbr : ∀ i j, i < j → ∀ z, z ∈ R i j → z ≠ br i → z ≠ br j → z ∉ Set.range br := by
    rintro i j hij z hz hi hj ⟨k, rfl⟩
    rcases hbr i j hij k hz with rfl | rfl
    · exact hi rfl
    · exact hj rfl
  let P : Fin 4 → Fin 4 → List (Fin n) := fun u v => if u < v then R u v else (R v u).reverse
  have hPlt : ∀ u v, u < v → P u v = R u v := fun u v h => if_pos h
  have hPgt : ∀ u v, v < u → P u v = (R v u).reverse := fun u v h => if_neg (not_lt.mpr h.le)
  have hPmem : ∀ u v, u ≠ v → ∃ i j, i < j ∧ s(u, v) = s(i, j) ∧ (∀ z, z ∈ P u v ↔ z ∈ R i j) ∧
      (∀ z, z ∈ (P u v).tail.dropLast ↔ z ∈ R i j ∧ z ≠ br i ∧ z ≠ br j) := by
    intro u v huv
    rcases lt_or_gt_of_ne huv with h | h
    · refine ⟨u, v, h, rfl, fun z => by rw [hPlt u v h], fun z => by rw [hPlt u v h]; exact hintr u v h z⟩
    · refine ⟨v, u, h, Sym2.eq_swap, fun z => by rw [hPgt u v h, List.mem_reverse], fun z => ?_⟩
      rw [hPgt u v h, S9b_interior_iff _ (List.nodup_reverse.mpr (hpath v u h).2.1)
        (by simpa using (hpath v u h).1) (br u) (br v)
        (by rw [List.head?_reverse]; exact (hpath v u h).2.2.2)
        (by rw [List.getLast?_reverse]; exact (hpath v u h).2.2.1), List.mem_reverse]
      tauto
  refine ⟨P, hinj, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    have huv' : u ≠ v := huv
    obtain ⟨i, j, hij, -, -, hI⟩ := hPmem u v huv'
    have hI' : ∀ z ∈ (P u v).tail.dropLast, z ∉ Set.range br := by
      intro z hz
      obtain ⟨h1, h2, h3⟩ := (hI z).mp hz
      exact hnotbr i j hij z h1 h2 h3
    rcases lt_or_gt_of_ne huv' with h | h
    · rw [hPlt u v h, hPgt v u h] at *
      exact ⟨⟨fun e => by have := (hpath u v h).1; rw [e] at this; simp at this,
        (hpath u v h).2.1, hchain u v h⟩, (hpath u v h).2.2.1, (hpath u v h).2.2.2, rfl, hI'⟩
    · rw [hPgt u v h, hPlt v u h] at *
      refine ⟨⟨fun e => ?_, List.nodup_reverse.mpr (hpath v u h).2.1, ?_⟩, ?_, ?_, by simp, hI'⟩
      · have := (hpath v u h).1; rw [List.reverse_eq_nil_iff] at e; rw [e] at this; simp at this
      · rw [List.isChain_reverse]; exact (hchain v u h).imp (fun a b hab => hab.symm)
      · rw [List.head?_reverse]; exact (hpath v u h).2.2.2
      · rw [List.getLast?_reverse]; exact (hpath v u h).2.2.1
  · intro u v w x huv hwx hne z hz hzw
    obtain ⟨i, j, hij, hs1, hm1, hI1⟩ := hPmem u v huv
    obtain ⟨k, l, hkl, hs2, hm2, -⟩ := hPmem w x hwx
    obtain ⟨hz1, hzi, hzj⟩ := (hI1 z).mp hz
    have hne' : (i, j) ≠ (k, l) := by
      intro e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      exact hne (hs1.trans hs2.symm)
    obtain ⟨m, rfl⟩ := hint i j k l hij hkl hne' z hz1 ((hm2 z).mp hzw)
    exact hnotbr i j hij _ hz1 hzi hzj ⟨m, rfl⟩
  · intro z
    obtain ⟨i, j, hij, hz⟩ := hcov z
    right
    exact ⟨i, j, ne_of_lt hij, by rw [hPlt i j hij]; exact hz⟩
  · intro a b hab
    obtain ⟨i, j, hij, t, ht, hor⟩ := (hadj a b).mp hab
    refine ⟨i, j, ne_of_lt hij, ?_⟩
    show _ ∈ trackEdgeList _
    rw [hPlt i j hij]
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact S9b_mem_tel _ t a b h1 h2
    · rw [Sym2.eq_swap]; exact S9b_mem_tel _ t b a h1 h2
theorem S9d_branch_range {W' U : Type*} (J : SimpleGraph W') (H : SimpleGraph U) (φ : W' → U)
    (P : W' → W' → List U) (hS : IsSubdivisionVia J H φ P) (z : U) (hz : IsBranchVertex H z) :
    z ∈ Set.range φ := by
  classical
  obtain ⟨hinj, htr, hdisj, hcov, hedge⟩ := hS
  by_contra hzr
  rcases hcov z with h | ⟨u, v, huv, hzp⟩
  · exact hzr h
  have hp := htr u v huv
  have hl : 2 ≤ (P u v).length :=
    S9b_len2 _ _ _ hp.2.1 hp.2.2.1 (fun h => huv.ne (hinj h))
  have hzint : z ∈ (P u v).tail.dropLast :=
    (S9b_interior_iff _ hp.1.2.1 hl (φ u) (φ v) hp.2.1 hp.2.2.1 z).mpr
      ⟨hzp, fun h => hzr ⟨u, h.symm⟩, fun h => hzr ⟨v, h.symm⟩⟩
  obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hzp
  have hidx : ∀ t, (P u v)[t]? = some z → t = i := by
    intro t ht
    obtain ⟨ht', hpt⟩ := List.getElem?_eq_some_iff.mp ht
    exact (hp.1.2.1.getElem_inj_iff).mp (hpt.trans hpi.symm)
  have hnb : ∀ w, H.Adj z w → (P u v)[i + 1]? = some w ∨ (P u v)[i - 1]? = some w ∧ 1 ≤ i := by
    intro w hzw
    obtain ⟨u', v', huv', hm⟩ := hedge z w hzw
    obtain ⟨t, x, y, h1, h2, hxy⟩ := S9b_of_mem_tel _ _ hm
    have hzp' : z ∈ P u' v' := by
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact List.mem_of_getElem? h1
      · exact List.mem_of_getElem? h2
    have hsame : s(u, v) = s(u', v') := by
      by_contra hne; exact hdisj u v u' v' huv huv' hne z hzint hzp'
    have hcons : ∃ t, ((P u v)[t]? = some z ∧ (P u v)[t + 1]? = some w) ∨
        ((P u v)[t]? = some w ∧ (P u v)[t + 1]? = some z) := by
      rcases Sym2.eq_iff.mp hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨t, ?_⟩
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      · rw [(htr u v huv).2.2.2.1] at h1 h2
        obtain ⟨t', h1', h2'⟩ := S9b_rev_idx _ t x y h1 h2
        refine ⟨t', ?_⟩
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨h1', h2'⟩
        · exact Or.inl ⟨h1', h2'⟩
    obtain ⟨t, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hcons
    · left; rw [← hidx t h1]; exact h2
    · right; have := hidx (t + 1) h2; subst this; exact ⟨by simpa using h1, by omega⟩
  obtain ⟨s, hs3, hsadj⟩ := hz
  have hsub : s.image some ⊆ ({(P u v)[i + 1]?, (P u v)[i - 1]?} : Finset (Option U)) := by
    intro o ho
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ho
    rcases hnb w (hsadj w hw) with h | ⟨h, -⟩
    · rw [h]; simp
    · rw [h]; simp
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Option.some_injective _)] at h1
  have h2 := Finset.card_le_two (a := (P u v)[i + 1]?) (b := (P u v)[i - 1]?)
  omega
theorem S9c_nondeg_conv {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : SPGT.AppearsK4Nondegenerate G) :
    HasNondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) G := by
  obtain ⟨n, H, br, R, hK, hbip, hnd, hemb⟩ := h
  obtain ⟨P, hS⟩ := S9b_subdiv H br R hK
  refine ⟨n, H, ⟨br, P, hS⟩, hbip, ?_, hemb⟩
  rintro (⟨-, hd⟩ | ⟨hk, -⟩)
  · apply hnd
    obtain ⟨a, b, c, d, hl, hba, hbb, hbc, hbd, hab, hbc', hcd, hda⟩ := hd
    obtain ⟨i1, rfl⟩ := S9d_branch_range _ H br P hS a hba
    obtain ⟨i2, rfl⟩ := S9d_branch_range _ H br P hS b hbb
    obtain ⟨i3, rfl⟩ := S9d_branch_range _ H br P hS c hbc
    obtain ⟨i4, rfl⟩ := S9d_branch_range _ H br P hS d hbd
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true] at hl
    obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hl
    let f : Fin 4 → Fin 4 := ![i1, i2, i3, i4]
    have hf : Function.Injective f := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp [f] at hxy ⊢ <;> subst hxy <;> simp_all
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun k => ?_⟩
    fin_cases k
    · exact hab
    · exact hbc'
    · exact hcd
    · exact hda
  · exact hk ⟨SimpleGraph.Iso.refl⟩
section
open SimpleGraph
abbrev S9k_K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)
def S9k_rook : SimpleGraph (Fin 3 × Fin 3) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2)
  symm := ⟨fun x y h => ⟨Ne.symm h.1, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩
instance : DecidableRel S9k_rook.Adj := fun x y => by unfold S9k_rook; infer_instance
theorem S9k_K33_adj (u v : Fin 3 ⊕ Fin 3) : S9k_K33.Adj u v ↔
    (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
  rcases u with u | u <;> rcases v with v | v <;> simp [completeBipartiteGraph]
def S9k_toPair (e : S9k_K33.edgeSet) : Fin 3 × Fin 3 :=
  Sym2.lift ⟨fun u v => match u, v with
      | Sum.inl i, Sum.inr j => (i, j)
      | Sum.inr j, Sum.inl i => (i, j)
      | _, _ => (0, 0),
    fun u v => by rcases u with u | u <;> rcases v with v | v <;> rfl⟩ e.1
def S9k_ofPair (x : Fin 3 × Fin 3) : S9k_K33.edgeSet :=
  ⟨s(Sum.inl x.1, Sum.inr x.2), by simp [completeBipartiteGraph]⟩
def S9k_equiv : S9k_K33.edgeSet ≃ Fin 3 × Fin 3 where
  toFun := S9k_toPair
  invFun := S9k_ofPair
  left_inv e := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | h u v =>
      rcases u with u | u <;> rcases v with v | v
      · simp [completeBipartiteGraph] at he
      · rfl
      · simp only [S9k_ofPair, S9k_toPair, Sym2.lift_mk]; ext; simp [Sym2.eq_swap]
      · simp [completeBipartiteGraph] at he
  right_inv x := rfl
theorem S9k_lg_iso_rook : Nonempty (S9k_K33.lineGraph ≃g S9k_rook) := by
  refine ⟨⟨S9k_equiv, ?_⟩⟩
  intro e f
  rw [lineGraph_adj_iff_exists]
  rw [← S9k_equiv.symm_apply_apply e, ← S9k_equiv.symm_apply_apply f]
  generalize S9k_equiv e = x
  generalize S9k_equiv f = y
  simp only [Equiv.apply_symm_apply]
  show S9k_rook.Adj x y ↔ S9k_ofPair x ≠ S9k_ofPair y ∧ ∃ v ∈ (S9k_ofPair x).1, v ∈ (S9k_ofPair y).1
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  simp only [S9k_rook, S9k_ofPair, ne_eq, Subtype.mk.injEq, Sym2.eq_iff, Prod.mk.injEq,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false, Sym2.mem_iff]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, Sum.inl a, Or.inl rfl, Or.inl (by rw [h2])⟩
    · exact ⟨h1, Sum.inr b, Or.inr rfl, Or.inr (by rw [h2])⟩
  · rintro ⟨h1, v, hv1, hv2⟩
    refine ⟨h1, ?_⟩
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> simp_all
def S9k_phi : Fin 3 × Fin 3 ≃ Fin 3 × Fin 3 where
  toFun x := (x.1 + x.2, x.1 - x.2)
  invFun y := (2 * (y.1 + y.2), 2 * (y.1 - y.2))
  left_inv x := by revert x; decide
  right_inv y := by revert y; decide
theorem S9k_rook_selfcompl : Nonempty (S9k_rook ≃g S9k_rookᶜ) := by
  refine ⟨⟨S9k_phi, ?_⟩⟩
  intro x y
  revert x y; decide
theorem S9k_compl_emb {V W : Type*} {A : SimpleGraph V} {B : SimpleGraph W} (f : A ↪g B) :
    Nonempty (Aᶜ ↪g Bᶜ) := by
  refine ⟨⟨f.toEmbedding, ?_⟩⟩
  intro u v
  simp only [compl_adj, Function.Embedding.toFun_eq_coe, RelEmbedding.coe_toEmbedding]
  rw [f.map_adj_iff, f.injective.ne_iff]
theorem S9k_lk33_compl {V : Type*} (G : SimpleGraph V)
    (h : Nonempty (S9k_K33.lineGraph ↪g Gᶜ)) : Nonempty (S9k_K33.lineGraph ↪g G) := by
  obtain ⟨f⟩ := h
  obtain ⟨g⟩ := S9k_compl_emb f
  rw [compl_compl] at g
  obtain ⟨i⟩ := S9k_lg_iso_rook
  obtain ⟨j⟩ := S9k_rook_selfcompl
  obtain ⟨jc⟩ := S9k_compl_emb (i.symm.toEmbedding)
  exact ⟨(jc.comp j.toEmbedding).comp i.toEmbedding |>.trans g |> fun x => x⟩
end
theorem S9s_lg_adj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : H.lineGraph ↪g G)
    (x y : H.edgeSet) : G.Adj (e x) (e y) ↔ x ≠ y ∧ ∃ v, v ∈ (x : Sym2 W) ∧ v ∈ (y : Sym2 W) := by
  rw [e.map_adj_iff, SimpleGraph.lineGraph_adj_iff_exists]
theorem S9d_track {W' U : Type*} (J : SimpleGraph W') (H : SimpleGraph U) (φ : W' → U)
    (P : W' → W' → List U) (hS : IsSubdivisionVia J H φ P) (u v : W') (huv : J.Adj u v) :
    (∀ t t', t < (P u v).length → t' < (P u v).length →
        (P u v).getD t (φ u) = (P u v).getD t' (φ u) → t = t') ∧
    (∀ t, t + 1 < (P u v).length → H.Adj ((P u v).getD t (φ u)) ((P u v).getD (t + 1) (φ u))) ∧
    2 ≤ (P u v).length ∧ (P u v).getD 0 (φ u) = φ u ∧
    (P u v).getD ((P u v).length - 1) (φ u) = φ v ∧
    (∀ z, z ∈ P u v ↔ ∃ t, t < (P u v).length ∧ (P u v).getD t (φ u) = z) := by
  have hp := hS.2.1 u v huv
  have hl : 2 ≤ (P u v).length :=
    S9b_len2 _ _ _ hp.2.1 hp.2.2.1 (fun h => huv.ne (hS.1 h))
  refine ⟨?_, ?_, hl, ?_, ?_, ?_⟩
  · intro t t' ht ht' h
    rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ ht'] at h
    exact (hp.1.2.1.getElem_inj_iff).mp h
  · intro t ht
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ ht]
    exact List.isChain_iff_getElem.mp hp.1.2.2 t ht
  · have := hp.2.1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    rw [List.getD_eq_getElem _ _ (by omega)]; exact Option.some.inj this
  · have := hp.2.2.1
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    rw [List.getD_eq_getElem _ _ (by omega)]; exact Option.some.inj this
  · intro z
    constructor
    · intro hz
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hz
      exact ⟨t, ht, List.getD_eq_getElem _ _ ht⟩
    · rintro ⟨t, ht, rfl⟩
      rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
theorem S9d_fin2 (x y z : Fin 2) (h : x ≠ y) : x = z ↔ y ≠ z := by
  revert x y z; decide
theorem S9d_parity {U : Type*} (H : SimpleGraph U) (col : H.Coloring (Fin 2)) (pf : ℕ → U) (L : ℕ)
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) :
    ∀ t, t < L → (col (pf t) = col (pf 0) ↔ Even t) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 : col (pf t) ≠ col (pf (t + 1)) := col.valid (hadj t ht)
    rw [Nat.even_add_one, ← h1]
    exact (S9d_fin2 _ _ _ (Ne.symm h2)).trans (by tauto)
section
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
noncomputable def S9s_ed (H : SimpleGraph W) (pf : ℕ → W) (L : ℕ) (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1)))
    (hL : 2 ≤ L) (t : ℕ) : H.edgeSet :=
  if h : t + 1 < L then ⟨s(pf t, pf (t + 1)), hadj t h⟩ else ⟨s(pf 0, pf 1), hadj 0 (by omega)⟩
theorem S9s_ed_val (pf : ℕ → W) (L : ℕ) (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1)))
    (hL : 2 ≤ L) (t : ℕ) (ht : t + 1 < L) :
    ((S9s_ed H pf L hadj hL t : H.edgeSet) : Sym2 W) = s(pf t, pf (t + 1)) := by
  simp [S9s_ed, ht]
theorem S9s_ed_adj (e : H.lineGraph ↪g G) (pf : ℕ → W) (L : ℕ)
    (hinj : ∀ t t', t < L → t' < L → pf t = pf t' → t = t')
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) (hL : 2 ≤ L) (t t' : ℕ)
    (ht : t + 1 < L) (ht' : t' + 1 < L) :
    G.Adj (e (S9s_ed H pf L hadj hL t)) (e (S9s_ed H pf L hadj hL t')) ↔ (t + 1 = t' ∨ t' + 1 = t) := by
  rw [S9s_lg_adj]
  have hv : ∀ v, v ∈ ((S9s_ed H pf L hadj hL t : H.edgeSet) : Sym2 W) ∧
      v ∈ ((S9s_ed H pf L hadj hL t' : H.edgeSet) : Sym2 W) ↔
      (v = pf t ∨ v = pf (t + 1)) ∧ (v = pf t' ∨ v = pf (t' + 1)) := by
    intro v; rw [S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht']; simp
  simp only [hv]
  have hI := fun a b (ha : a < L) (hb : b < L) => (hinj a b ha hb)
  constructor
  · rintro ⟨hne, v, h1 | h1, h2 | h2⟩ <;> subst h1
    · exact absurd (by rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht',
        hI t t' (by omega) (by omega) h2]) hne
    · have := hI t (t' + 1) (by omega) (by omega) h2; omega
    · have := hI (t + 1) t' (by omega) (by omega) h2; omega
    · have := hI (t + 1) (t' + 1) (by omega) (by omega) h2
      exact absurd (by rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht',
        show t = t' by omega]) hne
  · rintro (h | h)
    · refine ⟨fun hh => ?_, pf (t + 1), Or.inr rfl, Or.inl (by rw [h])⟩
      rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht'] at hh
      have := congrArg (fun s => pf t ∈ s) hh
      simp only [Sym2.mem_iff, true_or, eq_iff_iff, true_iff] at this
      rcases this with h3 | h3
      · have := hI t t' (by omega) (by omega) h3; omega
      · have := hI t (t' + 1) (by omega) (by omega) h3; omega
    · refine ⟨fun hh => ?_, pf t, Or.inl rfl, Or.inr (by rw [h])⟩
      rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht'] at hh
      have := congrArg (fun s => pf t' ∈ s) hh
      simp only [Sym2.mem_iff, true_or, eq_iff_iff, iff_true] at this
      rcases this with h3 | h3
      · have := hI t' t (by omega) (by omega) h3; omega
      · have := hI t' (t + 1) (by omega) (by omega) h3; omega
theorem S9s_ed_inj (e : H.lineGraph ↪g G) (pf : ℕ → W) (L : ℕ)
    (hinj : ∀ t t', t < L → t' < L → pf t = pf t' → t = t')
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) (hL : 2 ≤ L) (t t' : ℕ)
    (ht : t + 1 < L) (ht' : t' + 1 < L)
    (h : e (S9s_ed H pf L hadj hL t) = e (S9s_ed H pf L hadj hL t')) : t = t' := by
  have h2 := e.injective h
  rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht'] at h2
  have := congrArg (fun s => pf t ∈ s) h2
  simp only [Sym2.mem_iff, true_or, eq_iff_iff, true_iff] at this
  rcases this with h3 | h3
  · exact hinj t t' (by omega) (by omega) h3
  · have h4 := hinj t (t' + 1) (by omega) (by omega) h3
    subst h4
    have := congrArg (fun s => pf (t' + 1 + 1) ∈ s) h2
    simp only [Sym2.mem_iff, or_true, eq_iff_iff, true_iff] at this
    rcases this with h5 | h5
    · have := hinj _ _ (by omega) (by omega) h5; omega
    · have := hinj _ _ (by omega) (by omega) h5; omega
end
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit
section bridge
variable {W U V : Type*} {G : SimpleGraph V} {H : SimpleGraph U}
noncomputable def S9A_gV (H : SimpleGraph U) (e : H.lineGraph ↪g G) (d : V) (x : Sym2 U) : V :=
  open Classical in if h : x ∈ H.edgeSet then e ⟨x, h⟩ else d
theorem S9A_gV_eq (e : H.lineGraph ↪g G) (d : V) (x : Sym2 U) (h : x ∈ H.edgeSet) :
    S9A_gV H e d x = e ⟨x, h⟩ := by unfold S9A_gV; exact dif_pos h
noncomputable def S9A_R (H : SimpleGraph U) (e : H.lineGraph ↪g G) (d : V) (φ : W → U)
    (P : W → W → List U) (u v : W) : List V :=
  (List.range ((P u v).length - 1)).map
    (fun t => S9A_gV H e d s((P u v).getD t (φ u), (P u v).getD (t + 1) (φ u)))
theorem S9A_R_len (e : H.lineGraph ↪g G) (d : V) (φ : W → U) (P : W → W → List U) (u v : W) :
    (S9A_R H e d φ P u v).length = (P u v).length - 1 := by
  simp [S9A_R]
theorem S9A_path (e : H.lineGraph ↪g G) (d : V) (pf : ℕ → U) (L : ℕ)
    (hinj : ∀ t t', t < L → t' < L → pf t = pf t' → t = t')
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) (hL : 2 ≤ L) :
    IsInducedPath G ((List.range (L - 1)).map (fun t => S9A_gV H e d s(pf t, pf (t + 1)))) := by
  have hg : ∀ t, t + 1 < L → S9A_gV H e d s(pf t, pf (t + 1)) = e (S9s_ed H pf L hadj hL t) := by
    intro t ht
    rw [S9A_gV_eq e d _ (hadj t ht)]
    congr 1; apply Subtype.ext; rw [S9s_ed_val _ _ _ _ _ ht]
  refine ⟨by simp; omega, ?_, ?_⟩
  · apply List.Nodup.map_on _ List.nodup_range
    intro x hx y hy h
    simp only [List.mem_range] at hx hy
    rw [hg x (by omega), hg y (by omega)] at h
    exact S9s_ed_inj e pf L hinj hadj hL x y (by omega) (by omega) h
  · intro i j
    have hi := i.isLt
    have hj := j.isLt
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    rw [hg _ (by omega), hg _ (by omega)]
    exact S9s_ed_adj e pf L hinj hadj hL i j (by omega) (by omega)
variable {J : SimpleGraph W} {φ : W → U} {P : W → W → List U}
theorem S9A_R_edge (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V) {u v : W}
    (huv : J.Adj u v) (y : V) (hy : y ∈ S9A_R H e d φ P u v) :
    ∃ t, t + 1 < (P u v).length ∧ ∃ hab : H.Adj ((P u v).getD t (φ u)) ((P u v).getD (t + 1) (φ u)),
      y = e ⟨s((P u v).getD t (φ u), (P u v).getD (t + 1) (φ u)), hab⟩ := by
  obtain ⟨-, hadj, -, -, -, -⟩ := S9d_track J H φ P hS u v huv
  simp only [S9A_R, List.mem_map, List.mem_range] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  exact ⟨t, by omega, hadj t (by omega), S9A_gV_eq e d _ _⟩
theorem S9A_endpt (hS : IsSubdivisionVia J H φ P) {u v : W} (huv : J.Adj u v) (c : U)
    (hc : c ∈ P u v) (hni : c ∉ (P u v).tail.dropLast) : c = φ u ∨ c = φ v := by
  have hp := hS.2.1 u v huv
  have hl := S9b_len2 _ _ _ hp.2.1 hp.2.2.1 (fun h => huv.ne (hS.1 h))
  by_contra h
  have h' := not_or.mp h
  exact hni ((S9b_interior_iff _ hp.1.2.1 hl _ _ hp.2.1 hp.2.2.1 c).mpr ⟨hc, h'.1, h'.2⟩)
theorem S9A_common (hS : IsSubdivisionVia J H φ P) {u v w x : W} (huv : J.Adj u v)
    (hwx : J.Adj w x) (hne : s(u, v) ≠ s(w, x)) (c : U) (h1 : c ∈ P u v) (h2 : c ∈ P w x) :
    (c = φ u ∨ c = φ v) ∧ (c = φ w ∨ c = φ x) :=
  ⟨S9A_endpt hS huv c h1 (fun h => hS.2.2.1 u v w x huv hwx hne c h h2),
   S9A_endpt hS hwx c h2 (fun h => hS.2.2.1 w x u v hwx huv (Ne.symm hne) c h h1)⟩
theorem S9A_sym (hinj : Function.Injective φ) {u v w x : W} (a b : U) (hab : a ≠ b)
    (ha1 : a = φ u ∨ a = φ v) (hb1 : b = φ u ∨ b = φ v)
    (ha2 : a = φ w ∨ a = φ x) (hb2 : b = φ w ∨ b = φ x) : s(u, v) = s(w, x) := by
  rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl <;>
    rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;>
    simp only [hinj.eq_iff, ne_eq] at h1 h2 hab <;> subst_vars <;> simp_all [Sym2.eq_swap]
theorem S9A_mem_track (hS : IsSubdivisionVia J H φ P) {u v : W} (huv : J.Adj u v) (t : ℕ)
    (ht : t < (P u v).length) : (P u v).getD t (φ u) ∈ P u v :=
  ((S9d_track J H φ P hS u v huv).2.2.2.2.2 _).mpr ⟨t, ht, rfl⟩
theorem S9A_disj (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V) {u v w x : W}
    (huv : J.Adj u v) (hwx : J.Adj w x) (hne : s(u, v) ≠ s(w, x)) (y : V)
    (hy1 : y ∈ S9A_R H e d φ P u v) (hy2 : y ∈ S9A_R H e d φ P w x) : False := by
  obtain ⟨t, ht, hab, rfl⟩ := S9A_R_edge hS e d huv y hy1
  obtain ⟨t', ht', hab', h⟩ := S9A_R_edge hS e d hwx _ hy2
  have hE := congrArg Subtype.val (e.injective h)
  simp only at hE
  set a := (P u v).getD t (φ u)
  set b := (P u v).getD (t + 1) (φ u)
  have hma : a ∈ P w x := by
    have : a ∈ s((P w x).getD t' (φ w), (P w x).getD (t' + 1) (φ w)) := by rw [← hE]; simp
    rcases Sym2.mem_iff.mp this with h3 | h3 <;> rw [h3]
    · exact S9A_mem_track hS hwx t' (by omega)
    · exact S9A_mem_track hS hwx (t' + 1) ht'
  have hmb : b ∈ P w x := by
    have : b ∈ s((P w x).getD t' (φ w), (P w x).getD (t' + 1) (φ w)) := by rw [← hE]; simp
    rcases Sym2.mem_iff.mp this with h3 | h3 <;> rw [h3]
    · exact S9A_mem_track hS hwx t' (by omega)
    · exact S9A_mem_track hS hwx (t' + 1) ht'
  obtain ⟨ha1, ha2⟩ := S9A_common hS huv hwx hne a (S9A_mem_track hS huv t (by omega)) hma
  obtain ⟨hb1, hb2⟩ := S9A_common hS huv hwx hne b (S9A_mem_track hS huv (t + 1) ht) hmb
  exact hne (S9A_sym hS.1 a b hab.ne ha1 hb1 ha2 hb2)
theorem S9A_nonadj (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V) {u v w x : W}
    (huv : J.Adj u v) (hwx : J.Adj w x) (h1 : u ≠ w) (h2 : u ≠ x) (h3 : v ≠ w) (h4 : v ≠ x)
    (y : V) (hy : y ∈ S9A_R H e d φ P u v) (z : V) (hz : z ∈ S9A_R H e d φ P w x) :
    ¬ G.Adj y z := by
  obtain ⟨t, ht, hab, rfl⟩ := S9A_R_edge hS e d huv y hy
  obtain ⟨t', ht', hab', rfl⟩ := S9A_R_edge hS e d hwx z hz
  rw [S9s_lg_adj]
  rintro ⟨-, c, hc1, hc2⟩
  simp only at hc1 hc2
  have hne : s(u, v) ≠ s(w, x) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h5, -⟩ | ⟨h5, -⟩
    · exact h1 h5
    · exact h2 h5
  have hm1 : c ∈ P u v := by
    rcases Sym2.mem_iff.mp hc1 with h5 | h5 <;> rw [h5]
    · exact S9A_mem_track hS huv t (by omega)
    · exact S9A_mem_track hS huv (t + 1) ht
  have hm2 : c ∈ P w x := by
    rcases Sym2.mem_iff.mp hc2 with h5 | h5 <;> rw [h5]
    · exact S9A_mem_track hS hwx t' (by omega)
    · exact S9A_mem_track hS hwx (t' + 1) ht'
  obtain ⟨hA, hB⟩ := S9A_common hS huv hwx hne c hm1 hm2
  rcases hA with rfl | rfl <;> rcases hB with h5 | h5 <;> have h6 := hS.1 h5 <;> simp_all
theorem S9A_R_rev (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V) {u v : W}
    (huv : J.Adj u v) : S9A_R H e d φ P v u = (S9A_R H e d φ P u v).reverse := by
  have hrev : P v u = (P u v).reverse := (hS.2.1 u v huv).2.2.2.1
  obtain ⟨-, -, hl, -, -, -⟩ := S9d_track J H φ P hS u v huv
  apply List.ext_getElem
  · simp [S9A_R_len, hrev]
  · intro t h1 h2
    rw [List.getElem_reverse]
    simp only [S9A_R_len, hrev, List.length_reverse] at h1 h2
    simp only [S9A_R, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    congr 1
    rw [hrev, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_reverse, List.getElem_reverse, List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by omega), Sym2.eq_swap]
    congr 2 <;> omega
theorem S9A_head (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V) {u v : W}
    (huv : J.Adj u v) : (S9A_R H e d φ P u v).head? =
      some (S9A_gV H e d s((P u v).getD 0 (φ u), (P u v).getD 1 (φ u))) := by
  obtain ⟨-, -, hl, -, -, -⟩ := S9d_track J H φ P hS u v huv
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [S9A_R_len]; omega)]
  simp [S9A_R]
theorem S9A_shared (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V) {u v w : W}
    (huv : J.Adj u v) (huw : J.Adj u w) (hvw : v ≠ w) (y : V) (hy : y ∈ S9A_R H e d φ P u v)
    (z : V) (hz : z ∈ S9A_R H e d φ P u w) :
    (G.Adj y z ↔ (S9A_R H e d φ P u v).head? = some y ∧ (S9A_R H e d φ P u w).head? = some z) := by
  have hne : s(u, v) ≠ s(u, w) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨-, h5⟩ | ⟨h5, h6⟩
    · exact hvw h5
    · exact huv.ne h6.symm
  obtain ⟨hi1, hadj1, hl1, h01, -, -⟩ := S9d_track J H φ P hS u v huv
  obtain ⟨hi2, hadj2, hl2, h02, -, -⟩ := S9d_track J H φ P hS u w huw
  rw [S9A_head hS e d huv, S9A_head hS e d huw]
  constructor
  · intro hadj
    obtain ⟨t, ht, hab, rfl⟩ := S9A_R_edge hS e d huv y hy
    obtain ⟨t', ht', hab', rfl⟩ := S9A_R_edge hS e d huw z hz
    rw [S9s_lg_adj] at hadj
    obtain ⟨-, c, hc1, hc2⟩ := hadj
    simp only at hc1 hc2
    have hm1 : c ∈ P u v := by
      rcases Sym2.mem_iff.mp hc1 with h5 | h5 <;> rw [h5]
      · exact S9A_mem_track hS huv t (by omega)
      · exact S9A_mem_track hS huv (t + 1) ht
    have hm2 : c ∈ P u w := by
      rcases Sym2.mem_iff.mp hc2 with h5 | h5 <;> rw [h5]
      · exact S9A_mem_track hS huw t' (by omega)
      · exact S9A_mem_track hS huw (t' + 1) ht'
    obtain ⟨hA, hB⟩ := S9A_common hS huv huw hne c hm1 hm2
    have hc : c = φ u := by
      rcases hA with h5 | h5
      · exact h5
      rcases hB with h6 | h6
      · exact h6
      · exact absurd (hS.1 (h5.symm.trans h6)) hvw
    have ht0 : t = 0 := by
      rcases Sym2.mem_iff.mp hc1 with h5 | h5
      · exact hi1 t 0 (by omega) (by omega) (by rw [← h5, hc, h01])
      · have := hi1 (t + 1) 0 ht (by omega) (by rw [← h5, hc, h01]); omega
    have ht0' : t' = 0 := by
      rcases Sym2.mem_iff.mp hc2 with h5 | h5
      · exact hi2 t' 0 (by omega) (by omega) (by rw [← h5, hc, h02])
      · have := hi2 (t' + 1) 0 ht' (by omega) (by rw [← h5, hc, h02]); omega
    subst ht0 ht0'
    exact ⟨by rw [S9A_gV_eq e d _ hab], by rw [S9A_gV_eq e d _ hab']⟩
  · rintro ⟨hy', hz'⟩
    simp only [Option.some.injEq] at hy' hz'
    subst hy' hz'
    have e1 := S9A_gV_eq e d s((P u v).getD 0 (φ u), (P u v).getD 1 (φ u)) (hadj1 0 (by omega))
    have e2 := S9A_gV_eq e d s((P u w).getD 0 (φ u), (P u w).getD 1 (φ u)) (hadj2 0 (by omega))
    rw [e1, e2, S9s_lg_adj]
    refine ⟨fun h => ?_, φ u, ?_, ?_⟩
    rotate_left
    · exact Sym2.mem_iff.mpr (Or.inl h01.symm)
    · exact Sym2.mem_iff.mpr (Or.inl h02.symm)
    apply S9A_disj hS e d huv huw hne _ hy
    rw [e1, h, ← e2]; exact hz
theorem S9A_parity (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V)
    (col : H.Coloring (Fin 2)) :
    ∃ cj : W → ZMod 2, ∀ u v, J.Adj u v →
      cj u + cj v = ((S9A_R H e d φ P u v).length : ZMod 2) := by
  refine ⟨fun u => ((col (φ u)).val : ZMod 2), fun u v huv => ?_⟩
  obtain ⟨-, hadj, hl, h0, hL, -⟩ := S9d_track J H φ P hS u v huv
  have hp := S9d_parity H col (fun t => (P u v).getD t (φ u)) _ hadj ((P u v).length - 1)
    (by omega)
  simp only [hL, h0] at hp
  rw [S9A_R_len, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  have ha := (col (φ u)).isLt
  have hb := (col (φ v)).isLt
  rw [Fin.ext_iff, Nat.even_iff] at hp
  by_cases hc : (col (φ v)).val = (col (φ u)).val
  · have := hp.mp hc; omega
  · have : ¬ ((P u v).length - 1) % 2 = 0 := fun h => hc (hp.mpr h)
    omega
theorem S9A_isApp (hS : IsSubdivisionVia J H φ P) (e : H.lineGraph ↪g G) (d : V)
    (col : H.Coloring (Fin 2)) : SPGT.IsAppearance J G (S9A_R H e d φ P) := by
  refine ⟨fun u v huv => ⟨?_, S9A_R_rev hS e d huv⟩, ?_, ?_, ?_, S9A_parity hS e d col⟩
  · obtain ⟨hi, hadj, hl, -, -, -⟩ := S9d_track J H φ P hS u v huv
    exact S9A_path e d _ _ hi hadj hl
  · intro u v w x huv hwx hne y hy hy'
    exact S9A_disj hS e d huv hwx hne y hy hy'
  · intro u v w x huv hwx h1 h2 h3 h4 y hy z hz
    exact S9A_nonadj hS e d huv hwx h1 h2 h3 h4 y hy z hz
  · intro u v w huv huw hvw y hy z hz
    exact S9A_shared hS e d huv huw hvw y hy z hz
end bridge
theorem S9A_lg_emb {α β : Type*} {A : SimpleGraph α} {B : SimpleGraph β} (ψ : α → β)
    (hψ : Function.Injective ψ) (hadj : ∀ a b, A.Adj a b → B.Adj (ψ a) (ψ b)) :
    Nonempty (A.lineGraph ↪g B.lineGraph) := by
  have hmem : ∀ x : Sym2 α, x ∈ A.edgeSet → Sym2.map ψ x ∈ B.edgeSet := by
    intro x
    induction x using Sym2.ind with
    | h a b => intro h; simpa using hadj a b h
  let f : A.edgeSet → B.edgeSet := fun x => ⟨Sym2.map ψ x, hmem x x.2⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact Sym2.map.injective hψ (congrArg Subtype.val h)
  refine ⟨⟨⟨f, hf⟩, ?_⟩⟩
  intro x y
  simp only [Function.Embedding.coeFn_mk, SimpleGraph.lineGraph_adj_iff_exists]
  rw [hf.ne_iff]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨w, h1, h2⟩
    simp only [f, Sym2.mem_map] at h1 h2
    obtain ⟨a, ha, rfl⟩ := h1
    obtain ⟨b, hb, hab⟩ := h2
    rw [hψ hab] at hb
    exact ⟨a, ha, hb⟩
  · rintro ⟨w, h1, h2⟩
    exact ⟨ψ w, Sym2.mem_map.mpr ⟨w, h1, rfl⟩, Sym2.mem_map.mpr ⟨w, h2, rfl⟩⟩
theorem S9A_trk_adj {α : Type*} (R : α → α → Prop) (p : List α) (a b : α) (hab : a ≠ b)
    (hp : p.IsChain R) (ha : p.head? = some a) (hb : p.getLast? = some b)
    (hi : p.tail.dropLast = []) : R a b := by
  rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩
  · simp at ha
  · simp at ha hb; exact absurd (ha.symm.trans hb) hab
  · simp at ha hb; subst ha hb; simpa using hp
  · simp at hi
theorem S9A_not_K4 {m : ℕ} (J' : SimpleGraph (Fin m))
    (hE : IsEnlargement (⊤ : SimpleGraph (Fin 4)) J') (hK4 : SPGT.IsK4Graph J') : False := by
  obtain ⟨-, K, hKne, φ', P', hS'⟩ := hE
  obtain ⟨ι⟩ := hK4
  have hm : m = 4 := by simpa using Fintype.card_congr ι.toEquiv
  subst hm
  let ψ : Fin 4 → Fin 4 := fun i => (φ' i : Fin 4)
  have hψ : Function.Injective ψ := fun i j h => hS'.1 (Subtype.ext h)
  have hsurj := Finite.injective_iff_surjective.mp hψ
  have hrange : ∀ z : K.verts, z ∈ Set.range φ' := by
    intro z; obtain ⟨i, hi⟩ := hsurj z.1; exact ⟨i, Subtype.ext hi⟩
  apply hKne
  have hadj : ∀ a b, J'.Adj a b → K.Adj a b := by
    intro a b hab
    obtain ⟨i, rfl⟩ := hsurj a
    obtain ⟨j, rfl⟩ := hsurj b
    have hij : i ≠ j := by rintro rfl; exact hab.ne rfl
    obtain ⟨⟨-, -, hch⟩, hh, hl, -, hint⟩ := hS'.2.1 i j (by simpa using hij)
    have hi : (P' i j).tail.dropLast = [] :=
      List.eq_nil_iff_forall_not_mem.mpr (fun z hz => hint z hz (hrange z))
    exact S9A_trk_adj K.coe.Adj (P' i j) (φ' i) (φ' j) (fun h => hij (hS'.1 h)) hch hh hl hi
  refine SimpleGraph.Subgraph.ext ?_ ?_
  · ext a
    simp only [SimpleGraph.Subgraph.verts_top, Set.mem_univ, iff_true]
    obtain ⟨i, rfl⟩ := hsurj a
    exact (φ' i).2
  · funext a b
    apply propext
    simp only [SimpleGraph.Subgraph.top_adj]
    exact ⟨fun h => K.adj_sub h, hadj a b⟩
theorem S9A_J_edge {m : ℕ} (J' : SimpleGraph (Fin m))
    (hE : IsEnlargement (⊤ : SimpleGraph (Fin 4)) J') : ∃ a b, J'.Adj a b := by
  obtain ⟨-, K, -, φ', P', hS'⟩ := hE
  obtain ⟨-, hadj, hl, -, -, -⟩ := S9d_track _ _ φ' P' hS' 0 1 (by simp)
  exact ⟨_, _, K.adj_sub (hadj 0 (by omega))⟩
theorem S9A_core {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hE : EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G)
    (hnd : ¬ HasNondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) G) :
    Nonempty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ↪g G) := by
  obtain ⟨m, J', hEn, n, H, ⟨φ, P, hS⟩, hbip, ⟨e⟩⟩ := hE
  obtain ⟨col⟩ := hbip
  obtain ⟨a, b, hab⟩ := S9A_J_edge J' hEn
  obtain ⟨-, hadjH, hl, -, -, -⟩ := S9d_track J' H φ P hS a b hab
  let d : V := e ⟨s((P a b).getD 0 (φ a), (P a b).getD (0 + 1) (φ a)), hadjH 0 (by omega)⟩
  have hR := S9A_isApp hS e d col
  have h3 : SPGT.IsThreeConn J' := by
    obtain ⟨hc, hconn⟩ := hEn.1
    refine ⟨by simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hc; simp; omega, fun S hS2 => hconn _ ?_⟩
    rwa [Set.ncard_coe_finset]
  rcases SPGT.S58.crst_5_3 J' h3 G _ hR with hK33 | hK4 | hN
  · obtain ⟨⟨ι⟩, hlen⟩ := hK33
    have hadj2 : ∀ x y, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y →
        H.Adj (φ (ι.symm x)) (φ (ι.symm y)) := by
      intro x y hxy
      have hJ : J'.Adj (ι.symm x) (ι.symm y) := ι.symm.map_adj_iff.mpr hxy
      have hL := hlen _ _ hJ
      rw [S9A_R_len] at hL
      obtain ⟨-, hadj', -, h0, hlast, -⟩ := S9d_track J' H φ P hS _ _ hJ
      have e1 : (P (ι.symm x) (ι.symm y)).length - 1 = 0 + 1 := by omega
      have := hadj' 0 (by omega)
      rw [e1] at hlast
      rwa [h0, hlast] at this
    obtain ⟨f⟩ := S9A_lg_emb (fun x => φ (ι.symm x)) (hS.1.comp ι.symm.injective) hadj2
    exact ⟨f.trans e⟩
  · exact (S9A_not_K4 J' hEn hK4).elim
  · exact (hnd (S9c_nondeg_conv G hN)).elim
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h1 : ¬ HasNondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) G)
    (h2 : ¬ HasNondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hK33 : IsEmpty ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph ↪g G)) :
    ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ := by
  refine ⟨fun hE => ?_, fun hE => ?_⟩
  · obtain ⟨f⟩ := S9A_core G hE h1
    exact hK33.false f
  · obtain ⟨f⟩ := S9k_lk33_compl G (S9A_core Gᶜ hE h2)
    exact hK33.false f
