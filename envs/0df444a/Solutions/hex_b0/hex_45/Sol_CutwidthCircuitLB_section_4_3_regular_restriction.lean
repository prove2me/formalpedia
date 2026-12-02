-- Prove2me | solution 1 for CutwidthCircuitLB.section_4_3_regular_restriction
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:43:31.465073+00:00
-- url     : https://prove2.me/submissions/afeb9c9f-5dfe-41e0-be81-b092b0ea6068

import Mathlib
import Definitions.hex_ee.hex_a6.Def_CombOpt_MatchingPolytope_Graph
import Definitions.hex_f8.hex_4a.Def_CombOpt_MatchingPolytope_Graph_IsLoopless
import Definitions.hex_ad.hex_49.Def_CutwidthCircuitLB_IsSubcubic
import Definitions.hex_e8.hex_24.Def_CutwidthCircuitLB_IsConnected
import Definitions.hex_b0.hex_f5.Def_CutwidthCircuitLB_edgeMultiset
import Definitions.hex_b4.hex_d1.Def_CutwidthCircuitLB_cutSize
import Definitions.hex_b8.hex_2b.Def_CutwidthCircuitLB_CutwidthLE
import Definitions.hex_8a.hex_ee.Def_CutwidthCircuitLB_CubicCutwidthAtMost
import Definitions.hex_65.hex_aa.Def_CutwidthCircuitLB_CubicCutwidthAtMost3Reg

namespace CutwidthCircuitLB
namespace Dev50

section Count
variable {V : Type*}

/-- Weighted edge count: each edge `s(a,b)` contributes `g a b + g b a`. -/
def cnt (E : Multiset (Sym2 V)) (g : V → V → ℕ) : ℕ :=
  (E.map (Sym2.lift ⟨fun a b => g a b + g b a, fun a b => add_comm _ _⟩)).sum

theorem cnt_mono (E : Multiset (Sym2 V)) {g g' : V → V → ℕ} (h : ∀ a b, g a b ≤ g' a b) :
    cnt E g ≤ cnt E g' := by
  unfold cnt
  apply Multiset.sum_map_le_sum_map
  intro e _
  induction e using Sym2.ind with
  | h a b => simpa [Sym2.lift_mk] using add_le_add (h a b) (h b a)

theorem cnt_congr (E : Multiset (Sym2 V)) {g g' : V → V → ℕ} (h : ∀ a b, g a b = g' a b) :
    cnt E g = cnt E g' :=
  le_antisymm (cnt_mono E fun a b => (h a b).le) (cnt_mono E fun a b => (h a b).ge)

theorem cnt_add (E : Multiset (Sym2 V)) (g g' : V → V → ℕ) :
    cnt E (fun a b => g a b + g' a b) = cnt E g + cnt E g' := by
  unfold cnt
  rw [← Multiset.sum_map_add]
  congr 1
  apply Multiset.map_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h a b => simp [Sym2.lift_mk]; ring

theorem cnt_zero (E : Multiset (Sym2 V)) : cnt E (fun _ _ => 0) = 0 := by
  unfold cnt
  simp [Sym2.lift_mk]
  apply Multiset.sum_eq_zero
  intro x hx
  obtain ⟨e, _, rfl⟩ := Multiset.mem_map.1 hx
  induction e using Sym2.ind with
  | h a b => simp [Sym2.lift_mk]

theorem cnt_sum (E : Multiset (Sym2 V)) {ι : Type*} (s : Finset ι) (g : ι → V → V → ℕ) :
    cnt E (fun a b => ∑ i ∈ s, g i a b) = ∑ i ∈ s, cnt E (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cnt_zero E
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [cnt_add, ih]

theorem one_le_cnt_of_mem (E : Multiset (Sym2 V)) (g : V → V → ℕ) {x y : V}
    (h : s(x, y) ∈ E) (hg : 1 ≤ g x y + g y x) : 1 ≤ cnt E g := by
  unfold cnt
  refine le_trans ?_ (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ h))
  simpa [Sym2.lift_mk] using hg

theorem countP_eq_sum (E : Multiset (Sym2 V)) (p : Sym2 V → Prop) [DecidablePred p] :
    E.countP p = (E.map (fun e => if p e then 1 else 0)).sum := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.countP_cons, ih]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    split_ifs <;> omega

/-- edges leaving the set `P` (counted once each) -/
def og (P : V → Prop) [DecidablePred P] (a b : V) : ℕ := if P a ∧ ¬ P b then 1 else 0

theorem cutSize_eq_cnt {N : ℕ} (E : Multiset (Sym2 (Fin N))) (π : Equiv.Perm (Fin N)) (i : ℕ) :
    cutSize E π i = cnt E (og (fun v => (π.symm v).val < i)) := by
  unfold cutSize cnt
  rw [countP_eq_sum]
  congr 1
  apply Multiset.map_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h a b =>
    simp only [Sym2.lift_mk, og]
    by_cases ha : (π.symm a).val < i <;> by_cases hb : (π.symm b).val < i <;> simp [ha, hb]

end Count

section Lists

theorem exists_perm_of_list {N : ℕ} (L : List (Fin N)) (hnd : L.Nodup) (hall : ∀ v, v ∈ L) :
    ∃ π : Equiv.Perm (Fin N), ∀ i v, (π.symm v).val < i ↔ v ∈ L.take i := by
  have hlen : L.length = N := by
    have := List.toFinset_card_of_nodup hnd
    have h2 : L.toFinset = Finset.univ := by ext v; simp [hall]
    rw [h2] at this; simpa using this.symm
  let e : Fin L.length ≃ Fin N := hnd.getEquivOfForallMemList L hall
  let π : Equiv.Perm (Fin N) := (finCongr hlen.symm).trans e
  refine ⟨π, fun i v => ?_⟩
  have hv : π.symm v = Fin.cast hlen (e.symm v) := by
    simp [π, finCongr]
  have hLe : L[(e.symm v).val] = v := by
    have := e.apply_symm_apply v
    simpa [e, List.Nodup.getEquivOfForallMemList] using this
  rw [hv]
  simp only [Fin.val_cast]
  constructor
  · intro h
    rw [List.mem_take_iff_getElem]
    exact ⟨(e.symm v).val, by simp [hlen]; omega, hLe⟩
  · intro h
    rw [List.mem_take_iff_getElem] at h
    obtain ⟨j, hj, hjv⟩ := h
    have : (e.symm v).val = j := by
      have h1 := (List.Nodup.getElem_inj_iff hnd).1 (hLe.trans hjv.symm)
      exact h1
    simp at hj
    omega

theorem list_of_perm {h : ℕ} (π : Equiv.Perm (Fin h)) :
    ∃ L : List (Fin h), L.Nodup ∧ (∀ v, v ∈ L) ∧ L.length = h ∧
      ∀ i v, v ∈ L.take i ↔ (π.symm v).val < i := by
  refine ⟨List.ofFn π, ?_, ?_, by simp, ?_⟩
  · exact List.nodup_ofFn.2 π.injective
  · intro v; simp [List.mem_ofFn]; exact π.surjective v
  · intro i v
    rw [List.mem_take_iff_getElem]
    constructor
    · rintro ⟨j, hj, hjv⟩
      simp at hj hjv
      have : π.symm v = ⟨j, hj.2⟩ := by
        rw [← hjv]; simp
      rw [this]; simpa using hj.1
    · intro hv
      refine ⟨(π.symm v).val, by simp; omega, ?_⟩
      simp

end Lists

section Expand

variable {N : ℕ} {K : Type*} [DecidableEq K]

theorem prefix_decomp (E : Multiset (Sym2 (Fin N))) (c : Fin N → K) (Lk : K → List (Fin N))
    (hmem : ∀ k v, v ∈ Lk k ↔ c v = k) (D : ℕ)
    (hD : ∀ k, ∀ i < (Lk k).length, cnt E (og (· ∈ (Lk k).take i)) ≤ D) :
    ∀ (Lker : List K) (i : ℕ), i ≤ (Lker.flatMap Lk).length →
      ∃ j ≤ Lker.length, ∃ T : List (Fin N),
        (∀ v, v ∈ (Lker.flatMap Lk).take i ↔ (c v ∈ Lker.take j ∨ v ∈ T)) ∧
        cnt E (og (· ∈ T)) ≤ D := by
  intro Lker
  induction Lker with
  | nil =>
    intro i hi
    simp at hi
    subst hi
    refine ⟨0, le_rfl, [], by simp, ?_⟩
    have : cnt E (og (· ∈ ([] : List (Fin N)))) = 0 := by
      exact (cnt_congr E (g' := fun _ _ => 0) (by intro a b; simp [og])).trans (cnt_zero E)
    omega
  | cons k rest ih =>
    intro i hi
    rw [List.flatMap_cons] at hi ⊢
    by_cases hik : i < (Lk k).length
    · refine ⟨0, by simp, (Lk k).take i, ?_, hD k i hik⟩
      intro v
      rw [List.take_append_of_le_length hik.le]
      simp
    · push_neg at hik
      have hi' : i - (Lk k).length ≤ (rest.flatMap Lk).length := by
        rw [List.length_append] at hi; omega
      obtain ⟨j, hj, T, hT, hTc⟩ := ih _ hi'
      refine ⟨j + 1, by simp; omega, T, ?_, hTc⟩
      intro v
      rw [List.take_append, List.take_of_length_le hik, List.mem_append, hT, List.take_succ_cons,
        List.mem_cons, hmem]
      tauto

theorem expand_cut (E : Multiset (Sym2 (Fin N))) (c : Fin N → K) (Lk : K → List (Fin N))
    (hmem : ∀ k v, v ∈ Lk k ↔ c v = k) (D w : ℕ)
    (hD : ∀ k, ∀ i < (Lk k).length, cnt E (og (· ∈ (Lk k).take i)) ≤ D)
    (Lker : List K)
    (hker : ∀ j ≤ Lker.length,
      cnt E (fun a b => if c a ∈ Lker.take j ∧ ¬ c b ∈ Lker.take j then 1 else 0) ≤ w) :
    ∀ i ≤ (Lker.flatMap Lk).length, cnt E (og (· ∈ (Lker.flatMap Lk).take i)) ≤ w + D := by
  intro i hi
  obtain ⟨j, hj, T, hT, hTc⟩ := prefix_decomp E c Lk hmem D hD Lker i hi
  have h1 : cnt E (og (· ∈ (Lker.flatMap Lk).take i)) ≤
      cnt E (fun a b => (if c a ∈ Lker.take j ∧ ¬ c b ∈ Lker.take j then 1 else 0) +
        og (· ∈ T) a b) := by
    apply cnt_mono
    intro a b
    simp only [og, hT]
    split_ifs <;> first | omega | (exfalso; tauto)
  rw [cnt_add] at h1
  have := hker j hj
  omega

end Expand


section Forward

theorem forward_dir (a : ℝ) (h : CubicCutwidthAtMost a) : CubicCutwidthAtMost3Reg a := by
  classical
  intro β hβ
  obtain ⟨r, hr, hall⟩ := h β hβ
  refine ⟨r, hr, ?_⟩
  intro N H _ hconn hreg
  let M := H.edgeFinset.card
  let e : Fin M ≃ H.edgeFinset := (H.edgeFinset.equivFin).symm
  let G : CombOpt.MatchingPolytope.Graph (Fin N) (Fin M) := ⟨fun i => (e i).val⟩
  have hE : edgeMultiset G = H.edgeFinset.val := by
    have h1 : Finset.univ.val.map (fun i : Fin M => (e i).val) =
        (Finset.univ.val.map e).map Subtype.val := by rw [Multiset.map_map]; rfl
    have h2 : Finset.univ.val.map e = (Finset.univ : Finset H.edgeFinset).val := by
      have := Finset.map_univ_equiv e
      exact congrArg Finset.val this
    unfold edgeMultiset
    show Finset.univ.val.map (fun i : Fin M => (e i).val) = _
    rw [h1, h2]
    simp [Finset.univ_eq_attach]
    exact Multiset.attach_map_val _
  have hmem : ∀ x y : Fin N, (∃ i : Fin M, G.ends i = s(x, y)) ↔ H.Adj x y := by
    intro x y
    constructor
    · rintro ⟨i, hi⟩
      have := (e i).2
      rw [SimpleGraph.mem_edgeFinset] at this
      have h3 : (e i).val = s(x, y) := hi
      rw [h3] at this
      exact this
    · intro hxy
      refine ⟨e.symm ⟨s(x, y), by simpa using hxy⟩, ?_⟩
      show (e (e.symm _)).val = _
      simp
  have hc : IsConnected G := by
    unfold IsConnected
    have : SimpleGraph.fromRel (fun u v : Fin N => ∃ e : Fin M, G.ends e = s(u, v)) = H := by
      ext x y
      simp only [SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨hne, h | h⟩
        · exact (hmem x y).1 h
        · exact ((hmem y x).1 h).symm
      · intro hxy
        exact ⟨hxy.ne, Or.inl ((hmem x y).2 hxy)⟩
    rw [this]; exact hconn
  have hl : G.IsLoopless := by
    intro i hi
    have := (e i).2
    rw [SimpleGraph.mem_edgeFinset] at this
    exact SimpleGraph.not_isDiag_of_mem_edgeSet H this hi
  have hs : IsSubcubic G := by
    intro v
    have h1 : (Finset.univ.filter (fun i : Fin M => v ∈ G.ends i)).card = H.degree v := by
      rw [← SimpleGraph.card_incidenceFinset_eq_degree]
      apply Finset.card_bij (fun i _ => (e i).val)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨SimpleGraph.mem_edgeFinset.1 (e i).2, hi⟩
      · intro i _ j _ hij
        exact e.injective (Subtype.ext hij)
      · intro x hx
        rw [SimpleGraph.mem_incidenceFinset] at hx
        refine ⟨e.symm ⟨x, by simpa using hx.1⟩, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        show v ∈ (e (e.symm _)).val
        simpa using hx.2
    rw [h1, hreg.degree_eq]
  have := hall N M G hc hl hs
  rw [hE] at this
  exact this

end Forward


theorem clog_step {b n : ℕ} (hb : 1 ≤ b) (h : 2 * b ≤ n) : Nat.clog 2 b + 1 ≤ Nat.clog 2 n := by
  rw [Nat.clog_of_two_le (by norm_num) (by omega : 2 ≤ n)]
  have := Nat.clog_mono_right 2 (show b ≤ (n + 2 - 1) / 2 by omega)
  omega

theorem cnt_swap {V : Type*} (E : Multiset (Sym2 V)) (g : V → V → ℕ) :
    cnt E (fun a b => g b a) = cnt E g := by
  unfold cnt
  congr 1
  apply Multiset.map_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h a b => simp [Sym2.lift_mk, add_comm]

theorem og_union_le {V : Type*} (E : Multiset (Sym2 V)) (P Q : V → Prop) [DecidablePred P]
    [DecidablePred Q] : cnt E (og (fun v => P v ∨ Q v)) ≤ cnt E (og P) + cnt E (og Q) := by
  rw [← cnt_add]
  apply cnt_mono
  intro a b
  simp only [og]
  split_ifs <;> first | omega | (exfalso; tauto)

section Merge
variable {N : ℕ}

structure St (E : Multiset (Sym2 (Fin N))) where
  c : Fin N → Fin N
  Lk : Fin N → List (Fin N)
  hmem : ∀ l v, v ∈ Lk l ↔ c v = l
  hnd : ∀ l, (Lk l).Nodup
  hout : ∀ l, cnt E (fun a b => if c a = l ∧ c b ≠ l then 1 else 0) ≤ 3
  hpre : ∀ l, ∀ i < (Lk l).length, cnt E (og (· ∈ (Lk l).take i)) ≤ 3 * Nat.clog 2 (Lk l).length

namespace St
variable {E : Multiset (Sym2 (Fin N))}

def outc (s : St E) (l : Fin N) : ℕ := cnt E (fun a b => if s.c a = l ∧ s.c b ≠ l then 1 else 0)
def wc (s : St E) (l1 l2 : Fin N) : ℕ := cnt E (fun a b => if s.c a = l1 ∧ s.c b = l2 then 1 else 0)
def Phi (s : St E) : ℕ := cnt E (fun a b => if s.c a ≠ s.c b then 1 else 0)
def np (s : St E) : ℕ := (Finset.univ.filter (fun l => s.Lk l ≠ [])).card

theorem wc_comm (s : St E) (l1 l2 : Fin N) : s.wc l1 l2 = s.wc l2 l1 := by
  unfold wc
  rw [← cnt_swap E (fun a b => if s.c a = l2 ∧ s.c b = l1 then 1 else 0)]
  apply cnt_congr
  intro a b
  simp only [and_comm]

end St

theorem merge {E : Multiset (Sym2 (Fin N))} (s : St E) (l1 l2 : Fin N) (h12 : l1 ≠ l2)
    (h1 : s.Lk l1 ≠ []) (h2 : s.Lk l2 ≠ [])
    (hsz : (s.Lk l2).length ≤ (s.Lk l1).length) (hr : 1 ≤ s.wc l1 l2)
    (hc : s.outc l1 ≤ 2 ∨ s.outc l2 ≤ 2 ∨ 2 ≤ s.wc l1 l2) :
    ∃ s' : St E, s'.np + 1 = s.np ∧ s'.Phi + 2 * s.wc l1 l2 = s.Phi := by
  classical
  let c' : Fin N → Fin N := fun v => if s.c v = l2 then l1 else s.c v
  let Lk' : Fin N → List (Fin N) := fun l =>
    if l = l1 then s.Lk l1 ++ s.Lk l2 else if l = l2 then [] else s.Lk l
  have hc'1 : ∀ v, c' v = l1 ↔ (s.c v = l1 ∨ s.c v = l2) := by
    intro v; simp only [c']; split_ifs with h <;> simp [h]
  have hc'2 : ∀ v, c' v ≠ l2 := by
    intro v; simp only [c']; split_ifs with h
    · exact h12
    · exact h
  have hc'o : ∀ v l, l ≠ l1 → l ≠ l2 → (c' v = l ↔ s.c v = l) := by
    intro v l hl1 hl2; simp only [c']; split_ifs with h
    · simp [h, Ne.symm hl1, Ne.symm hl2]
    · rfl
  -- pointwise identities
  let B : Fin N → Fin N → ℕ := fun a b => if s.c a = l1 ∧ s.c b = l2 then 1 else 0
  have hB : s.wc l1 l2 = cnt E B := rfl
  have key : ∀ A : Fin N → Fin N → ℕ,
      cnt E (fun a b => A a b + (B a b + B b a)) = cnt E A + 2 * cnt E B := by
    intro A
    rw [cnt_add, cnt_add, cnt_swap E B]; ring
  have hw : ∀ a b, (if c' a = l1 ∧ c' b ≠ l1 then 1 else 0) + (B a b + B b a)
      = (if s.c a = l1 ∧ s.c b ≠ l1 then 1 else 0) + (if s.c a = l2 ∧ s.c b ≠ l2 then 1 else 0) := by
    intro a b
    simp only [hc'1, B]
    split_ifs <;> first | omega | (exfalso; simp_all)
  have hP : ∀ a b, (if c' a ≠ c' b then 1 else 0) + (B a b + B b a)
      = (if s.c a ≠ s.c b then 1 else 0) := by
    intro a b
    simp only [B, c']
    split_ifs <;> first | omega | (exfalso; simp_all)
  have hoth : ∀ l, l ≠ l1 → l ≠ l2 → ∀ a b,
      (if c' a = l ∧ c' b ≠ l then 1 else 0) = (if s.c a = l ∧ s.c b ≠ l then 1 else 0) := by
    intro l hl1 hl2 a b
    simp only [ne_eq, hc'o a l hl1 hl2, hc'o b l hl1 hl2]
  have h2z : ∀ a b, (if c' a = l2 ∧ c' b ≠ l2 then 1 else 0) = 0 := by
    intro a b; simp [hc'2 a]
  have e1 : cnt E (fun a b => if c' a = l1 ∧ c' b ≠ l1 then 1 else 0) + 2 * s.wc l1 l2
      = s.outc l1 + s.outc l2 := by
    rw [hB, ← key, cnt_congr E hw, cnt_add]
    rfl
  have e2 : cnt E (fun a b => if c' a ≠ c' b then 1 else 0) + 2 * s.wc l1 l2 = s.Phi := by
    rw [hB, ← key]
    exact cnt_congr E hP
  have hnp : (Finset.univ.filter (fun l => Lk' l ≠ [])) =
      (Finset.univ.filter (fun l => s.Lk l ≠ [])).erase l2 := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Lk']
    by_cases hl1 : l = l1
    · rw [hl1]; simp [h1, h12]
    · by_cases hl2 : l = l2
      · rw [hl2]; simp [h12.symm]
      · simp [hl1, hl2]
  refine ⟨{ c := c', Lk := Lk', hmem := ?_, hnd := ?_, hout := ?_, hpre := ?_ }, ?_, ?_⟩
  · intro l v
    by_cases hl1 : l = l1
    · subst hl1; simp [Lk', s.hmem, hc'1]
    · by_cases hl2 : l = l2
      · subst hl2; simp [Lk', hl1, hc'2]
      · simp [Lk', hl1, hl2, s.hmem, hc'o v l hl1 hl2]
  · intro l
    by_cases hl1 : l = l1
    · subst hl1
      simp only [Lk', if_true]
      rw [List.nodup_append]
      refine ⟨s.hnd _, s.hnd _, ?_⟩
      intro x hx y hy hxy
      subst hxy
      rw [s.hmem] at hx hy
      exact h12 (hx.symm.trans hy)
    · by_cases hl2 : l = l2
      · subst hl2; simp [Lk', hl1]
      · simp [Lk', hl1, hl2, s.hnd]
  · intro l
    by_cases hl1 : l = l1
    · subst hl1
      have o1 : s.outc l ≤ 3 := s.hout l
      have o2 : s.outc l2 ≤ 3 := s.hout l2
      show cnt E (fun a b => if c' a = l ∧ c' b ≠ l then 1 else 0) ≤ 3
      omega
    · by_cases hl2 : l = l2
      · subst hl2
        show cnt E (fun a b => if c' a = l ∧ c' b ≠ l then 1 else 0) ≤ 3
        rw [cnt_congr E h2z, cnt_zero]; omega
      · show cnt E (fun a b => if c' a = l ∧ c' b ≠ l then 1 else 0) ≤ 3
        rw [cnt_congr E (hoth l hl1 hl2)]
        exact s.hout l
  · intro l
    by_cases hl1 : l = l1
    · have e : Lk' l = s.Lk l1 ++ s.Lk l2 := by simp [Lk', hl1]
      show ∀ i < (Lk' l).length, cnt E (og (· ∈ (Lk' l).take i)) ≤ 3 * Nat.clog 2 (Lk' l).length
      rw [e]
      intro i hi
      rw [List.length_append] at hi ⊢
      have hB1 : 1 ≤ (s.Lk l2).length := List.length_pos_iff.2 h2
      have hA1 : 0 < (s.Lk l1).length := List.length_pos_iff.2 h1
      by_cases hia : i < (s.Lk l1).length
      · rw [List.take_append_of_le_length hia.le]
        have := s.hpre l1 i hia
        have := Nat.clog_mono_right 2
          (show (s.Lk l1).length ≤ (s.Lk l1).length + (s.Lk l2).length by omega)
        omega
      · push_neg at hia
        rw [List.take_append, List.take_of_length_le hia]
        have hlt : i - (s.Lk l1).length < (s.Lk l2).length := by omega
        have t1 := s.hpre l2 _ hlt
        have t2 : cnt E (og (· ∈ s.Lk l1)) ≤ 3 := by
          have := s.hout l1
          calc _ = cnt E (fun a b => if s.c a = l1 ∧ s.c b ≠ l1 then 1 else 0) :=
                cnt_congr E (by intro a b; simp [og, s.hmem])
            _ ≤ 3 := this
        have t3 : cnt E (og (· ∈ s.Lk l1 ++ (s.Lk l2).take (i - (s.Lk l1).length))) ≤
            cnt E (og (· ∈ s.Lk l1)) + cnt E (og (· ∈ (s.Lk l2).take (i - (s.Lk l1).length))) := by
          refine le_trans (le_of_eq (cnt_congr E (g' := og (fun v => v ∈ s.Lk l1 ∨
            v ∈ (s.Lk l2).take (i - (s.Lk l1).length)) ) ?_)) (og_union_le E _ _)
          intro a b; simp [og]
        have t4 := clog_step hB1
          (show 2 * (s.Lk l2).length ≤ (s.Lk l1).length + (s.Lk l2).length by omega)
        omega
    · by_cases hl2 : l = l2
      · have e : Lk' l = [] := by simp only [Lk', if_neg hl1, if_pos hl2]
        show ∀ i < (Lk' l).length, cnt E (og (· ∈ (Lk' l).take i)) ≤ 3 * Nat.clog 2 (Lk' l).length
        rw [e]; simp
      · have e : Lk' l = s.Lk l := by simp [Lk', hl1, hl2]
        show ∀ i < (Lk' l).length, cnt E (og (· ∈ (Lk' l).take i)) ≤ 3 * Nat.clog 2 (Lk' l).length
        rw [e]; exact s.hpre l
  · show (Finset.univ.filter (fun l => Lk' l ≠ [])).card + 1 = _
    rw [hnp]
    exact Finset.card_erase_add_one (by simp [h2])
  · exact (by
      show cnt E (fun a b => if c' a ≠ c' b then 1 else 0) + 2 * s.wc l1 l2 = s.Phi
      exact e2)

def Terminal {E : Multiset (Sym2 (Fin N))} (s : St E) : Prop :=
  ∀ l1 l2, l1 ≠ l2 → s.Lk l1 ≠ [] → s.Lk l2 ≠ [] → 1 ≤ s.wc l1 l2 →
    ¬ (s.outc l1 ≤ 2 ∨ s.outc l2 ≤ 2 ∨ 2 ≤ s.wc l1 l2)

theorem compress {E : Multiset (Sym2 (Fin N))} :
    ∀ (n : ℕ) (s0 : St E), s0.np = n → ∃ s : St E, Terminal s ∧
      (s.Phi : ℤ) - 2 * s.np ≤ (s0.Phi : ℤ) - 2 * s0.np := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s0 hn
    by_cases ht : Terminal s0
    · exact ⟨s0, ht, le_rfl⟩
    · unfold Terminal at ht
      push_neg at ht
      obtain ⟨l1, l2, h12, h1, h2, hr, hc⟩ := ht
      rcases le_total (s0.Lk l2).length (s0.Lk l1).length with hsz | hsz
      · obtain ⟨s', hnp, hphi⟩ := merge s0 l1 l2 h12 h1 h2 hsz hr hc
        obtain ⟨s'', ht'', hle⟩ := ih s'.np (by omega) s' rfl
        exact ⟨s'', ht'', by omega⟩
      · have hw := s0.wc_comm l2 l1
        have hr' : 1 ≤ s0.wc l2 l1 := by omega
        have hc' : s0.outc l2 ≤ 2 ∨ s0.outc l1 ≤ 2 ∨ 2 ≤ s0.wc l2 l1 := by
          rw [hw]; tauto
        obtain ⟨s', hnp, hphi⟩ := merge s0 l2 l1 h12.symm h2 h1 hsz hr' hc'
        obtain ⟨s'', ht'', hle⟩ := ih s'.np (by omega) s' rfl
        exact ⟨s'', ht'', by omega⟩

/-- initial state: singletons -/
def initSt (E : Multiset (Sym2 (Fin N)))
    (hdeg : ∀ l : Fin N, cnt E (fun a b => if a = l ∧ b ≠ l then 1 else 0) ≤ 3) : St E where
  c := id
  Lk := fun l => [l]
  hmem := by intro l v; simp [eq_comm]
  hnd := by intro l; simp
  hout := by intro l; simpa using hdeg l
  hpre := by
    intro l i hi
    simp at hi
    subst hi
    have h0 : cnt E (og (· ∈ List.take 0 [l])) = 0 := by
      exact (cnt_congr E (g' := fun _ _ => 0) (by intro a b; simp [og])).trans (cnt_zero E)
    omega

end Merge

section Kernel
variable {N h : ℕ}

def wk (E : Multiset (Sym2 (Fin N))) (c : Fin N → Fin h) (i j : Fin h) : ℕ :=
  cnt E (fun a b => if c a = i ∧ c b = j then 1 else 0)

theorem wk_symm (E : Multiset (Sym2 (Fin N))) (c : Fin N → Fin h) (i j : Fin h) :
    wk E c i j = wk E c j i := by
  unfold wk
  rw [← cnt_swap E (fun a b => if c a = j ∧ c b = i then 1 else 0)]
  apply cnt_congr
  intro a b
  simp only [and_comm]

def KG (E : Multiset (Sym2 (Fin N))) (c : Fin N → Fin h) : SimpleGraph (Fin h) where
  Adj i j := i ≠ j ∧ 1 ≤ wk E c i j
  symm := ⟨fun i j hij => ⟨hij.1.symm, by rw [wk_symm]; exact hij.2⟩⟩
  loopless := ⟨fun i hi => hi.1 rfl⟩

theorem cnt_map (E : Multiset (Sym2 (Fin N))) (c : Fin N → Fin h) (g : Fin h → Fin h → ℕ) :
    cnt (E.map (Sym2.map c)) g = cnt E (fun a b => g (c a) (c b)) := by
  unfold cnt
  rw [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h a b => simp [Sym2.lift_mk, Function.comp]

/-- the quotient multiset without loops -/
def Eq' (E : Multiset (Sym2 (Fin N))) (c : Fin N → Fin h) : Multiset (Sym2 (Fin h)) :=
  (E.map (Sym2.map c)).filter (fun e => ¬ e.IsDiag)

theorem count_Eq' (E : Multiset (Sym2 (Fin N))) (c : Fin N → Fin h) {i j : Fin h} (hij : i ≠ j) :
    (Eq' E c).count s(i, j) = wk E c i j := by
  unfold Eq'
  rw [Multiset.count_filter_of_pos (by simpa using hij), Multiset.count_map,
    ← Multiset.countP_eq_card_filter, countP_eq_sum]
  unfold wk cnt
  congr 1
  apply Multiset.map_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h a b =>
    simp only [Sym2.lift_mk, Sym2.map_mk, Sym2.eq_iff]
    split_ifs <;> first | omega | (exfalso; simp_all) | (exfalso; tauto)

section
variable (E : Multiset (Sym2 (Fin N))) (c : Fin N → Fin h)

theorem Eq'_nodup (hs : ∀ i j, i ≠ j → wk E c i j ≤ 1) : (Eq' E c).Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro x
  induction x using Sym2.ind with
  | h i j =>
    by_cases hij : i = j
    · subst hij
      have : (Eq' E c).count s(i, i) = 0 := by
        apply Multiset.count_eq_zero_of_notMem
        simp [Eq', Multiset.mem_filter]
      omega
    · rw [count_Eq' E c hij]; exact hs i j hij

theorem mem_Eq' (i j : Fin h) : s(i, j) ∈ Eq' E c ↔ (KG E c).Adj i j := by
  by_cases hij : i = j
  · subst hij
    simp [Eq', Multiset.mem_filter, KG]
  · rw [← Multiset.count_pos, count_Eq' E c hij]
    simp [KG, hij]
    omega

theorem Eq'_eq (hs : ∀ i j, i ≠ j → wk E c i j ≤ 1) [DecidableRel (KG E c).Adj] :
    Eq' E c = (KG E c).edgeFinset.val := by
  rw [Multiset.Nodup.ext (Eq'_nodup E c hs) (KG E c).edgeFinset.nodup]
  intro x
  induction x using Sym2.ind with
  | h i j => simp [mem_Eq']

theorem cnt_filter_diag (F : Multiset (Sym2 (Fin h))) (P : Fin h → Prop) [DecidablePred P] :
    cnt (F.filter (fun e => ¬ e.IsDiag)) (og P) = cnt F (og P) := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons e F ih =>
    rw [Multiset.filter_cons]
    induction e using Sym2.ind with
    | h a b =>
      by_cases hab : a = b
      · subst hab
        have ih' := ih
        unfold cnt at ih' ⊢
        simpa [Sym2.lift_mk, og] using ih'
      · have ih' := ih
        unfold cnt at ih' ⊢
        simp [Multiset.map_add, Multiset.sum_add, hab, Sym2.lift_mk, ih']

theorem cutSize_kernel (hs : ∀ i j, i ≠ j → wk E c i j ≤ 1) [DecidableRel (KG E c).Adj]
    (π : Equiv.Perm (Fin h)) (i : ℕ) :
    cutSize (KG E c).edgeFinset.val π i =
      cnt E (fun a b => if (π.symm (c a)).val < i ∧ ¬ (π.symm (c b)).val < i then 1 else 0) := by
  rw [← Eq'_eq E c hs, cutSize_eq_cnt, Eq', cnt_filter_diag, cnt_map]
  rfl

theorem degree_kernel (hs : ∀ i j, i ≠ j → wk E c i j ≤ 1) [DecidableRel (KG E c).Adj]
    (i : Fin h) (hout : cnt E (fun a b => if c a = i ∧ c b ≠ i then 1 else 0) = 3) :
    (KG E c).degree i = 3 := by
  have h1 : cnt E (fun a b => if c a = i ∧ c b ≠ i then 1 else 0) =
      ∑ j ∈ Finset.univ.erase i, wk E c i j := by
    unfold wk
    rw [← cnt_sum]
    apply cnt_congr
    intro a b
    by_cases ha : c a = i
    · by_cases hb : c b = i
      · simp [ha, hb]
      · simp [ha, hb, Finset.sum_ite_eq, Ne.symm hb]
    · simp [ha]
  have h2 : ∑ j ∈ Finset.univ.erase i, wk E c i j =
      ∑ j ∈ Finset.univ.erase i, (if (KG E c).Adj i j then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have := hs i j (Ne.symm hji)
    by_cases hadj : (KG E c).Adj i j
    · rw [if_pos hadj]; exact le_antisymm this hadj.2
    · rw [if_neg hadj]
      have : ¬ 1 ≤ wk E c i j := fun hh => hadj ⟨Ne.symm hji, hh⟩
      omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have h3 : (Finset.univ.filter (fun j => (KG E c).Adj i j)) =
      (Finset.univ.erase i).filter (fun j => (KG E c).Adj i j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · intro hj; exact ⟨((KG E c).ne_of_adj hj).symm, hj⟩
    · intro hj; exact hj.2
  rw [h3, Finset.card_filter, ← h2, ← h1, hout]

theorem kernel_reach {E : Multiset (Sym2 (Fin N))} (c : Fin N → Fin h)
    {u v : Fin N} (p : (SimpleGraph.fromRel (fun a b : Fin N => s(a, b) ∈ E)).Walk u v) :
    (KG E c).Reachable (c u) (c v) := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u w v hadj p ih =>
    by_cases hcw : c u = c w
    · rw [hcw]; exact ih
    · have hadj' : (KG E c).Adj (c u) (c w) := by
        refine ⟨hcw, ?_⟩
        simp only [SimpleGraph.fromRel_adj] at hadj
        obtain ⟨_, h | h⟩ := hadj
        · refine one_le_cnt_of_mem E _ h ?_
          simp
        · refine one_le_cnt_of_mem E _ (x := w) (y := u) h ?_
          simp
      exact hadj'.reachable.trans ih

end
end Kernel

section Final
variable {N : ℕ}

theorem cnt_ne_loopless (E : Multiset (Sym2 (Fin N))) (hloop : ∀ e ∈ E, ¬ e.IsDiag) :
    cnt E (fun a b => if a ≠ b then 1 else 0) = 2 * Multiset.card E := by
  induction E using Multiset.induction_on with
  | empty => simp [cnt]
  | cons e F ih =>
    rw [Multiset.forall_mem_cons] at hloop
    have ih' := ih hloop.2
    have he := hloop.1
    unfold cnt at ih' ⊢
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := by simpa using he
      rw [Multiset.map_cons, Multiset.sum_cons, ih']
      simp only [Sym2.lift_mk]
      simp [hab, Ne.symm hab]
      ring

theorem reindex {E : Multiset (Sym2 (Fin N))} (s : St E) :
    ∃ (c' : Fin N → Fin s.np) (lab : Fin s.np → Fin N), Function.Injective lab ∧
      (∀ v, lab (c' v) = s.c v) ∧ (∀ i, s.Lk (lab i) ≠ []) ∧
      (∀ l, s.Lk l ≠ [] → ∃ i, lab i = l) := by
  classical
  let K : Finset (Fin N) := Finset.univ.filter (fun l => s.Lk l ≠ [])
  have hK : ∀ v, s.c v ∈ K := by
    intro v
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    have := (s.hmem (s.c v) v).2 rfl
    rw [h] at this; simp at this
  let e : K ≃ Fin K.card := K.equivFin
  refine ⟨fun v => e ⟨s.c v, hK v⟩, fun i => (e.symm i).val, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  · intro v; simp
  · intro i
    exact (Finset.mem_filter.1 (e.symm i).2).2
  · intro l hl
    refine ⟨e ⟨l, by simpa [K] using hl⟩, ?_⟩
    simp

theorem walk_cross {β : Type*} {E : Multiset (Sym2 (Fin N))} (c : Fin N → β) (l : β)
    {u v : Fin N} (p : (SimpleGraph.fromRel (fun a b : Fin N => s(a, b) ∈ E)).Walk u v)
    (hu : c u = l) (hv : c v ≠ l) : ∃ a b, s(a, b) ∈ E ∧ c a = l ∧ c b ≠ l := by
  induction p with
  | nil => exact absurd hu hv
  | @cons u w v hadj p ih =>
    by_cases hw : c w = l
    · exact ih hw hv
    · simp only [SimpleGraph.fromRel_adj] at hadj
      obtain ⟨_, h | h⟩ := hadj
      · exact ⟨u, w, h, hu, hw⟩
      · exact ⟨u, w, by rwa [Sym2.eq_swap] at h, hu, hw⟩

theorem kernel_exists (E : Multiset (Sym2 (Fin N)))
    (hloop : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ l : Fin N, cnt E (fun a b => if a = l ∧ b ≠ l then 1 else 0) ≤ 3)
    (hconn : (SimpleGraph.fromRel (fun a b : Fin N => s(a, b) ∈ E)).Connected) :
    ∃ (h : ℕ) (c : Fin N → Fin h) (Lk : Fin h → List (Fin N)),
      (∀ i v, v ∈ Lk i ↔ c v = i) ∧ (∀ i, (Lk i).Nodup) ∧
      (∀ i, ∀ j < (Lk i).length, cnt E (og (· ∈ (Lk i).take j)) ≤ 3 * Nat.clog 2 N) ∧
      h ≤ N ∧
      ((h = 1 ∧ (∀ a b, c a = c b) ∧ (N : ℤ) ≤ Multiset.card E + 1) ∨
       ∃ (H : SimpleGraph (Fin h)) (_ : DecidableRel H.Adj), H.Connected ∧
         H.IsRegularOfDegree 3 ∧ (h : ℤ) ≤ 2 * ((Multiset.card E : ℤ) - N) ∧
         ∀ (π : Equiv.Perm (Fin h)) (i : ℕ), cutSize H.edgeFinset.val π i =
           cnt E (fun a b => if (π.symm (c a)).val < i ∧ ¬ (π.symm (c b)).val < i then 1 else 0)) := by
  classical
  obtain ⟨s, hT, hle⟩ := compress _ (initSt E hdeg) rfl
  have h0Phi : (initSt E hdeg).Phi = 2 * Multiset.card E := cnt_ne_loopless E hloop
  have h0np : (initSt E hdeg).np = N := by simp [St.np, initSt]
  rw [h0Phi, h0np] at hle
  obtain ⟨c', lab, hinj, hlab, hne, hsurj⟩ := reindex s
  have hm : ∀ i v, v ∈ s.Lk (lab i) ↔ c' v = i := by
    intro i v
    rw [s.hmem]
    constructor
    · intro hv; apply hinj; rw [hlab, hv]
    · intro hv; rw [← hv, hlab]
  have hvex : ∀ i, ∃ v, c' v = i := by
    intro i
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (hne i)
    exact ⟨v, (hm i v).1 hv⟩
  have hwk : ∀ i j, wk E c' i j = s.wc (lab i) (lab j) := by
    intro i j
    unfold wk St.wc
    apply cnt_congr
    intro a b
    have h1 : c' a = i ↔ s.c a = lab i := by
      rw [← hinj.eq_iff, hlab]
    have h2 : c' b = j ↔ s.c b = lab j := by
      rw [← hinj.eq_iff, hlab]
    simp only [h1, h2]
  have hout' : ∀ i, cnt E (fun a b => if c' a = i ∧ c' b ≠ i then 1 else 0) = s.outc (lab i) := by
    intro i
    unfold St.outc
    apply cnt_congr
    intro a b
    have h1 : c' a = i ↔ s.c a = lab i := by
      rw [← hinj.eq_iff, hlab]
    have h2 : c' b = i ↔ s.c b = lab i := by
      rw [← hinj.eq_iff, hlab]
    simp only [ne_eq, h1, h2]
  obtain ⟨v0⟩ := hconn.nonempty
  have hnp1 : 0 < s.np := (c' v0).pos
  refine ⟨s.np, c', fun i => s.Lk (lab i), hm, fun i => s.hnd _, ?_, ?_, ?_⟩
  · intro i j hj
    beta_reduce at hj ⊢
    have h1 := s.hpre (lab i) j hj
    have hlen : (s.Lk (lab i)).length ≤ N := by simpa using (s.hnd (lab i)).length_le_card
    have h2 := Nat.clog_mono_right 2 hlen
    omega
  · exact (Finset.card_filter_le _ _).trans (by simp)
  by_cases h1 : s.np = 1
  · left
    have hab : ∀ a b, c' a = c' b := by
      intro a b
      apply Fin.ext
      have := (c' a).2; have := (c' b).2; omega
    refine ⟨h1, hab, ?_⟩
    have hPhi : s.Phi = 0 := by
      unfold St.Phi
      have : ∀ a b, (if s.c a ≠ s.c b then 1 else 0) = 0 := by
        intro a b
        have : s.c a = s.c b := by rw [← hlab a, ← hlab b, hab a b]
        simp [this]
      rw [cnt_congr E this, cnt_zero]
    omega
  · right
    have hn2 : 2 ≤ s.np := by omega
    have hneigh : ∀ i : Fin s.np, ∃ j, j ≠ i ∧ 1 ≤ wk E c' i j := by
      intro i
      let j0 : Fin s.np := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hj0 : j0 ≠ i := by
        intro h; simp only [j0] at h
        split_ifs at h with hh <;> (rw [Fin.ext_iff] at h; simp at h; omega)
      obtain ⟨v, hv⟩ := hvex i
      obtain ⟨u, hu⟩ := hvex j0
      obtain ⟨p⟩ := hconn.preconnected v u
      obtain ⟨a, b, hab, ha, hb⟩ := walk_cross c' i p hv (by rw [hu]; exact hj0)
      refine ⟨c' b, hb, ?_⟩
      exact one_le_cnt_of_mem E _ hab (by simp [ha])
    have hout3 : ∀ i, s.outc (lab i) = 3 := by
      intro i
      have h3 : s.outc (lab i) ≤ 3 := s.hout _
      by_contra hne3
      obtain ⟨j, hji, hj⟩ := hneigh i
      rw [hwk] at hj
      exact hT (lab i) (lab j) (fun h => hji (hinj h).symm) (hne i) (hne j) hj
        (Or.inl (by omega))
    have hs : ∀ i j, i ≠ j → wk E c' i j ≤ 1 := by
      intro i j hij
      by_contra hlt
      rw [hwk] at hlt
      exact hT (lab i) (lab j) (fun h => hij (hinj h)) (hne i) (hne j) (by omega)
        (Or.inr (Or.inr (by omega)))
    have hPhi : s.Phi = 3 * s.np := by
      have h1 : s.Phi = cnt E (fun a b => ∑ i : Fin s.np,
          if c' a = i ∧ c' b ≠ i then 1 else 0) := by
        unfold St.Phi
        apply cnt_congr
        intro a b
        have e1 : (c' a = c' b) ↔ s.c a = s.c b := by
          rw [← hinj.eq_iff, hlab, hlab]
        simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        by_cases e : s.c a = s.c b
        · have h2 := e1.2 e
          simp [e, h2]
        · have h2 : ¬ c' a = c' b := fun h => e (e1.1 h)
          simp [e, h2, Ne.symm h2]
      rw [h1, cnt_sum]
      simp only [hout', hout3]
      simp
      ring
    refine ⟨KG E c', Classical.decRel _, ?_, ?_, ?_, ?_⟩
    · haveI : Nonempty (Fin s.np) := ⟨⟨0, hnp1⟩⟩
      refine ⟨fun i j => ?_⟩
      obtain ⟨u, hu⟩ := hvex i
      obtain ⟨v, hv⟩ := hvex j
      obtain ⟨p⟩ := hconn.preconnected u v
      have := kernel_reach c' p
      rwa [hu, hv] at this
    · intro i
      exact @degree_kernel N s.np E c' hs (Classical.decRel _) i (by rw [hout', hout3])
    · omega
    · intro π i
      exact @cutSize_kernel N s.np E c' hs (Classical.decRel _) π i

theorem length_eq_of_nodup_all {N : ℕ} (L : List (Fin N)) (hnd : L.Nodup) (hall : ∀ v, v ∈ L) :
    L.length = N := by
  have := List.toFinset_card_of_nodup hnd
  have h2 : L.toFinset = Finset.univ := by ext v; simp [hall]
  rw [h2] at this; simpa using this.symm

theorem assemble_order {N h : ℕ} (E : Multiset (Sym2 (Fin N))) (c : Fin N → Fin h)
    (Lk : Fin h → List (Fin N)) (hmem : ∀ i v, v ∈ Lk i ↔ c v = i) (hnd : ∀ i, (Lk i).Nodup)
    (D : ℕ) (hD : ∀ i, ∀ j < (Lk i).length, cnt E (og (· ∈ (Lk i).take j)) ≤ D)
    (Lker : List (Fin h)) (hLn : Lker.Nodup) (hLall : ∀ k, k ∈ Lker) (w : ℝ)
    (hker : ∀ j ≤ Lker.length, (cnt E (fun a b =>
      if c a ∈ Lker.take j ∧ ¬ c b ∈ Lker.take j then 1 else 0) : ℝ) ≤ w) :
    ∃ π : Equiv.Perm (Fin N), ∀ i ≤ N, (cutSize E π i : ℝ) ≤ w + D := by
  have h0 : 0 ≤ w := le_trans (Nat.cast_nonneg _) (hker 0 (Nat.zero_le _))
  have hker' : ∀ j ≤ Lker.length, cnt E (fun a b =>
      if c a ∈ Lker.take j ∧ ¬ c b ∈ Lker.take j then 1 else 0) ≤ ⌊w⌋₊ :=
    fun j hj => Nat.le_floor (hker j hj)
  have hfn : (Lker.flatMap Lk).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun x _ => hnd x, ?_⟩
    refine List.Pairwise.imp ?_ hLn
    intro a b hab
    show List.Disjoint (Lk a) (Lk b)
    rw [List.disjoint_left]
    intro v hva hvb
    exact hab (((hmem a v).1 hva).symm.trans ((hmem b v).1 hvb))
  have hfall : ∀ v, v ∈ Lker.flatMap Lk := by
    intro v
    rw [List.mem_flatMap]
    exact ⟨c v, hLall _, (hmem _ _).2 rfl⟩
  obtain ⟨π, hπ⟩ := exists_perm_of_list _ hfn hfall
  have hlen := length_eq_of_nodup_all _ hfn hfall
  refine ⟨π, fun i hi => ?_⟩
  have key := expand_cut E c Lk hmem D ⌊w⌋₊ hD Lker hker' i (by rw [hlen]; exact hi)
  have e1 : cutSize E π i = cnt E (og (· ∈ (Lker.flatMap Lk).take i)) := by
    rw [cutSize_eq_cnt]
    apply cnt_congr
    intro a b
    simp only [og, hπ]
  rw [e1]
  have : ((⌊w⌋₊ + D : ℕ) : ℝ) ≤ w + D := by
    push_cast
    have := Nat.floor_le h0
    linarith
  exact le_trans (Nat.cast_le.2 key) this

theorem graph_facts {N M : ℕ} (G : CombOpt.MatchingPolytope.Graph (Fin N) (Fin M))
    (hc : IsConnected G) (hl : G.IsLoopless) (hs : IsSubcubic G) :
    (∀ e ∈ edgeMultiset G, ¬ e.IsDiag) ∧
    (∀ l : Fin N, cnt (edgeMultiset G) (fun a b => if a = l ∧ b ≠ l then 1 else 0) ≤ 3) ∧
    (SimpleGraph.fromRel (fun a b : Fin N => s(a, b) ∈ edgeMultiset G)).Connected ∧
    Multiset.card (edgeMultiset G) = M := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 he
    exact hl i
  · intro l
    unfold cnt edgeMultiset
    rw [Multiset.map_map]
    have : ∀ i : Fin M, (Sym2.lift ⟨fun a b => (if a = l ∧ b ≠ l then 1 else 0) +
        (if b = l ∧ a ≠ l then 1 else 0), fun a b => add_comm _ _⟩ : Sym2 (Fin N) → ℕ) (G.ends i)
        ≤ if l ∈ G.ends i then 1 else 0 := by
      intro i
      induction G.ends i using Sym2.ind with
      | h a b =>
        simp only [Sym2.lift_mk, Sym2.mem_iff]
        split_ifs <;> first | omega | (exfalso; simp_all) | (exfalso; tauto)
    have h2 : (Multiset.map ((Sym2.lift ⟨fun a b => (if a = l ∧ b ≠ l then 1 else 0) +
        (if b = l ∧ a ≠ l then 1 else 0), fun a b => add_comm _ _⟩ : Sym2 (Fin N) → ℕ) ∘ G.ends)
        Finset.univ.val).sum ≤ ∑ i : Fin M, (if l ∈ G.ends i then 1 else 0) := by
      show (Finset.univ.val.map _).sum ≤ _
      exact Multiset.sum_map_le_sum_map _ _ (fun i _ => this i)
    refine le_trans h2 ?_
    rw [← Finset.card_filter]
    exact hs l
  · have : (fun a b : Fin N => s(a, b) ∈ edgeMultiset G) =
        (fun u v : Fin N => ∃ e : Fin M, G.ends e = s(u, v)) := by
      funext a b
      simp [edgeMultiset]
    rw [this]; exact hc
  · simp [edgeMultiset]

/-- the running maximum of `|r'|` -/
noncomputable def rm (r' : ℕ → ℝ) (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun h => |r' h|)

theorem core_bound (β : ℝ) (hβ : 0 ≤ β) (r' : ℕ → ℝ)
    (hr' : ∀ (h : ℕ) (H : SimpleGraph (Fin h)) [DecidableRel H.Adj], H.Connected →
      H.IsRegularOfDegree 3 →
        CutwidthLE H.edgeFinset.val (β * ((H.edgeFinset.card : ℝ) - h) + r' h))
    {N M : ℕ} (G : CombOpt.MatchingPolytope.Graph (Fin N) (Fin M))
    (hc : IsConnected G) (hl : G.IsLoopless) (hs : IsSubcubic G) :
    CutwidthLE (edgeMultiset G)
      (β * ((M : ℝ) - N) + (rm r' N + 3 * (Nat.clog 2 N : ℝ) + β)) := by
  classical
  obtain ⟨hloop, hdeg, hconn, hcard⟩ := graph_facts G hc hl hs
  obtain ⟨h, c, Lk, hm, hnd, hpre, hhN, hcase⟩ :=
    kernel_exists (edgeMultiset G) hloop hdeg hconn
  rw [hcard] at hcase
  have hrm0 : 0 ≤ rm r' N := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun h => |r' h|) (Finset.mem_range.2 (Nat.succ_pos N)))
  rcases hcase with ⟨h1, hall, hN⟩ | ⟨H, inst, hconn', hreg, hb, hcut⟩
  · obtain ⟨π, hπ⟩ := assemble_order (edgeMultiset G) c Lk hm hnd (3 * Nat.clog 2 N) hpre
      (List.finRange h) (List.nodup_finRange h) (fun k => List.mem_finRange k) 0 (by
        intro j _
        have : cnt (edgeMultiset G) (fun a b =>
            if c a ∈ (List.finRange h).take j ∧ ¬ c b ∈ (List.finRange h).take j then 1 else 0)
            = 0 := by
          exact (cnt_congr (edgeMultiset G) (g' := fun _ _ => 0)
            (by intro a b; simp [hall a b])).trans (cnt_zero _)
        rw [this]; simp)
    refine ⟨π, fun i hi => ?_⟩
    have := hπ i hi
    have hMN : (-1 : ℝ) ≤ (M : ℝ) - N := by
      have : (-1 : ℤ) ≤ (M : ℤ) - N := by omega
      exact_mod_cast this
    push_cast at this
    nlinarith
  · obtain ⟨πh, hπh⟩ := @hr' h H inst hconn' hreg
    obtain ⟨L, hLn, hLall, hLlen, hL⟩ := list_of_perm πh
    have hdeg3 : ∑ v : Fin h, H.degree v = 2 * H.edgeFinset.card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges H
    have h2E : 2 * H.edgeFinset.card = 3 * h := by
      rw [← hdeg3]; simp [hreg.degree_eq]; ring
    obtain ⟨π, hπ⟩ := assemble_order (edgeMultiset G) c Lk hm hnd (3 * Nat.clog 2 N) hpre
      L hLn hLall (β * ((H.edgeFinset.card : ℝ) - h) + r' h) (by
        intro j hj
        have := hπh j (by omega)
        rw [hcut πh j] at this
        have e := cnt_congr (edgeMultiset G)
          (g := fun a b => if c a ∈ L.take j ∧ ¬ c b ∈ L.take j then 1 else 0)
          (g' := fun a b => if (πh.symm (c a)).val < j ∧ ¬ (πh.symm (c b)).val < j then 1 else 0)
          (by intro a b; simp only [hL])
        rw [e]; exact this)
    refine ⟨π, fun i hi => le_trans (hπ i hi) ?_⟩
    have e1 : (H.edgeFinset.card : ℝ) - h = (h : ℝ) / 2 := by
      have : (2 * H.edgeFinset.card : ℝ) = 3 * h := by exact_mod_cast h2E
      linarith
    have e2 : (h : ℝ) ≤ 2 * ((M : ℝ) - N) := by exact_mod_cast hb
    have e3 : r' h ≤ rm r' N := le_trans (le_abs_self _)
      (Finset.le_sup' (fun h => |r' h|) (Finset.mem_range.2 (Nat.lt_succ_of_le hhN)))
    rw [e1]
    push_cast
    nlinarith

end Final

section Asymp
open Filter Asymptotics

theorem nat_id_tendsto : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop

theorem const_littleO (β : ℝ) :
    (fun _ : ℕ => β) =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  refine (isLittleO_const_left).2 (Or.inr ?_)
  exact tendsto_norm_atTop_atTop.comp nat_id_tendsto

theorem clog_littleO : (fun N : ℕ => (Nat.clog 2 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  have hlog : (fun N : ℕ => Real.log (N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto nat_id_tendsto
  have h1 : (fun N : ℕ => (Real.log 2)⁻¹ * Real.log (N : ℝ) + 1) =o[atTop] (fun N : ℕ => (N : ℝ)) :=
    (hlog.const_mul_left _).add (const_littleO 1)
  refine IsBigO.trans_isLittleO ?_ h1
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h2 : Nat.clog 2 N ≤ Nat.log 2 N + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by norm_num) N).le
  have h3 : ((Nat.log 2 N : ℕ) : ℝ) ≤ Real.logb 2 N := Real.natLog_le_logb N 2
  have h4 : (Nat.clog 2 N : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (N : ℝ) + 1 := by
    have : (Nat.clog 2 N : ℝ) ≤ (Nat.log 2 N : ℝ) + 1 := by exact_mod_cast h2
    have h5 : Real.logb 2 (N : ℝ) = (Real.log 2)⁻¹ * Real.log (N : ℝ) := by
      rw [Real.logb, div_eq_inv_mul]
    linarith
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul,
    Real.norm_of_nonneg (by positivity)]
  exact h4

theorem rm_littleO (r' : ℕ → ℝ) (hr : r' =o[atTop] (fun N : ℕ => (N : ℝ))) :
    (fun N => rm r' N) =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  rw [isLittleO_iff]
  intro ε hε
  have h1 := hr.def (half_pos hε)
  rw [eventually_atTop] at h1
  obtain ⟨N0, hN0⟩ := h1
  set C := rm r' N0 with hC
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun h => |r' h|) (Finset.mem_range.2 (Nat.succ_pos N0)))
  rw [eventually_atTop]
  refine ⟨max N0 ⌈2 * C / ε⌉₊, fun N hN => ?_⟩
  have hN0N : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hCN : 2 * C / ε ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hCle : C ≤ ε / 2 * N := by
    rw [div_le_iff₀ hε] at hCN
    nlinarith
  have hrm : rm r' N ≤ C + ε / 2 * N := by
    unfold rm
    apply Finset.sup'_le
    intro h hh
    have hh' : h ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hh)
    by_cases hc : h ≤ N0
    · have : |r' h| ≤ C := Finset.le_sup' (fun h => |r' h|) (Finset.mem_range.2 (Nat.lt_succ_of_le hc))
      have : 0 ≤ ε / 2 * (N : ℝ) := by positivity
      linarith
    · push_neg at hc
      have := hN0 h hc.le
      simp only [Real.norm_eq_abs, Nat.abs_cast] at this
      have : (h : ℝ) ≤ N := by exact_mod_cast hh'
      have h2 : ε / 2 * (h : ℝ) ≤ ε / 2 * N := by
        apply mul_le_mul_of_nonneg_left this (by positivity)
      linarith
  have hrm0 : 0 ≤ rm r' N := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun h => |r' h|) (Finset.mem_range.2 (Nat.succ_pos N)))
  rw [Real.norm_of_nonneg hrm0, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith

end Asymp

section Backward
open Filter Asymptotics

open SimpleGraph in
theorem cubic_family (k : ℕ) (hk : 3 ≤ k) :
    ∃ (H : SimpleGraph (Fin (2*k))) (_ : DecidableRel H.Adj), H.Connected ∧ H.IsRegularOfDegree 3 := by
  have : NeZero (2*k) := ⟨by omega⟩
  classical
  let kk : Fin (2*k) := ⟨k, by omega⟩
  let H := SimpleGraph.circulantGraph ({1, kk} : Set (Fin (2*k)))
  have hv1 : (1 : Fin (2*k)).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hvk : kk.val = k := rfl
  have hkk2 : kk + kk = 0 := by
    apply Fin.ext
    rw [Fin.val_add, hvk]; simp
    rw [show k + k = 2 * k by omega]; exact Nat.mod_self _
  have h1ne : (1 : Fin (2*k)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; rw [hv1] at this; simp at this
  have hkne : kk ≠ 0 := by
    intro h; have := congrArg Fin.val h; rw [hvk] at this; simp at this; omega
  have hk1 : kk ≠ 1 := by
    intro h; have := congrArg Fin.val h; rw [hvk, hv1] at this; omega
  have h2 : (1 : Fin (2*k)) + 1 ≠ 0 := by
    intro h; have := congrArg Fin.val h; rw [Fin.val_add, hv1] at this
    simp at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have hk3 : kk + 1 ≠ 0 := by
    intro h; have := congrArg Fin.val h; rw [Fin.val_add, hvk, hv1] at this
    simp at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have hadj : ∀ u v : Fin (2*k), H.Adj u v ↔ u ≠ v ∧ (u - v = 1 ∨ u - v = kk ∨ v - u = 1 ∨ v - u = kk) := by
    intro u v
    simp only [H, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  refine ⟨H, inferInstance, ?_, ?_⟩
  · have hle : cycleGraph (2*k) ≤ H := by
      intro u v huv
      rw [cycleGraph_adj'] at huv
      rw [hadj]
      refine ⟨?_, ?_⟩
      · rintro rfl
        simp at huv
      · rcases huv with h | h
        · left; apply Fin.ext; rw [h, hv1]
        · right; right; left; apply Fin.ext; rw [h, hv1]
    have : Nonempty (Fin (2*k)) := ⟨⟨0, by omega⟩⟩
    exact ⟨cycleGraph_preconnected.mono hle⟩
  · intro v
    have hnb : H.neighborFinset v = {v + 1, v + kk, v - 1} := by
      ext w
      simp only [mem_neighborFinset, hadj, Finset.mem_insert, Finset.mem_singleton]
      have hneg : -kk = kk := neg_eq_of_add_eq_zero_right hkk2
      constructor
      · rintro ⟨hne, h | h | h | h⟩
        · right; right
          rw [← h]; abel
        · right; left
          have : w = v - kk := by rw [← h]; abel
          rw [this, sub_eq_add_neg, hneg]
        · left; rw [← h]; abel
        · right; left; rw [← h]; abel
      · rintro (h | h | h)
        · refine ⟨?_, Or.inr (Or.inr (Or.inl (by rw [h]; abel)))⟩
          intro hvw; rw [h] at hvw
          exact h1ne (by simpa using hvw.symm)
        · refine ⟨?_, Or.inr (Or.inr (Or.inr (by rw [h]; abel)))⟩
          intro hvw; rw [h] at hvw
          exact hkne (by simpa using hvw.symm)
        · refine ⟨?_, Or.inl (by rw [h]; abel)⟩
          intro hvw; rw [h] at hvw
          exact h1ne (sub_eq_self.1 hvw.symm)
    rw [SimpleGraph.degree, hnb]
    have e1 : v + 1 ≠ v + kk := fun h => hk1 (add_left_cancel h).symm
    have e2 : v + 1 ≠ v - 1 := by
      intro h
      apply h2
      have : (1 : Fin (2*k)) + 1 = (v + 1) - (v - 1) := by abel
      rw [this, h, sub_self]
    have e3 : v + kk ≠ v - 1 := by
      intro h
      apply hk3
      have : kk + 1 = (v + kk) - (v - 1) := by abel
      rw [this, h, sub_self]
    rw [Finset.card_insert_of_notMem (by simp [e1, e2]), Finset.card_insert_of_notMem (by simp [e3])]
    simp

theorem exists_cubic_large (n0 : ℕ) :
    ∃ N : ℕ, n0 ≤ N ∧ ∃ (H : SimpleGraph (Fin N)) (_ : DecidableRel H.Adj),
      H.Connected ∧ H.IsRegularOfDegree 3 :=
  ⟨2 * (n0 + 3), by omega, cubic_family (n0 + 3) (by omega)⟩

theorem backward_dir (a : ℝ) (h : CubicCutwidthAtMost3Reg a) : CubicCutwidthAtMost a := by
  intro β hβ
  obtain ⟨r', hr', hall⟩ := h β hβ
  have hβ0 : 0 ≤ β := by
    by_contra hneg
    push_neg at hneg
    have h1 := hr'.def (show 0 < -β / 4 by linarith)
    rw [eventually_atTop] at h1
    obtain ⟨N0, hN0⟩ := h1
    obtain ⟨N, hN, H, inst, hconn, hreg⟩ := exists_cubic_large (max N0 1)
    obtain ⟨π, hπ⟩ := @hall N H inst hconn hreg
    have h0 := hπ 0 (Nat.zero_le _)
    have hdeg3 : ∑ v : Fin N, H.degree v = 2 * H.edgeFinset.card :=
      SimpleGraph.sum_degrees_eq_twice_card_edges H
    have h2E : 2 * H.edgeFinset.card = 3 * N := by
      rw [← hdeg3]; simp [hreg.degree_eq]; ring
    have e1 : (H.edgeFinset.card : ℝ) - N = (N : ℝ) / 2 := by
      have : (2 * H.edgeFinset.card : ℝ) = 3 * N := by exact_mod_cast h2E
      linarith
    have h3 := hN0 N (le_trans (le_max_left _ _) hN)
    simp only [Real.norm_eq_abs, Nat.abs_cast] at h3
    have h4 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
    have h5 : 0 ≤ (cutSize H.edgeFinset.val π 0 : ℝ) := Nat.cast_nonneg _
    rw [e1] at h0
    have := abs_le.1 h3
    nlinarith
  refine ⟨fun N => rm r' N + 3 * (Nat.clog 2 N : ℝ) + β, ?_, ?_⟩
  · exact ((rm_littleO r' hr').add (clog_littleO.const_mul_left 3)).add (const_littleO β)
  · intro N M G hc hl hs
    exact core_bound β hβ0 r' (fun h H _ hc hr => @hall h H _ hc hr) G hc hl hs

end Backward

section Main

theorem section_4_3_regular_restriction_aux (a : ℝ) :
    CubicCutwidthAtMost a ↔ CubicCutwidthAtMost3Reg a :=
  ⟨forward_dir a, backward_dir a⟩

end Main


end Dev50

/-- **Section 4.3, restriction to simple 3-regular graphs** (McGuire–Schlesinger–Williams, *Explicit functions requiring larger than 4.5n size circuits*, STOC 2027 submission manuscript (sha256 ed87148f…cfa3), §4.3, p.13, last paragraph of
the proof of Lemma 4.5): the cubic cutwidth constant is unchanged if its definition is restricted
to simple 3-regular graphs: for every real `a`, it is at most `a` iff its restriction to connected
simple 3-regular graphs is at most `a`. -/
theorem chk_section_4_3_regular_restriction (a : ℝ) :
    CubicCutwidthAtMost a ↔ CubicCutwidthAtMost3Reg a :=
  Dev50.section_4_3_regular_restriction_aux a

end CutwidthCircuitLB

theorem solution : type_of% @CutwidthCircuitLB.chk_section_4_3_regular_restriction := @CutwidthCircuitLB.chk_section_4_3_regular_restriction
