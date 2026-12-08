-- Prove2me | solution 1 for PottsCIZeroFree.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T09:01:17.110067+00:00
-- url     : https://prove2.me/submissions/cdb24a65-dec6-4f8f-be8b-7b8dc749e676

import Mathlib
import Definitions.hex_dc.hex_43.Def_PottsCIZeroFree_normPinnedPoly

open Classical

set_option linter.unusedSectionVars false

namespace PottsCIZeroFree

/-- Greedy list coloring: if every vertex of `T` has more admissible colors than neighbors,
the coloring `c₀` can be changed on `T` into one that is proper at every vertex of `T` and
respects the lists there. -/
theorem l21_greedy {W : Type*} [Fintype W] {q : ℕ} (H : SimpleGraph W) (L : W → Set (Fin q))
    (c₀ : W → Fin q) (T : Finset W)
    (hL : ∀ u ∈ T, {v | H.Adj u v}.ncard < (L u).ncard) :
    ∃ c : W → Fin q, (∀ u ∉ T, c u = c₀ u) ∧ (∀ u ∈ T, c u ∈ L u) ∧
      (∀ u ∈ T, ∀ v, H.Adj u v → c u ≠ c v) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨c₀, fun _ _ => rfl, by simp, by simp⟩
  | insert a T haT ih =>
    obtain ⟨c, hc0, hcL, hcp⟩ := ih (fun u hu => hL u (Finset.mem_insert_of_mem hu))
    have hcard : (c '' {v | H.Adj a v}).ncard < (L a).ncard :=
      lt_of_le_of_lt (Set.ncard_image_le (Set.toFinite _)) (hL a (Finset.mem_insert_self a T))
    obtain ⟨col, hcolL, hcolN⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hcard (Set.toFinite _)
    refine ⟨Function.update c a col, ?_, ?_, ?_⟩
    · intro u hu
      have hua : u ≠ a := fun h => hu (h ▸ Finset.mem_insert_self a T)
      rw [Function.update_of_ne hua]
      exact hc0 u (fun h => hu (Finset.mem_insert_of_mem h))
    · intro u hu
      by_cases hua : u = a
      · subst hua; simpa using hcolL
      · rw [Function.update_of_ne hua]
        exact hcL u ((Finset.mem_insert.mp hu).resolve_left hua)
    · intro u hu v huv
      by_cases hua : u = a
      · subst hua
        have hva : v ≠ u := (H.ne_of_adj huv).symm
        rw [Function.update_self, Function.update_of_ne hva]
        intro h
        exact hcolN ⟨v, huv, h.symm⟩
      · have huT : u ∈ T := (Finset.mem_insert.mp hu).resolve_left hua
        rw [Function.update_of_ne hua]
        by_cases hva : v = a
        · subst hva
          rw [Function.update_self]
          intro h
          exact hcolN ⟨u, huv.symm, h⟩
        · rw [Function.update_of_ne hva]
          exact hcp u huT v huv

variable {V : Type*} [Fintype V]

/-- A coloring of the free vertices is *valid* if it creates no monochromatic edge outside
`G[Λ]`: it avoids the colors of pinned neighbors and is proper on the free graph. -/
def L21Valid (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (φ : {v // v ∉ Λ} → Fin q) : Prop :=
  (∀ u : {v // v ∉ Λ}, ∀ p, p ∈ Λ → G.Adj u p → τ p ≠ φ u) ∧
    (∀ u w : {v // v ∉ Λ}, G.Adj u w → φ u ≠ φ w)

theorem l21_mem_hardList (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) (u : V)
    (c : Fin q) : c ∈ hardList G Λ τ u ↔ ∀ p, p ∈ Λ → G.Adj u p → τ p ≠ c := by
  simp only [hardList, boundaryCount]
  change Set.ncard _ = 0 ↔ _
  rw [Set.ncard_eq_zero (Set.toFinite _)]
  constructor
  · intro h p hp hadj hτ
    have : p ∈ ({p : V | p ∈ Λ ∧ G.Adj u p ∧ τ p = c} : Set V) := ⟨hp, hadj, hτ⟩
    rw [h] at this; exact this
  · intro h
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun ⟨hp, hadj, hτ⟩ => h p hp hadj hτ

theorem l21_pin_subset (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (φ : {v // v ∉ Λ} → Fin q) :
    {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∈ Λ) ∧ (e.map τ).IsDiag} ⊆
      {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ φ)).IsDiag} := by
  rintro e ⟨he, hΛ, hd⟩
  refine ⟨he, ?_⟩
  induction e using Sym2.ind with
  | h a b =>
    have ha : a ∈ Λ := hΛ a (Sym2.mem_mk_left a b)
    have hb : b ∈ Λ := hΛ b (Sym2.mem_mk_right a b)
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd ⊢
    simp [extend, ha, hb, hd]

theorem l21_mono_subset_iff (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (φ : {v // v ∉ Λ} → Fin q) :
    {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ φ)).IsDiag} ⊆
        {e : Sym2 V | e ∈ G.edgeSet ∧ (∀ v ∈ e, v ∈ Λ) ∧ (e.map τ).IsDiag} ↔
      L21Valid G Λ τ φ := by
  constructor
  · intro h
    refine ⟨fun u p hp hadj hτ => ?_, fun u w hadj hφ => ?_⟩
    · have hmem : s(u.1, p) ∈
          {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ φ)).IsDiag} := by
        refine ⟨hadj, ?_⟩
        simp [Sym2.map_mk, extend, u.2, hp, hτ]
      exact u.2 ((h hmem).2.1 u.1 (Sym2.mem_mk_left _ _))
    · have hmem : s(u.1, w.1) ∈
          {e : Sym2 V | e ∈ G.edgeSet ∧ (e.map (extend Λ τ φ)).IsDiag} := by
        refine ⟨hadj, ?_⟩
        simp [Sym2.map_mk, extend, u.2, w.2, hφ]
      exact u.2 ((h hmem).2.1 u.1 (Sym2.mem_mk_left _ _))
  · rintro ⟨hL, hP⟩ e ⟨he, hd⟩
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hd
      by_cases ha : a ∈ Λ <;> by_cases hb : b ∈ Λ
      · refine ⟨he, ?_, ?_⟩
        · intro v hv
          rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
        · simpa [Sym2.map_mk, extend, ha, hb] using hd
      · exfalso
        simp only [extend, ha, hb, dif_pos, dif_neg, not_false_eq_true] at hd
        exact hL ⟨b, hb⟩ a ha he.symm hd
      · exfalso
        simp only [extend, ha, hb, dif_pos, dif_neg, not_false_eq_true] at hd
        exact hL ⟨a, ha⟩ b hb he hd.symm
      · exfalso
        simp only [extend, ha, hb, dif_neg, not_false_eq_true] at hd
        exact hP ⟨a, ha⟩ ⟨b, hb⟩ he hd

theorem l21_pinExp_eq_zero_iff (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q)
    (φ : {v // v ∉ Λ} → Fin q) : pinExp G Λ τ φ = 0 ↔ L21Valid G Λ τ φ := by
  rw [← l21_mono_subset_iff, pinExp, monoCount, pinnedMono, Nat.sub_eq_zero_iff_le]
  constructor
  · intro h
    exact (Set.eq_of_subset_of_ncard_le (l21_pin_subset G Λ τ φ) h (Set.toFinite _)).symm.subset
  · intro h
    exact Set.ncard_le_ncard h (Set.toFinite _)

/-- `Ẑ^τ_G(0)` counts the valid colorings of the free vertices. -/
theorem l21_normPinnedAt_zero (G : SimpleGraph V) (Λ : Set V) {q : ℕ} (τ : V → Fin q) :
    normPinnedAt G Λ τ 0 = ((Finset.univ.filter (L21Valid G Λ τ)).card : ℝ) := by
  unfold normPinnedAt
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [zero_pow_eq]
  by_cases h : L21Valid G Λ τ φ
  · rw [if_pos ((l21_pinExp_eq_zero_iff G Λ τ φ).mpr h), if_pos h]; simp
  · rw [if_neg (fun h' => h ((l21_pinExp_eq_zero_iff G Λ τ φ).mp h')), if_neg h]; simp

/-- First half of Lemma 2.1: `|L^τ(u)| ≥ deg_{G^τ}(u) + 1`. -/
theorem l21_card_hardList {q Δ : ℕ} (hq : Δ + 1 ≤ q) (G : SimpleGraph V) (hG : MaxDegLE G Δ)
    (Λ : Set V) (τ : V → Fin q) (u : V) :
    freeDegree G Λ u + 1 ≤ (hardList G Λ τ u).ncard := by
  have hN : (G.neighborSet u).ncard ≤ Δ := hG u
  have hsplit : G.neighborSet u = {p | p ∈ Λ ∧ G.Adj u p} ∪ {w | w ∉ Λ ∧ G.Adj u w} := by
    ext w
    by_cases hw : w ∈ Λ <;> simp [hw]
  have hdisj : Disjoint {p | p ∈ Λ ∧ G.Adj u p} {w | w ∉ Λ ∧ G.Adj u w} :=
    Set.disjoint_left.mpr (fun w h1 h2 => h2.1 h1.1)
  have hcard := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  have hcompl : (hardList G Λ τ u)ᶜ ⊆ τ '' {p | p ∈ Λ ∧ G.Adj u p} := by
    intro c hc
    rw [Set.mem_compl_iff, l21_mem_hardList] at hc
    push Not at hc
    obtain ⟨p, hp, hadj, hτ⟩ := hc
    exact ⟨p, ⟨hp, hadj⟩, hτ⟩
  have h1 := Set.ncard_le_ncard hcompl (Set.toFinite _)
  have h2 := Set.ncard_image_le (f := τ) (s := {p | p ∈ Λ ∧ G.Adj u p}) (Set.toFinite _)
  have h3 := Set.ncard_add_ncard_compl (hardList G Λ τ u)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h3
  rw [hsplit, hcard] at hN
  unfold freeDegree
  omega

theorem l21_ncard_free (G : SimpleGraph V) (Λ : Set V) (u : {v // v ∉ Λ}) :
    {w | (G.comap Subtype.val).Adj u w}.ncard = freeDegree G Λ u := by
  rw [freeDegree, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext w
  constructor
  · rintro ⟨⟨w, hw⟩, hadj, rfl⟩
    exact ⟨hw, by simpa using hadj⟩
  · rintro ⟨hw, hadj⟩
    exact ⟨⟨w, hw⟩, by simpa using hadj, rfl⟩

/-- `|N| ≤ Δ` for the free neighbors of `y`. -/
theorem l33_card_nbrs {Δ : ℕ} (G : SimpleGraph V) (hG : MaxDegLE G Δ) (Λ : Set V) (y : V) :
    (Finset.univ.filter (fun u : {v // v ∉ Λ} => G.Adj y u)).card ≤ Δ := by
  have h1 : (Finset.univ.filter (fun u : {v // v ∉ Λ} => G.Adj y u)).card ≤
      (Finset.univ.filter (fun v : V => G.Adj y v)).card :=
    Finset.card_le_card_of_injOn Subtype.val (fun u hu => by simpa using hu)
      Subtype.val_injective.injOn
  have h2 : (Finset.univ.filter (fun v : V => G.Adj y v)).card = (G.neighborSet y).ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  exact h1.trans (h2 ▸ hG y)

end PottsCIZeroFree

open PottsCIZeroFree in
theorem solution (q Δ : ℕ) (hΔ : 0 < Δ) (hq : Δ + 1 ≤ q) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : MaxDegLE G Δ) (Λ : Set V) (τ : V → Fin q) (y : V) (hy : y ∉ Λ)
    (a b : Fin q) :
    normPinnedAt G (childSet Λ y) (childPin τ y a) 0 ≤
      (q : ℝ) ^ Δ * normPinnedAt G (childSet Λ y) (childPin τ y b) 0 := by
  set Λ' := childSet Λ y with hΛ'
  set τa := childPin τ y a with hτa
  set τb := childPin τ y b with hτb
  rw [l21_normPinnedAt_zero, l21_normPinnedAt_zero]
  -- the free neighbors of `y`
  set N : Finset {v // v ∉ Λ'} := Finset.univ.filter (fun u => G.Adj y u) with hN
  have hyΛ' : y ∈ Λ' := Set.mem_insert y Λ
  -- recolor `N` greedily from the lists of the `b`-child
  have hext : ∀ φ : {v // v ∉ Λ'} → Fin q, ∃ c : {v // v ∉ Λ'} → Fin q,
      (∀ u ∉ N, c u = φ u) ∧ (∀ u ∈ N, c u ∈ hardList G Λ' τb u) ∧
      (∀ u ∈ N, ∀ w, (G.comap Subtype.val).Adj u w → c u ≠ c w) := by
    intro φ
    exact l21_greedy (G.comap Subtype.val) (fun u => hardList G Λ' τb u) φ N (by
      intro u _
      rw [l21_ncard_free]
      exact l21_card_hardList hq G hG Λ' τb u)
  choose f hf0 hfL hfp using hext
  -- `f` maps valid colorings of the `a`-child to valid colorings of the `b`-child
  have hτab : ∀ p, p ≠ y → τb p = τa p := by
    intro p hp
    simp [hτa, hτb, childPin, Function.update_of_ne hp]
  have hvalid : ∀ φ, L21Valid G Λ' τa φ → L21Valid G Λ' τb (f φ) := by
    rintro φ ⟨hφL, hφP⟩
    refine ⟨fun u p hp hadj => ?_, fun u w hadj => ?_⟩
    · by_cases hu : u ∈ N
      · have := hfL φ u hu
        rw [l21_mem_hardList] at this
        exact this p hp hadj
      · have hpy : p ≠ y := by
          rintro rfl
          exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩)
        rw [hf0 φ u hu, hτab p hpy]
        exact hφL u p hp hadj
    · by_cases hu : u ∈ N
      · exact hfp φ u hu w hadj
      · by_cases hw : w ∈ N
        · exact (hfp φ w hw u hadj.symm).symm
        · rw [hf0 φ u hu, hf0 φ w hw]
          exact hφP u w hadj
  -- fibers of `f` are determined by the colors on `N`
  have hfiber : ∀ t ∈ (Finset.univ.filter (L21Valid G Λ' τa)).image f,
      ((Finset.univ.filter (L21Valid G Λ' τa)).filter (fun φ => f φ = t)).card ≤ q ^ N.card := by
    intro t _
    calc ((Finset.univ.filter (L21Valid G Λ' τa)).filter (fun φ => f φ = t)).card
        ≤ (Finset.univ : Finset (N → Fin q)).card := by
          apply Finset.card_le_card_of_injOn (fun φ (u : N) => φ u.1)
            (fun _ _ => Finset.mem_univ _)
          intro φ hφ φ' hφ' heq
          simp only [Finset.coe_filter, Set.mem_setOf_eq] at hφ hφ'
          funext u
          by_cases hu : u ∈ N
          · exact congrFun heq ⟨u, hu⟩
          · rw [← hf0 φ u hu, ← hf0 φ' u hu, hφ.2, hφ'.2]
      _ = q ^ N.card := by simp
  have hcount := Finset.card_le_mul_card_image (Finset.univ.filter (L21Valid G Λ' τa)) _ hfiber
  have himage : (Finset.univ.filter (L21Valid G Λ' τa)).image f ⊆
      Finset.univ.filter (L21Valid G Λ' τb) := by
    intro t ht
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid φ (Finset.mem_filter.mp hφ).2⟩
  have hNle : N.card ≤ Δ := l33_card_nbrs G hG Λ' y
  have hq1 : 1 ≤ q := by omega
  have key : (Finset.univ.filter (L21Valid G Λ' τa)).card ≤
      q ^ Δ * (Finset.univ.filter (L21Valid G Λ' τb)).card :=
    hcount.trans (Nat.mul_le_mul (Nat.pow_le_pow_right hq1 hNle) (Finset.card_le_card himage))
  exact_mod_cast key
