-- Prove2me | solution 1 for MMSImpossibility.Goods.pq_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:20:44.385208+00:00
-- url     : https://prove2.me/submissions/db468aa4-fd97-4bf6-b68d-7ab20dff26fe

import Mathlib
import Definitions.hex_4e.hex_1c.Def_MMSImpossibility_Goods_Instance
import Definitions.hex_6c.hex_4e.Def_MMSImpossibility_Goods_Base
import Theorems.hex_ba.hex_0c.Thm_MMSImpossibility_Goods_exact_aux_weights
import Theorems.hex_c9.hex_f9.Thm_MMSImpossibility_Goods_lemma_7
import Theorems.hex_30.hex_3b.Thm_MMSImpossibility_Goods_construction_facts

open MMSImpossibility.Goods MMSImpossibility.Goods.Base

namespace PQAux

theorem high_unique {n k : ℕ} (A : Fin (n + 5 * k) → Fin n) (i : Fin n)
    (h1 : highCount (bundle A i) = 1) {a b : Fin (n + 5 * k)}
    (ha : a ∈ bundle A i) (hb : b ∈ bundle A i)
    (hha : IsHigh (decode n k a)) (hhb : IsHigh (decode n k b)) : a = b := by
  unfold highCount at h1
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h1
  have h1' : a ∈ (bundle A i).filter (fun g => IsHigh (decode n k g)) :=
    Finset.mem_filter.2 ⟨ha, hha⟩
  have h2' : b ∈ (bundle A i).filter (fun g => IsHigh (decode n k g)) :=
    Finset.mem_filter.2 ⟨hb, hhb⟩
  rw [hc, Finset.mem_singleton] at h1' h2'
  rw [h1', h2']

theorem exists_high {n k : ℕ} (A : Fin (n + 5 * k) → Fin n) (i : Fin n)
    (h1 : highCount (bundle A i) = 1) :
    ∃ h ∈ bundle A i, IsHigh (decode n k h) := by
  unfold highCount at h1
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h1
  have : c ∈ (bundle A i).filter (fun g => IsHigh (decode n k g)) := by
    rw [hc]; exact Finset.mem_singleton_self c
  exact ⟨c, (Finset.mem_filter.1 this).1, (Finset.mem_filter.1 this).2⟩

/-- The low goods of a set of items, as a set of goods. -/
def lowImage {n k : ℕ} (B : Finset (Fin (n + 5 * k))) : Finset (Good k) :=
  (B.filter (fun a => ¬ IsHigh (decode n k a))).image (decode n k)

theorem mem_lowImage {n k : ℕ} (hn2 : 2 * k + 2 ≤ n) (B : Finset (Fin (n + 5 * k)))
    (g : Good k) (hg : Valid n k g) (hl : ¬ IsHigh g) :
    idx n k hn2 g hg ∈ B ↔ g ∈ lowImage B := by
  unfold lowImage
  constructor
  · intro h
    refine Finset.mem_image.2 ⟨idx n k hn2 g hg, Finset.mem_filter.2 ⟨h, ?_⟩, decode_idx _ _ _ _ _⟩
    rw [decode_idx]; exact hl
  · intro h
    obtain ⟨a, ha, hag⟩ := Finset.mem_image.1 h
    have : a = idx n k hn2 g hg := decode_injective n k (by rw [hag, decode_idx])
    rw [← this]; exact (Finset.mem_filter.1 ha).1

theorem low_weight {n k : ℕ} (B : Finset (Fin (n + 5 * k))) (z : Fin (n + 5 * k))
    (hz : z ∈ B) (j0 : Fin (2 * k)) (hzZ : decode n k z = .Z j0) (h1 : highCount B = 1)
    (hw : weightB B = Tw k) : ∑ g ∈ lowImage B, weight g = Hw k := by
  unfold lowImage
  rw [Finset.sum_image (fun a _ b _ h => decode_injective n k h)]
  unfold weightB at hw
  rw [← Finset.sum_filter_add_sum_filter_not B (fun a => IsHigh (decode n k a))] at hw
  unfold highCount at h1
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h1
  have hzc : z ∈ B.filter (fun a => IsHigh (decode n k a)) :=
    Finset.mem_filter.2 ⟨hz, by rw [hzZ]; trivial⟩
  rw [hc, Finset.mem_singleton] at hzc
  rw [hc, Finset.sum_singleton, ← hzc, hzZ] at hw
  have hwZ : weight (Good.Z j0 : Good k) = Tw k - Hw k := rfl
  rw [hwZ] at hw
  linarith

theorem contains_idx {n k : ℕ} (hn2 : 2 * k + 2 ≤ n) (B : Finset (Fin (n + 5 * k)))
    (g : Good k) (hg : Valid n k g) : Contains B g ↔ idx n k hn2 g hg ∈ B := by
  constructor
  · rintro ⟨a, ha, hag⟩
    have : a = idx n k hn2 g hg := decode_injective n k (by rw [hag, decode_idx])
    rw [← this]; exact ha
  · intro h; exact ⟨_, h, decode_idx _ _ _ _ _⟩

theorem zbundle {n k : ℕ} (A : Fin (n + 5 * k) → Fin n) (p q : Fin (n + 5 * k))
    (hp : decode n k p = Good.P) (hq : decode n k q = Good.Q)
    (hone : ∀ i, highCount (bundle A i) = 1)
    (hD : ∀ g : Fin (n + 5 * k), (∃ t, decode n k g = Good.D t) → bundle A (A g) = {g})
    (g : Fin (n + 5 * k)) (hg : ¬ IsHigh (decode n k g)) (h1 : A g ≠ A p) (h2 : A g ≠ A q) :
    ∃ j0, ∃ z ∈ bundle A (A g), decode n k z = .Z j0 := by
  obtain ⟨h, hh, hhi⟩ := exists_high A (A g) (hone _)
  have hAh : A h = A g := (mem_bundle A _ h).1 hh
  cases hdh : decode n k h with
  | Z j0 => exact ⟨j0, h, hh, hdh⟩
  | X j => rw [hdh] at hhi; exact hhi.elim
  | Y j => rw [hdh] at hhi; exact hhi.elim
  | G j => rw [hdh] at hhi; exact hhi.elim
  | P =>
    have : h = p := decode_injective n k (by rw [hdh, hp])
    exact absurd (hAh.symm.trans (congrArg A this)) h1
  | Q =>
    have : h = q := decode_injective n k (by rw [hdh, hq])
    exact absurd (hAh.symm.trans (congrArg A this)) h2
  | D t =>
    have hb := hD h ⟨t, hdh⟩
    have : g ∈ bundle A (A h) := (mem_bundle A _ g).2 hAh.symm
    rw [hb, Finset.mem_singleton] at this
    rw [this, hdh] at hg
    exact (hg trivial).elim

theorem high_idxZ {n k : ℕ} (hn : 2 * k + 2 ≤ n) (j : Fin (2 * k)) (h : Valid n k (.Z j)) :
    IsHigh (decode n k (idx n k hn (.Z j) h)) := by
  rw [decode_idx]; trivial

theorem low_idx {n k : ℕ} (hn : 2 * k + 2 ≤ n) (g : Good k) (hg : Valid n k g)
    (hl : ¬ IsHigh g) : ¬ IsHigh (decode n k (idx n k hn g hg)) := by
  rw [decode_idx]; exact hl

theorem lowset_cases (n : ℕ) (hn : 2 ^ 16 ≤ n) (B : Finset (Fin (n + 5 * kOf n)))
    (z : Fin (n + 5 * kOf n)) (hz : z ∈ B) (j0 : Fin (2 * kOf n))
    (hzZ : decode n (kOf n) z = .Z j0) (h1 : highCount B = 1) (hw : weightB B = Tw (kOf n)) :
    (∃ h, lowImage B = {Good.G h}) ∨ (∃ j, lowImage B = {Good.X j, Good.Y j}) := by
  refine (lemma_7 n hn (lowImage B) (fun g hg => ?_)).1 (low_weight B z hz j0 hzZ h1 hw)
  unfold lowImage at hg
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
  exact (Finset.mem_filter.1 ha).2

theorem count_fibers {α : Type*} [Fintype α] [DecidableEq α] {n K : ℕ} (b : Fin K → Fin n)
    (hb : Function.Injective b) (f : α → Fin n) (O : Finset α)
    (hO : ∀ a, a ∈ O ↔ ∃ j0, f a = b j0) :
    O.card = ∑ j0 : Fin K, (Finset.univ.filter (fun a => f a = b j0)).card := by
  have : O = Finset.univ.biUnion (fun j0 => Finset.univ.filter (fun a => f a = b j0)) := by
    ext a; rw [hO]; simp
  rw [this, Finset.card_biUnion]
  intro x _ y _ hxy
  refine Finset.disjoint_left.2 fun a ha hb' => hxy (hb ?_)
  rw [← (Finset.mem_filter.1 ha).2, ← (Finset.mem_filter.1 hb').2]

end PQAux

open PQAux

theorem solution (n : ℕ) (hn : 2 ^ 16 ≤ n) (σ : Fin n → (Fin (kOf n) → Fin 2))
    (hσ : ∀ i, σ i ∈ balancedWords (kOf n)) (hinj : Function.Injective σ)
    (A : Fin (n + 5 * kOf n) → Fin n)
    (hA : ∀ i, mu (kOf n) - ell (kOf n) ≤ valuation n σ i (bundle A i))
    (p q : Fin (n + 5 * kOf n)) (hp : decode n (kOf n) p = Good.P)
    (hq : decode n (kOf n) q = Good.Q) :
    A p ≠ A q ∧
    (∀ j : Fin (2 * kOf n), Contains (bundle A (A p) ∪ bundle A (A q)) (Good.X j) ↔
      Contains (bundle A (A p) ∪ bundle A (A q)) (Good.Y j)) ∧
    (Fset (bundle A (A p)) (bundle A (A q))).card + gCount (bundle A (A p)) (bundle A (A q))
      = kOf n := by
  obtain ⟨hEA, hD⟩ := exact_aux_weights n hn σ hσ hinj A hA
  have hone : ∀ i, highCount (bundle A i) = 1 := fun i => (hEA i).1
  have hw : ∀ i, weightB (bundle A i) = Tw (kOf n) := fun i => (hEA i).2.2.1
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hn2 : 2 * kOf n + 2 ≤ n := (construction_facts n hn (σ ⟨0, hn0⟩) (hσ _)).2.1
  have hmemb : ∀ (i : Fin n) (g : Fin (n + 5 * kOf n)), g ∈ bundle A i ↔ A g = i :=
    fun i g => mem_bundle A i g
  -- (1) different recipients
  have hpq : A p ≠ A q := by
    intro h
    have := high_unique A (A p) (hone _) (a := p) (b := q) ((hmemb _ _).2 rfl)
      ((hmemb _ _).2 h.symm) (by rw [hp]; trivial) (by rw [hq]; trivial)
    rw [this, hq] at hp; cases hp
  have hcont : ∀ (g : Good (kOf n)) (hg : Valid n (kOf n) g),
      Contains (bundle A (A p) ∪ bundle A (A q)) g ↔
        (A (idx n _ hn2 g hg) = A p ∨ A (idx n _ hn2 g hg) = A q) := by
    intro g hg
    rw [contains_idx hn2 _ g hg, Finset.mem_union, hmemb, hmemb]
  -- partners: an outside X_j or Y_j sits with its partner in a Z-bundle
  have partner : ∀ (j : Fin (2 * kOf n)) (x : Fin (n + 5 * kOf n)),
      (decode n _ x = .X j ∨ decode n _ x = .Y j) → A x ≠ A p → A x ≠ A q →
      idx n _ hn2 (.X j) trivial ∈ bundle A (A x) ∧
        idx n _ hn2 (.Y j) trivial ∈ bundle A (A x) := by
    intro j x hx h1 h2
    have hlow : ¬ IsHigh (decode n _ x) := by
      rcases hx with hx | hx <;> rw [hx] <;> exact id
    obtain ⟨j0, z, hz, hzZ⟩ := zbundle A p q hp hq hone hD x hlow h1 h2
    have hxL : decode n _ x ∈ lowImage (bundle A (A x)) :=
      Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨(hmemb _ _).2 rfl, hlow⟩, rfl⟩
    rcases lowset_cases n hn _ z hz j0 hzZ (hone _) (hw _) with ⟨h, hL⟩ | ⟨j', hL⟩
    · rw [hL] at hxL
      rcases hx with hx | hx <;> rw [hx] at hxL <;> simp at hxL
    · have hj : j' = j := by
        rw [hL] at hxL
        rcases hx with hx | hx <;> rw [hx] at hxL <;> simp at hxL <;>
          first | exact hxL.symm | exact hxL
      rw [hj] at hL
      rw [mem_lowImage hn2 _ (.X j) trivial (fun h => h), mem_lowImage hn2 _ (.Y j) trivial (fun h => h), hL]
      simp
  -- (2)
  have hXY : ∀ j : Fin (2 * kOf n), Contains (bundle A (A p) ∪ bundle A (A q)) (Good.X j) ↔
      Contains (bundle A (A p) ∪ bundle A (A q)) (Good.Y j) := by
    intro j
    rw [hcont (.X j) trivial, hcont (.Y j) trivial]
    have hxy : ∀ (h1 : A (idx n _ hn2 (.X j) trivial) ≠ A p)
        (h2 : A (idx n _ hn2 (.X j) trivial) ≠ A q),
        A (idx n _ hn2 (.Y j) trivial) = A (idx n _ hn2 (.X j) trivial) := fun h1 h2 =>
      (hmemb _ _).1 (partner j _ (Or.inl (decode_idx _ _ _ _ _)) h1 h2).2
    have hyx : ∀ (h1 : A (idx n _ hn2 (.Y j) trivial) ≠ A p)
        (h2 : A (idx n _ hn2 (.Y j) trivial) ≠ A q),
        A (idx n _ hn2 (.X j) trivial) = A (idx n _ hn2 (.Y j) trivial) := fun h1 h2 =>
      (hmemb _ _).1 (partner j _ (Or.inr (decode_idx _ _ _ _ _)) h1 h2).1
    constructor
    · intro h
      by_contra hc
      rw [not_or] at hc
      rw [hyx hc.1 hc.2] at h
      rcases h with h | h
      · exact hc.1 h
      · exact hc.2 h
    · intro h
      by_contra hc
      rw [not_or] at hc
      rw [hxy hc.1 hc.2] at h
      rcases h with h | h
      · exact hc.1 h
      · exact hc.2 h
  refine ⟨hpq, hXY, ?_⟩
  -- (3) counting the Z-bundles
  let b : Fin (2 * kOf n) → Fin n := fun j0 => A (idx n _ hn2 (.Z j0) trivial)
  have hbout : ∀ j0, b j0 ≠ A p ∧ b j0 ≠ A q := by
    intro j0
    constructor
    · intro h
      have := high_unique A (A p) (hone _) (a := idx n _ hn2 (.Z j0) trivial) (b := p)
        ((hmemb _ _).2 h) ((hmemb _ _).2 rfl) (high_idxZ _ _ _) (by rw [hp]; trivial)
      have h2 := decode_idx n _ hn2 (.Z j0) trivial
      rw [this, hp] at h2; cases h2
    · intro h
      have := high_unique A (A q) (hone _) (a := idx n _ hn2 (.Z j0) trivial) (b := q)
        ((hmemb _ _).2 h) ((hmemb _ _).2 rfl) (high_idxZ _ _ _) (by rw [hq]; trivial)
      have h2 := decode_idx n _ hn2 (.Z j0) trivial
      rw [this, hq] at h2; cases h2
  have hbinj : Function.Injective b := by
    intro j0 j1 h
    have := high_unique A (b j1) (hone _) (a := idx n _ hn2 (.Z j0) trivial)
      (b := idx n _ hn2 (.Z j1) trivial) ((hmemb _ _).2 h) ((hmemb _ _).2 rfl)
      (high_idxZ _ _ _) (high_idxZ _ _ _)
    have h2 : Good.Z j0 = Good.Z j1 := (decode_idx n _ hn2 (.Z j0) trivial).symm.trans
      ((congrArg (decode n (kOf n)) this).trans (decode_idx n _ hn2 (.Z j1) trivial))
    cases h2; rfl
  -- membership in a Z-bundle of an outside low good
  have hinZ : ∀ (g : Good (kOf n)) (hg : Valid n (kOf n) g), ¬ IsHigh g →
      (¬ Contains (bundle A (A p) ∪ bundle A (A q)) g ↔
        ∃ j0, A (idx n _ hn2 g hg) = b j0) := by
    intro g hg hl
    rw [hcont g hg]
    constructor
    · intro hc
      rw [not_or] at hc
      obtain ⟨j0, z, hz, hzZ⟩ := zbundle A p q hp hq hone hD (idx n _ hn2 g hg)
        (low_idx _ _ _ hl) hc.1 hc.2
      refine ⟨j0, ?_⟩
      have : z = idx n _ hn2 (.Z j0) trivial :=
        decode_injective n _ (hzZ.trans (decode_idx n _ hn2 (.Z j0) trivial).symm)
      show A (idx n _ hn2 g hg) = A (idx n _ hn2 (.Z j0) trivial)
      rw [← this]; exact ((hmemb _ _).1 hz).symm
    · rintro ⟨j0, hj0⟩ hc
      rw [hj0] at hc
      rcases hc with hc | hc
      · exact (hbout j0).1 hc
      · exact (hbout j0).2 hc
  -- each Z-bundle has exactly one G or exactly one X
  have hone' : ∀ j0, (Finset.univ.filter
        (fun h : Fin (kOf n) => A (idx n _ hn2 (.G h) trivial) = b j0)).card +
      (Finset.univ.filter
        (fun j : Fin (2 * kOf n) => A (idx n _ hn2 (.X j) trivial) = b j0)).card = 1 := by
    intro j0
    have hG : ∀ h : Fin (kOf n), A (idx n _ hn2 (.G h) trivial) = b j0 ↔
        Good.G h ∈ lowImage (bundle A (b j0)) := by
      intro h; rw [← mem_lowImage hn2 _ (.G h) trivial (fun h => h), hmemb]
    have hX : ∀ j : Fin (2 * kOf n), A (idx n _ hn2 (.X j) trivial) = b j0 ↔
        Good.X j ∈ lowImage (bundle A (b j0)) := by
      intro j; rw [← mem_lowImage hn2 _ (.X j) trivial (fun h => h), hmemb]
    rcases lowset_cases n hn (bundle A (b j0)) (idx n _ hn2 (.Z j0) trivial)
      ((hmemb _ _).2 rfl) j0 (decode_idx _ _ _ _ _) (hone _) (hw _) with ⟨h0, hL⟩ | ⟨j', hL⟩
    · have e1 : Finset.univ.filter
          (fun h : Fin (kOf n) => A (idx n _ hn2 (.G h) trivial) = b j0) = {h0} := by
        ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hG, hL]; simp
      have e2 : Finset.univ.filter
          (fun j : Fin (2 * kOf n) => A (idx n _ hn2 (.X j) trivial) = b j0) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hX, hL]; simp
      rw [e1, e2]; rfl
    · have e1 : Finset.univ.filter
          (fun h : Fin (kOf n) => A (idx n _ hn2 (.G h) trivial) = b j0) = ∅ := by
        ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hG, hL]; simp
      have e2 : Finset.univ.filter
          (fun j : Fin (2 * kOf n) => A (idx n _ hn2 (.X j) trivial) = b j0) = {j'} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [hX, hL]; simp
      rw [e1, e2]; rfl
  -- the two counts
  have cG := count_fibers b hbinj (fun h : Fin (kOf n) => A (idx n _ hn2 (.G h) trivial))
    (Finset.univ.filter (fun h : Fin (kOf n) =>
      ¬ Contains (bundle A (A p) ∪ bundle A (A q)) (Good.G h)))
    (fun h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hinZ (.G h) trivial (fun h => h))
  have cX := count_fibers b hbinj (fun j : Fin (2 * kOf n) => A (idx n _ hn2 (.X j) trivial))
    (Finset.univ.filter (fun j : Fin (2 * kOf n) =>
      ¬ Contains (bundle A (A p) ∪ bundle A (A q)) (Good.X j)))
    (fun j => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hinZ (.X j) trivial (fun h => h))
  have htot : (Finset.univ.filter (fun h : Fin (kOf n) =>
        ¬ Contains (bundle A (A p) ∪ bundle A (A q)) (Good.G h))).card +
      (Finset.univ.filter (fun j : Fin (2 * kOf n) =>
        ¬ Contains (bundle A (A p) ∪ bundle A (A q)) (Good.X j))).card = 2 * kOf n := by
    rw [cG, cX, ← Finset.sum_add_distrib]
    simp only [hone', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hg := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun h : Fin (kOf n) => Contains (bundle A (A p) ∪ bundle A (A q)) (Good.G h))
  have hx := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun j : Fin (2 * kOf n) => Contains (bundle A (A p) ∪ bundle A (A q)) (Good.X j))
  have hF : Fset (bundle A (A p)) (bundle A (A q)) = Finset.univ.filter
      (fun j : Fin (2 * kOf n) => Contains (bundle A (A p) ∪ bundle A (A q)) (Good.X j)) := by
    unfold Fset
    refine Finset.filter_congr fun j _ => ?_
    rw [← hXY j, and_self]
  rw [hF]
  unfold gCount
  simp only [Finset.card_univ, Fintype.card_fin] at hg hx
  omega
