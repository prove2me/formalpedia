-- Prove2me | solution 1 for CoarseMatching.LowerBound.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T09:53:45.156204+00:00
-- url     : https://prove2.me/submissions/97fcf58f-9156-48c2-8df2-073f17f3d32a

import Mathlib
import Definitions.hex_fa.hex_6a.Def_CoarseMatching_LowerBound_GraphLaws

section
open MeasureTheory Filter
open scoped BigOperators ENNReal

namespace CoarseMatching.LowerBound.Dev.L41

noncomputable section

/-! ### `ℝ≥0∞`-valued expectations under a `PMF` -/

def Ex {α : Type} (p : PMF α) (g : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * g a

lemma Ex_pure {α : Type} (a : α) (g : α → ℝ≥0∞) : Ex (PMF.pure a) g = g a := by
  classical
  unfold Ex
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

lemma Ex_bind {α β : Type} (p : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) :
    Ex (p.bind f) g = Ex p (fun a => Ex (f a) g) := by
  unfold Ex
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  rw [ENNReal.tsum_comm]

lemma Ex_map {α β : Type} (p : PMF α) (f : α → β) (g : β → ℝ≥0∞) :
    Ex (p.map f) g = Ex p (fun a => g (f a)) := by
  rw [← PMF.bind_pure_comp, Ex_bind]
  unfold Ex
  refine tsum_congr (fun a => ?_)
  congr 1
  exact Ex_pure (f a) g

lemma Ex_const {α : Type} (p : PMF α) (c : ℝ≥0∞) : Ex p (fun _ => c) = c := by
  unfold Ex
  rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

lemma Ex_mono {α : Type} (p : PMF α) {g g' : α → ℝ≥0∞} (h : ∀ a ∈ p.support, g a ≤ g' a) :
    Ex p g ≤ Ex p g' := by
  unfold Ex
  refine ENNReal.tsum_le_tsum (fun a => ?_)
  by_cases ha : p a = 0
  · simp [ha]
  · exact mul_le_mul_right (h a ((p.mem_support_iff a).2 ha)) _

lemma Ex_le_const {α : Type} (p : PMF α) {g : α → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ a ∈ p.support, g a ≤ c) : Ex p g ≤ c :=
  (Ex_mono p h).trans_eq (Ex_const p c)

lemma Ex_add {α : Type} (p : PMF α) (g g' : α → ℝ≥0∞) :
    Ex p (fun a => g a + g' a) = Ex p g + Ex p g' := by
  unfold Ex
  simp_rw [mul_add]
  exact ENNReal.tsum_add

lemma Ex_const_mul {α : Type} (p : PMF α) (c : ℝ≥0∞) (g : α → ℝ≥0∞) :
    Ex p (fun a => c * g a) = c * Ex p g := by
  unfold Ex
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr (fun a => by ring)

lemma Ex_mul_const {α : Type} (p : PMF α) (c : ℝ≥0∞) (g : α → ℝ≥0∞) :
    Ex p (fun a => g a * c) = Ex p g * c := by
  unfold Ex
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr (fun a => by ring)

lemma Ex_finset_sum {α ι : Type} (p : PMF α) (s : Finset ι) (g : ι → α → ℝ≥0∞) :
    Ex p (fun a => ∑ i ∈ s, g i a) = ∑ i ∈ s, Ex p (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [Ex_const]
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [Ex_add, ih]

lemma Ex_iid_prod {α : Type} (q : PMF α) (e : α) (f : α → ℝ≥0∞) (n : ℕ) :
    Ex (iid q n) (fun bs => ∏ i : Fin n, f (bs[i.val]?.getD e)) = (Ex q f) ^ n := by
  induction n with
  | zero => simp [iid, Ex_pure]
  | succ n ih =>
      rw [iid, Ex_bind]
      have : ∀ x, Ex ((iid q n).map (fun xs => x :: xs))
          (fun bs => ∏ i : Fin (n+1), f (bs[i.val]?.getD e)) = f x * (Ex q f) ^ n := by
        intro x
        rw [Ex_map, ← ih, ← Ex_const_mul]
        congr 1
        funext xs
        rw [Fin.prod_univ_succ]
        simp
      simp_rw [this]
      rw [Ex_mul_const, pow_succ']

lemma toOuterMeasure_eq_Ex {α : Type} (p : PMF α) (s : Set α) [DecidablePred (· ∈ s)] :
    p.toOuterMeasure s = Ex p (fun a => if a ∈ s then 1 else 0) := by
  rw [PMF.toOuterMeasure_apply]
  unfold Ex
  refine tsum_congr (fun a => ?_)
  by_cases h : a ∈ s <;> simp [h]

lemma toOuterMeasure_add_compl {α : Type} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s + p.toOuterMeasure sᶜ = 1 := by
  classical
  rw [toOuterMeasure_eq_Ex, toOuterMeasure_eq_Ex, ← Ex_add]
  conv_rhs => rw [← Ex_const p 1]
  congr 1
  funext a
  by_cases h : a ∈ s <;> simp [h]

lemma toReal_compl {α : Type} (p : PMF α) (s : Set α) :
    (p.toOuterMeasure s).toReal = 1 - (p.toOuterMeasure sᶜ).toReal := by
  have h := toOuterMeasure_add_compl p s
  have h1 : p.toOuterMeasure s ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq h)
  have h2 : p.toOuterMeasure sᶜ ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq h)
  have := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_one] at this
  linarith

/-! ### Supports of the sampling laws -/

lemma mem_support_subsetLaw {U : Type} [DecidableEq U] {s : Finset U} {k : ℕ}
    (hk : k ≤ s.card) {t : Finset U} (ht : t ∈ (subsetLaw s k).support) :
    t ⊆ s ∧ t.card = k := by
  unfold subsetLaw at ht
  rw [dif_pos hk] at ht
  exact Finset.mem_powersetCard.1 ((PMF.mem_support_uniformOfFinset_iff _ _).1 ht)

lemma Ex_uniformOfFinset {α : Type} (s : Finset α) (hs : s.Nonempty) (g : α → ℝ≥0∞) :
    Ex (PMF.uniformOfFinset s hs) g = (∑ a ∈ s, g a) * (s.card : ℝ≥0∞)⁻¹ := by
  classical
  unfold Ex
  rw [tsum_eq_sum (s := s)]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [PMF.uniformOfFinset_apply, if_pos ha, mul_comm]
  · intro a ha
    rw [PMF.uniformOfFinset_apply, if_neg ha, zero_mul]

/-! ### Counting -/

lemma card_filter_mem_powersetCard {U : Type} [DecidableEq U] (S : Finset U) (z : ℕ)
    (hz : 1 ≤ z) (x : U) (hx : x ∈ S) :
    S.card * ((S.powersetCard z).filter (fun O => x ∈ O)).card = z * S.card.choose z := by
  have hS : 1 ≤ S.card := Finset.card_pos.2 ⟨x, hx⟩
  have hcompl : (S.powersetCard z).filter (fun O => ¬ x ∈ O) = (S.erase x).powersetCard z := by
    ext O
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
    tauto
  have h := Finset.card_filter_add_card_filter_not (s := S.powersetCard z) (fun O => x ∈ O)
  rw [hcompl, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_erase_of_mem hx] at h
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, z = y + 1 := ⟨z - 1, by omega⟩
  rw [hm, hy] at h ⊢
  rw [Nat.add_sub_cancel, Nat.choose_succ_succ' m y] at h
  have hc : ((S.powersetCard (y+1)).filter (fun O => x ∈ O)).card = m.choose y := by omega
  rw [hc, Nat.add_one_mul_choose_eq, mul_comm]

lemma sum_card_inter_powersetCard {U : Type} [DecidableEq U] (S T : Finset U) (z : ℕ)
    (hz : 1 ≤ z) :
    S.card * ∑ O ∈ S.powersetCard z, (O ∩ T).card
      = (S ∩ T).card * (z * S.card.choose z) := by
  have h1 : ∑ O ∈ S.powersetCard z, (O ∩ T).card
      = ∑ x ∈ S ∩ T, ((S.powersetCard z).filter (fun O => x ∈ O)).card := by
    have e : ∀ O ∈ S.powersetCard z, (O ∩ T).card = ∑ x ∈ S ∩ T, if x ∈ O then 1 else 0 := by
      intro O hO
      have hOS := (Finset.mem_powersetCard.1 hO).1
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨a, b⟩; exact ⟨⟨hOS a, b⟩, a⟩
      · rintro ⟨⟨_, b⟩, a⟩; exact ⟨a, b⟩
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_boole, Nat.cast_id]
  rw [h1, Finset.mul_sum,
    Finset.sum_congr rfl (fun x hx =>
      card_filter_mem_powersetCard S z hz x (Finset.mem_inter.1 hx).1),
    Finset.sum_const, smul_eq_mul]

/-- The fraction of outside neighbors landing in `T`. -/
def frac {N : ℕ} (C T b : Finset (Fin N)) : ℝ≥0∞ :=
  (((b \ C) ∩ T).card : ℝ≥0∞) * (((b \ C).card : ℝ≥0∞))⁻¹

lemma Ex_frac_neighbor {N : ℕ} (C T : Finset (Fin N)) (d z : ℕ) (hz : 1 ≤ z)
    (hI : d - z ≤ C.card) (hO : z ≤ (Finset.univ \ C).card)
    (hT : 3 * T.card ≤ (Finset.univ \ C).card) :
    Ex (neighborLaw C d z) (frac C T) ≤ 3⁻¹ := by
  unfold neighborLaw
  rw [Ex_bind]
  refine Ex_le_const _ (fun I hIs => ?_)
  have hIC := (mem_support_subsetLaw hI hIs).1
  rw [Ex_map]
  set S := Finset.univ \ C with hS
  have hlaw : subsetLaw S z = PMF.uniformOfFinset (S.powersetCard z)
      (Finset.powersetCard_nonempty.mpr hO) := by
    unfold subsetLaw
    rw [dif_pos hO]
  rw [hlaw, Ex_uniformOfFinset]
  have hf : ∀ O ∈ S.powersetCard z,
      frac C T (I ∪ O) = ((O ∩ T).card : ℝ≥0∞) * (z : ℝ≥0∞)⁻¹ := by
    intro O hOm
    obtain ⟨hOS, hOc⟩ := Finset.mem_powersetCard.1 hOm
    have : (I ∪ O) \ C = O := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        exact h1.resolve_left (fun hi => h2 (hIC hi))
      · intro hx
        exact ⟨Or.inr hx, (Finset.mem_sdiff.1 (hOS hx)).2⟩
    unfold frac
    rw [this, hOc]
  rw [Finset.sum_congr rfl hf, ← Finset.sum_mul, ← Nat.cast_sum, Finset.card_powersetCard]
  set σ := ∑ O ∈ S.powersetCard z, (O ∩ T).card with hσ
  set K := S.card.choose z with hK
  have hKpos : 0 < K := Nat.choose_pos hO
  have hSpos : 0 < S.card := lt_of_lt_of_le hz hO
  have hnat : 3 * σ ≤ z * K := by
    have h := sum_card_inter_powersetCard S T z hz
    rw [← hσ, ← hK] at h
    have h3 : 3 * (S ∩ T).card ≤ S.card :=
      le_trans (Nat.mul_le_mul_left 3 (Finset.card_le_card Finset.inter_subset_right)) hT
    have : S.card * (3 * σ) ≤ S.card * (z * K) := by
      calc S.card * (3 * σ) = 3 * (S.card * σ) := by ring
        _ = (3 * (S ∩ T).card) * (z * K) := by rw [h]; ring
        _ ≤ S.card * (z * K) := Nat.mul_le_mul_right _ h3
    exact Nat.le_of_mul_le_mul_left this hSpos
  have hz0 : (z : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : z ≠ 0)
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hzK0 : (z : ℝ≥0∞) * K ≠ 0 := mul_ne_zero hz0 hK0
  have hzKt : (z : ℝ≥0∞) * K ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  rw [mul_assoc, ← ENNReal.mul_inv (Or.inl hz0) (Or.inl (ENNReal.natCast_ne_top _)),
    ← div_eq_mul_inv]
  apply ENNReal.div_le_of_le_mul
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num))
    (Or.inl (by norm_num)), mul_comm]
  exact_mod_cast hnat

/-! ### The graphs -/

lemma left_ne_right {N : ℕ} (u i : Fin N) : left u ≠ right i := by
  intro h
  have := congrArg Fin.val h
  simp [left, right] at this
  omega

lemma left_inj {N : ℕ} : Function.Injective (left (N := N)) := Fin.castAdd_injective N N

lemma right_inj {N : ℕ} : Function.Injective (right (N := N)) := Fin.natAdd_injective N N

lemma ann_edge {N : ℕ} (B : NeighborLists N) (x y : Fin (N+N)) :
    (∃ u ∈ hardStream .edge B, announces u x y) ↔
      ∃ i : Fin N, ∃ u ∈ B i, x = left u ∧ y = right i := by
  simp only [hardStream, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    Finset.mem_sort]
  constructor
  · rintro ⟨w, ⟨i, u, hu, rfl⟩, h⟩
    exact ⟨i, u, hu, h⟩
  · rintro ⟨i, u, hu, h⟩
    exact ⟨_, ⟨i, u, hu, rfl⟩, h⟩

lemma ann_vertex {N : ℕ} (B : NeighborLists N) (x y : Fin (N+N)) :
    (∃ u ∈ hardStream .vertex B, announces u x y) ↔
      ∃ i : Fin N, ∃ u ∈ B i, x = right i ∧ y = left u := by
  simp only [hardStream, List.mem_append, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨w, (⟨u, rfl⟩ | ⟨i, rfl⟩), h⟩
    · simp [announces] at h
    · obtain ⟨hx, hy⟩ := h
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨i, u, hu, hx, rfl⟩
  · rintro ⟨i, u, hu, hx, hy⟩
    exact ⟨_, Or.inr ⟨i, rfl⟩, hx, hy ▸ Finset.mem_image_of_mem _ hu⟩

lemma hardGraph_adj {N : ℕ} (B : NeighborLists N) (x y : Fin (N+N)) :
    (hardGraph B).Adj x y ↔
      ∃ i : Fin N, ∃ u ∈ B i, (x = left u ∧ y = right i) ∨ (x = right i ∧ y = left u) := by
  unfold hardGraph streamGraph
  rw [SimpleGraph.fromRel_adj, ann_edge, ann_edge]
  constructor
  · rintro ⟨_, (⟨i, u, hu, h1, h2⟩ | ⟨i, u, hu, h1, h2⟩)⟩
    · exact ⟨i, u, hu, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨i, u, hu, Or.inr ⟨h2, h1⟩⟩
  · rintro ⟨i, u, hu, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · refine ⟨?_, Or.inl ⟨i, u, hu, h1, h2⟩⟩
      rw [h1, h2]; exact left_ne_right u i
    · refine ⟨?_, Or.inr ⟨i, u, hu, h2, h1⟩⟩
      rw [h1, h2]; exact (left_ne_right u i).symm

lemma streamGraph_hard {N : ℕ} (mode : Arrival) (B : NeighborLists N) :
    streamGraph (hardStream mode B) = hardGraph B := by
  cases mode with
  | edge => rfl
  | vertex =>
      ext x y
      rw [hardGraph_adj]
      unfold streamGraph
      rw [SimpleGraph.fromRel_adj, ann_vertex, ann_vertex]
      constructor
      · rintro ⟨_, (⟨i, u, hu, h1, h2⟩ | ⟨i, u, hu, h1, h2⟩)⟩
        · exact ⟨i, u, hu, Or.inr ⟨h1, h2⟩⟩
        · exact ⟨i, u, hu, Or.inl ⟨h2, h1⟩⟩
      · rintro ⟨i, u, hu, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
        · refine ⟨?_, Or.inr ⟨i, u, hu, h2, h1⟩⟩
          rw [h1, h2]; exact left_ne_right u i
        · refine ⟨?_, Or.inl ⟨i, u, hu, h1, h2⟩⟩
          rw [h1, h2]; exact (left_ne_right u i).symm

lemma respects_hard {N : ℕ} (mode : Arrival) (B : NeighborLists N) :
    Respects (hardColor N) (streamGraph (hardStream mode B)) := by
  rw [streamGraph_hard]
  intro x y h
  rw [hardGraph_adj] at h
  have hl : ∀ u : Fin N, hardColor N (left u) = false := by
    intro u
    exact decide_eq_false (show ¬ N ≤ u.val by have := u.isLt; omega)
  have hr : ∀ u : Fin N, hardColor N (right u) = true := by
    intro u
    simp [hardColor, right]
  obtain ⟨i, u, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := h
  · rw [hl, hr]; decide
  · rw [hl, hr]; decide

lemma legal_hard {N : ℕ} (mode : Arrival) (B : NeighborLists N) :
    Legal mode (hardStream mode B) := by
  cases mode with
  | edge =>
      let L : List (Fin N × Fin N) :=
        (List.finRange N).flatMap (fun i => ((B i).sort (· ≤ ·)).map (fun u => (u, i)))
      have hL : hardStream .edge B = L.map (fun p => Sum.inl (left p.1, right p.2)) := by
        simp only [hardStream, L, List.map_flatMap, List.map_map]
        rfl
      have hLn : L.Nodup := by
        refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
        · exact ((B i).sort_nodup (· ≤ ·)).map (fun a b h => (Prod.ext_iff.1 h).1)
        · refine (List.nodup_finRange N).imp (fun {i j} hij => ?_)
          intro p hp hq
          obtain ⟨_, _, h1⟩ := List.mem_map.1 hp
          obtain ⟨_, _, h2⟩ := List.mem_map.1 hq
          exact hij ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm)
      refine ⟨?_, ?_⟩
      · intro w hw
        rw [hL] at hw
        obtain ⟨p, _, rfl⟩ := List.mem_map.1 hw
        exact ⟨_, _, rfl, left_ne_right _ _⟩
      · rw [hL, List.filterMap_map]
        have : (L.filterMap ((fun u : Update (N+N) => match u with
              | .inl (x,y) => some (s(x,y) : Sym2 (Fin (N+N)))
              | .inr _ => none) ∘ (fun p => Sum.inl (left p.1, right p.2))))
            = L.map (fun p => s(left p.1, right p.2)) := by
          rw [← List.filterMap_eq_map]
          rfl
        refine (congrArg List.Nodup this).mpr ?_
        refine hLn.map (fun p q h => ?_)
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (left_inj h1) (right_inj h2)
        · exact absurd h1 (left_ne_right _ _)
  | vertex =>
      let l1 : List (Fin (N+N) × Finset (Fin (N+N))) :=
        (List.finRange N).map (fun u => (left u, ∅))
      let l2 : List (Fin (N+N) × Finset (Fin (N+N))) :=
        (List.finRange N).map (fun i => (right i, (B i).image left))
      have h1 : l1.map Prod.fst = (List.finRange N).map left := by
        simp only [l1, List.map_map]; rfl
      have h2 : l2.map Prod.fst = (List.finRange N).map right := by
        simp only [l2, List.map_map]; rfl
      refine ⟨l1 ++ l2, ?_, ?_, ?_, ?_⟩
      · simp only [hardStream, l1, l2, List.map_append, List.map_map]
        rfl
      · rw [List.map_append, h1, h2]
        refine List.Nodup.append ((List.nodup_finRange N).map left_inj)
          ((List.nodup_finRange N).map right_inj) ?_
        intro x hx hy
        obtain ⟨u, _, rfl⟩ := List.mem_map.1 hx
        obtain ⟨i, _, h⟩ := List.mem_map.1 hy
        exact left_ne_right u i h.symm
      · intro v
        rw [List.map_append, h1, h2, List.mem_append]
        induction v using Fin.addCases with
        | left i => exact Or.inl (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩)
        | right i => exact Or.inr (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩)
      · intro i v hv x hx
        have hlen : l1.length = N := by simp [l1]
        by_cases hi : i < l1.length
        · rw [List.getElem?_append_left hi] at hv
          obtain ⟨u, _, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hv)
          simp at hx
        · rw [List.getElem?_append_right (by omega)] at hv
          obtain ⟨j, _, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hv)
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hx
          rw [List.take_append, List.take_of_length_le (by omega), List.map_append,
            List.mem_append, h1]
          exact Or.inl (List.mem_map.2 ⟨u, List.mem_finRange _, rfl⟩)

lemma vc_le {N : ℕ} (C : Finset (Fin N)) (B : NeighborLists N) :
    vc (hardGraph B) ≤ C.card + (Finset.univ.filter (fun i => ¬ B i ⊆ C)).card := by
  classical
  set A := Finset.univ.filter (fun i => ¬ B i ⊆ C) with hA
  let D : Finset (Fin (N+N)) := C.image left ∪ A.image right
  have hcover : (hardGraph B).IsVertexCover (D : Set (Fin (N+N))) := by
    intro x y hxy
    rw [hardGraph_adj] at hxy
    obtain ⟨i, u, hu, h⟩ := hxy
    have key : left u ∈ D ∨ right i ∈ D := by
      by_cases hs : B i ⊆ C
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hs hu)))
      · refine Or.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_))
        simp [hA, hs]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key
    · exact key.symm
  have h1 : vc (hardGraph B) ≤ D.card := by
    unfold vc
    exact Nat.find_min' _ ⟨D, rfl, hcover⟩
  refine h1.trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add Finset.card_image_le Finset.card_image_le

lemma image_card_le_mm {N : ℕ} (B : NeighborLists N) (r : Fin N → Fin N)
    (hr : ∀ i, r i ∈ B i) : (Finset.univ.image r).card ≤ mm (hardGraph B) := by
  classical
  set T := Finset.univ.image r with hT
  have hsel : ∀ u : T, ∃ i, r i = u.1 := by
    intro u
    obtain ⟨i, _, h⟩ := Finset.mem_image.1 u.2
    exact ⟨i, h⟩
  choose σ hσ using hsel
  have hadj : ∀ u : T, s(left u.1, right (σ u)) ∈ (hardGraph B).edgeSet := by
    intro u
    rw [SimpleGraph.mem_edgeSet, hardGraph_adj]
    refine ⟨σ u, u.1, ?_, Or.inl ⟨rfl, rfl⟩⟩
    rw [← hσ u]; exact hr _
  let e : T → (hardGraph B).edgeSet := fun u => ⟨_, hadj u⟩
  have einj : Function.Injective e := by
    intro u v h
    have h' : s(left u.1, right (σ u)) = s(left v.1, right (σ v)) := congrArg Subtype.val h
    rcases Sym2.eq_iff.1 h' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Subtype.ext (left_inj h1)
    · exact absurd h1 (left_ne_right _ _)
  let M : Finset (hardGraph B).edgeSet := Finset.univ.image e
  have hM : CatalyticMatching.General.IsMatching M := by
    intro v a ha b hb hva hvb
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hb
    have h1 : v = left u.1 ∨ v = right (σ u) := Sym2.mem_iff.1 hva
    have h2 : v = left w.1 ∨ v = right (σ w) := Sym2.mem_iff.1 hvb
    have : u = w := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Subtype.ext (left_inj (h1.symm.trans h2))
      · exact absurd (h1.symm.trans h2) (left_ne_right _ _)
      · exact absurd (h2.symm.trans h1) (left_ne_right _ _)
      · have hs : σ u = σ w := right_inj (h1.symm.trans h2)
        exact Subtype.ext (by rw [← hσ u, ← hσ w, hs])
    rw [this]
  have hcard : M.card = T.card := by
    simp only [M]
    rw [Finset.card_image_of_injective _ einj, Finset.card_univ, Fintype.card_coe]
  rw [← hcard]
  unfold mm CatalyticMatching.General.matchingNumber
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hM⟩)

/-- Deterministic core of the union bound. -/
lemma one_le_sum_prod_frac {N : ℕ} (C : Finset (Fin N)) (B : NeighborLists N)
    (hne : ∀ i, (B i \ C).Nonempty) (hmm : 4 * mm (hardGraph B) ≤ N) :
    (1 : ℝ≥0∞) ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin N) => 4 * T.card ≤ N),
      ∏ i, frac C T (B i) := by
  classical
  set F := Finset.univ.filter (fun T : Finset (Fin N) => 4 * T.card ≤ N) with hF
  have hnat : ∏ i, (B i \ C).card ≤ ∑ T ∈ F, ∏ i, ((B i \ C) ∩ T).card := by
    have hsub : Fintype.piFinset (fun i => B i \ C)
        ⊆ F.biUnion (fun T => Fintype.piFinset (fun i => (B i \ C) ∩ T)) := by
      intro r hr
      rw [Fintype.mem_piFinset] at hr
      refine Finset.mem_biUnion.2 ⟨Finset.univ.image r, ?_, ?_⟩
      · have := image_card_le_mm B r (fun i => (Finset.mem_sdiff.1 (hr i)).1)
        simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · rw [Fintype.mem_piFinset]
        intro i
        exact Finset.mem_inter.2 ⟨hr i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    simpa only [Fintype.card_piFinset] using this
  have hb0 : (∏ i, ((B i \ C).card : ℝ≥0∞)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact_mod_cast (Finset.card_pos.2 (hne i)).ne'
  have hbt : (∏ i, ((B i \ C).card : ℝ≥0∞)) ≠ ∞ :=
    ENNReal.prod_ne_top (fun _ _ => ENNReal.natCast_ne_top _)
  have e : ∀ T : Finset (Fin N), ∏ i, frac C T (B i)
      = (∏ i, (((B i \ C) ∩ T).card : ℝ≥0∞)) * (∏ i, ((B i \ C).card : ℝ≥0∞))⁻¹ := by
    intro T
    unfold frac
    rw [Finset.prod_mul_distrib, ENNReal.prod_inv_distrib]
    intro i _ j _ _
    exact Or.inr (ENNReal.natCast_ne_top _)
  simp_rw [e]
  rw [← Finset.sum_mul, ← ENNReal.mul_inv_cancel hb0 hbt]
  refine mul_le_mul_left ?_ _
  exact_mod_cast hnat

/-! ### The two concentration bounds -/

lemma valid_facts {N : ℕ} (F : GraphParameters N) (hF : F.Valid) :
    24 ≤ F.a ∧ (F.h : ℝ) ≤ N / F.a ∧ 24 * F.h ≤ N := by
  obtain ⟨hc, ha, _, _, hah, _⟩ := hF
  have h24 : 24 ≤ F.a := by rw [ha]; nlinarith
  have hpos : 0 < F.a := by linarith
  refine ⟨h24, ?_, ?_⟩
  · rw [le_div_iff₀ hpos, mul_comm]; exact hah
  · have : (24 : ℝ) * F.h ≤ N :=
      (mul_le_mul_of_nonneg_right h24 (Nat.cast_nonneg _)).trans hah
    exact_mod_cast this

lemma cover_bad {N : ℕ} (F : GraphParameters N) (hF : F.Valid) :
    ((graphLaw N F.h F.d F.P₀).toOuterMeasure
      {B | (vc (hardGraph B) : ℝ) ≤ 3*(N : ℝ)/F.a}ᶜ).toReal
      ≤ Real.exp ((N / F.a) * (1 - 2 * Real.log 2)) := by
  classical
  obtain ⟨h24, hhN, hh⟩ := valid_facts F hF
  have hpos : 0 < F.a := by linarith
  obtain ⟨_, _, _, hdh, _, h4, _⟩ := hF
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ?_
  rw [toOuterMeasure_eq_Ex]
  unfold graphLaw
  rw [Ex_bind]
  refine Ex_le_const _ (fun C hC => ?_)
  have hhU : F.h ≤ (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  have hCc : C.card = F.h := (mem_support_subsetLaw hhU hC).2
  rw [Ex_map]
  set q := F.P₀.bind (fun z => neighborLaw C F.d z.val) with hq
  let g : Finset (Fin N) → ℝ≥0∞ := fun b => if b ⊆ C then 1 else 2
  set K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(2 * (N / F.a)) * Real.log 2)) with hK
  have hpt : ∀ bs : List (Finset (Fin N)),
      (if (fun i : Fin N => bs[i.val]?.getD ∅) ∈
          ({B : NeighborLists N | (vc (hardGraph B) : ℝ) ≤ 3*(N : ℝ)/F.a}ᶜ) then (1:ℝ≥0∞) else 0)
        ≤ K * ∏ i : Fin N, g (bs[i.val]?.getD ∅) := by
    intro bs
    split_ifs with hbad
    swap
    · exact zero_le
    set B : NeighborLists N := fun i => bs[i.val]?.getD ∅ with hB
    rw [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hbad
    set m := (Finset.univ.filter (fun i => ¬ B i ⊆ C)).card with hm
    have hvc : (vc (hardGraph B) : ℝ) ≤ F.h + m := by
      have := vc_le C B
      rw [hCc, ← hm] at this
      exact_mod_cast this
    have hmbig : 2 * (N / F.a) ≤ (m : ℝ) := by
      have e : 3 * (N : ℝ) / F.a = 3 * (N / F.a) := by ring
      linarith
    have hprod : ∏ i : Fin N, g (B i) = (2 : ℝ≥0∞) ^ m := by
      simp only [g]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    show (1 : ℝ≥0∞) ≤ K * ∏ i : Fin N, g (B i)
    rw [hprod]
    have e2 : (2 : ℝ≥0∞) ^ m = ENNReal.ofReal ((2:ℝ) ^ m) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [e2, hK, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.one_le_ofReal]
    have e3 : (2:ℝ) ^ m = Real.exp (m * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [e3, ← Real.exp_add, Real.one_le_exp_iff]
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hmbig hl]
  refine (Ex_mono _ (fun bs _ => hpt bs)).trans ?_
  rw [Ex_const_mul, Ex_iid_prod q ∅ g N]
  have hg : Ex q g ≤ ENNReal.ofReal (1 + 1 / F.a) := by
    have h1 : Ex q g = 1 + Ex q (fun b => if b ⊆ C then 0 else 1) := by
      conv_rhs => arg 1; rw [← Ex_const q 1]
      rw [← Ex_add]
      congr 1
      funext b
      by_cases hb : b ⊆ C
      · simp [g, hb]
      · simp only [g, if_neg hb]; exact one_add_one_eq_two.symm
    have h2 : Ex q (fun b => if b ⊆ C then 0 else 1)
        ≤ F.P₀.toOuterMeasure {z | 0 < z.val} := by
      rw [toOuterMeasure_eq_Ex, hq, Ex_bind]
      refine Ex_mono _ (fun z _ => ?_)
      by_cases hz : z ∈ {z : Fin (F.d+1) | 0 < z.val}
      · rw [if_pos hz]
        exact Ex_le_const _ (fun b _ => by split_ifs <;> simp)
      · rw [if_neg hz]
        have hz0 : z.val = 0 := by
          simp only [Set.mem_setOf_eq] at hz; omega
        rw [hz0]
        refine Ex_le_const _ (fun b hb => ?_)
        have hbC : b ⊆ C := by
          unfold neighborLaw at hb
          rw [PMF.mem_support_bind_iff] at hb
          obtain ⟨I, hI, hb⟩ := hb
          rw [PMF.mem_support_map_iff] at hb
          obtain ⟨O, hO, rfl⟩ := hb
          have hI' := mem_support_subsetLaw (by omega : F.d - 0 ≤ C.card) hI
          have hO' := mem_support_subsetLaw (Nat.zero_le _) hO
          rw [Finset.card_eq_zero.1 hO'.2, Finset.union_empty]
          exact hI'.1
        rw [if_pos hbC]
    have h3 : F.P₀.toOuterMeasure {z | 0 < z.val} ≤ ENNReal.ofReal (1 / F.a) := by
      have hne : F.P₀.toOuterMeasure {z | 0 < z.val} ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top
          (le_self_add.trans_eq (toOuterMeasure_add_compl _ _))
      exact (ENNReal.le_ofReal_iff_toReal_le hne (by positivity)).2 h4
    rw [h1, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    exact add_le_add le_rfl (h2.trans h3)
  have hg' : Ex q g ≤ ENNReal.ofReal (Real.exp (1 / F.a)) := by
    refine hg.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [add_comm]; exact Real.add_one_le_exp _
  refine (mul_le_mul_right (pow_le_pow_left' hg' N) K).trans_eq ?_
  rw [hK, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  ring

lemma matching_bad {N : ℕ} (F : GraphParameters N) (hF : F.Valid) :
    ((graphLaw N F.h F.d F.P₁).toOuterMeasure
      {B | (N : ℝ)/4 ≤ (mm (hardGraph B) : ℝ)}ᶜ).toReal ≤ (2/3 : ℝ) ^ N := by
  classical
  obtain ⟨_, _, hh⟩ := valid_facts F hF
  obtain ⟨_, _, _, hdh, _, _, h4⟩ := hF
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [toOuterMeasure_eq_Ex]
  unfold graphLaw
  rw [Ex_bind]
  refine Ex_le_const _ (fun C hC => ?_)
  have hhU : F.h ≤ (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  have hCc : C.card = F.h := (mem_support_subsetLaw hhU hC).2
  have hSc : (Finset.univ \ C).card = N - F.h := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hCc]
  rw [Ex_map]
  set q := F.P₁.bind (fun z => neighborLaw C F.d z.val) with hq
  have hzpos : ∀ z ∈ F.P₁.support, 0 < z.val := by
    intro z hz
    exact (F.P₁.toOuterMeasure_apply_eq_one_iff _).1 h4 hz
  have hqne : ∀ b ∈ q.support, (b \ C).Nonempty := by
    intro b hb
    rw [hq, PMF.mem_support_bind_iff] at hb
    obtain ⟨z, hz, hb⟩ := hb
    have hz1 := hzpos z hz
    have hzd : z.val ≤ F.d := Nat.lt_succ_iff.1 z.isLt
    unfold neighborLaw at hb
    rw [PMF.mem_support_bind_iff] at hb
    obtain ⟨I, hI, hb⟩ := hb
    rw [PMF.mem_support_map_iff] at hb
    obtain ⟨O, hO, rfl⟩ := hb
    have hO' := mem_support_subsetLaw (by omega : z.val ≤ (Finset.univ \ C).card) hO
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [hO'.2]; exact hz1 : 0 < O.card)
    exact ⟨x, Finset.mem_sdiff.2
      ⟨Finset.mem_union_right _ hx, (Finset.mem_sdiff.1 (hO'.1 hx)).2⟩⟩
  have hiid : ∀ n, ∀ bs ∈ (iid q n).support, bs.length = n ∧ ∀ b ∈ bs, b ∈ q.support := by
    intro n
    induction n with
    | zero =>
        intro bs hbs
        rw [iid, PMF.mem_support_pure_iff] at hbs
        subst hbs; simp
    | succ n ih =>
        intro bs hbs
        rw [iid, PMF.mem_support_bind_iff] at hbs
        obtain ⟨x, hx, hbs⟩ := hbs
        rw [PMF.mem_support_map_iff] at hbs
        obtain ⟨xs, hxs, rfl⟩ := hbs
        obtain ⟨h1, h2⟩ := ih xs hxs
        refine ⟨by simp [h1], fun b hb => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hx
        · exact h2 b hb
  set Fam := Finset.univ.filter (fun T : Finset (Fin N) => 4 * T.card ≤ N) with hFam
  have hpt : ∀ bs ∈ (iid q N).support,
      (if (fun i : Fin N => bs[i.val]?.getD ∅) ∈
          ({B : NeighborLists N | (N : ℝ)/4 ≤ (mm (hardGraph B) : ℝ)}ᶜ) then (1:ℝ≥0∞) else 0)
        ≤ ∑ T ∈ Fam, ∏ i : Fin N, frac C T (bs[i.val]?.getD ∅) := by
    intro bs hbs
    split_ifs with hbad
    swap
    · exact zero_le
    obtain ⟨hlen, hmem⟩ := hiid N bs hbs
    set B : NeighborLists N := fun i => bs[i.val]?.getD ∅ with hB
    rw [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hbad
    have hmm : 4 * mm (hardGraph B) ≤ N := by
      have : (4 * mm (hardGraph B) : ℝ) ≤ N := by linarith
      exact_mod_cast this
    refine one_le_sum_prod_frac C B (fun i => hqne _ (hmem _ ?_)) hmm
    have hi : i.val < bs.length := by rw [hlen]; exact i.isLt
    simp only [hB, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  refine (Ex_mono _ hpt).trans ?_
  rw [Ex_finset_sum]
  have hT : ∀ T ∈ Fam, Ex (iid q N) (fun bs => ∏ i : Fin N, frac C T (bs[i.val]?.getD ∅))
      ≤ (3⁻¹ : ℝ≥0∞) ^ N := by
    intro T hT
    rw [Ex_iid_prod q ∅ (frac C T) N]
    refine pow_le_pow_left' ?_ N
    rw [hq, Ex_bind]
    refine Ex_le_const _ (fun z hz => ?_)
    have hz1 := hzpos z hz
    have hzd : z.val ≤ F.d := Nat.lt_succ_iff.1 z.isLt
    have hT' : 4 * T.card ≤ N := (Finset.mem_filter.1 hT).2
    exact Ex_frac_neighbor C T F.d z.val hz1 (by omega) (by omega) (by omega)
  refine (Finset.sum_le_sum hT).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : Fam.card ≤ 2 ^ N := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have e : ENNReal.ofReal ((2/3 : ℝ) ^ N) = ((2 ^ N : ℕ) : ℝ≥0∞) * (3⁻¹ : ℝ≥0∞) ^ N := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_pow, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [e]
  exact mul_le_mul_left (by exact_mod_cast hcard) _

/-! ### The test gap -/

lemma gap_bound {N S : ℕ} (F : GraphParameters N) (hF : F.Valid) (hN : 0 < N)
    (A : Estimator (N+N) S) (mode : Arrival) (p : ℕ) (hp : 1 ≤ p)
    (hA : Correct A mode p F.c true)
    (h0 : 1 - 1/40 ≤ coverProbability N F) (h1 : 1 - 1/40 ≤ matchingProbability N F) :
    1/4 ≤ graphTestGap F A mode p := by
  classical
  obtain ⟨h24, _, _⟩ := valid_facts F hF
  have hapos : 0 < F.a := by linarith
  obtain ⟨hc, ha, _, _, _, _⟩ := hF
  have hcpos : 0 < F.c := by linarith
  set t : ℝ := (N : ℝ)/(8*F.c) with ht
  let acc : NeighborLists N → ℝ := fun B =>
    ((A.law p (hardColor N) (hardStream mode B) : Measure ℝ) (Set.Ioi t)).toReal
  have hprob : ∀ B : NeighborLists N,
      IsProbabilityMeasure (A.law p (hardColor N) (hardStream mode B) : Measure ℝ) :=
    fun B => (A.law p (hardColor N) (hardStream mode B)).2
  have hacc1 : ∀ B, acc B ≤ 1 := by
    intro B
    have := hprob B
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hacc0 : ∀ B, 0 ≤ acc B := fun B => ENNReal.toReal_nonneg
  have hcorr : ∀ B : NeighborLists N,
      (2/3 : ℝ) ≤ ((A.law p (hardColor N) (hardStream mode B) : Measure ℝ)
        (Set.Icc ((mm (hardGraph B) : ℝ) / F.c) (F.c * (vc (hardGraph B) : ℝ)))).toReal := by
    intro B
    have := hprob B
    have h := hA (hardColor N) (hardStream mode B) (legal_hard mode B) (respects_hard mode B)
    rw [streamGraph_hard] at h
    simp only [if_true] at h
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at h
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h
  -- cover side
  have hlow : ∀ B : NeighborLists N, (vc (hardGraph B) : ℝ) ≤ 3*(N : ℝ)/F.a → acc B ≤ 1/3 := by
    intro B hB
    have := hprob B
    have hcv : F.c * (vc (hardGraph B) : ℝ) ≤ t := by
      refine (mul_le_mul_of_nonneg_left hB hcpos.le).trans_eq ?_
      rw [ht, ha]
      have := hcpos.ne'
      field_simp
      ring
    set μ : Measure ℝ := (A.law p (hardColor N) (hardStream mode B) : Measure ℝ) with hμ
    set I := Set.Icc ((mm (hardGraph B) : ℝ) / F.c) (F.c * (vc (hardGraph B) : ℝ)) with hI
    have hsub : Set.Ioi t ⊆ Iᶜ := by
      intro x hx hxI
      exact absurd (lt_of_lt_of_le hx (hxI.2.trans hcv)) (lt_irrefl _)
    have h1' : μ.real (Set.Ioi t) ≤ μ.real Iᶜ := measureReal_mono hsub
    rw [probReal_compl_eq_one_sub measurableSet_Icc] at h1'
    have h2' : 2/3 ≤ μ.real I := hcorr B
    show μ.real (Set.Ioi t) ≤ 1/3
    linarith
  have hhigh : ∀ B : NeighborLists N, (N : ℝ)/4 ≤ (mm (hardGraph B) : ℝ) → 2/3 ≤ acc B := by
    intro B hB
    have := hprob B
    have htm : t < (mm (hardGraph B) : ℝ) / F.c := by
      have hNr : (0:ℝ) < N := by exact_mod_cast hN
      have h1' : t < (N : ℝ)/4 / F.c := by
        rw [ht, div_div]
        exact div_lt_div_of_pos_left hNr (by positivity) (by linarith)
      exact h1'.trans_le (div_le_div_of_nonneg_right hB hcpos.le)
    refine (hcorr B).trans ?_
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro x hx
    exact lt_of_lt_of_le htm hx.1
  -- averaging
  have hsum : ∀ P : PMF (NeighborLists N), ∑ B, (P B).toReal = 1 := by
    intro P
    rw [← ENNReal.toReal_sum (fun a _ => P.apply_ne_top a)]
    have : ∑ a, P a = 1 := by
      rw [← tsum_fintype (L := .unconditional _)]; exact P.tsum_coe
    rw [this, ENNReal.toReal_one]
  have hset : ∀ (P : PMF (NeighborLists N)) (s : Set (NeighborLists N)),
      (P.toOuterMeasure s).toReal = ∑ B, if B ∈ s then (P B).toReal else 0 := by
    intro P s
    rw [PMF.toOuterMeasure_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl (fun B _ => ?_)
      by_cases h : B ∈ s <;> simp [h]
    · intro B _
      by_cases h : B ∈ s <;> simp [h, P.apply_ne_top]
  set μ0 := graphLaw N F.h F.d F.P₀ with hμ0
  set μ1 := graphLaw N F.h F.d F.P₁ with hμ1
  have hA0 : graphAcceptance F F.P₀ A mode p ≤ 1/3 + 1/40 := by
    have e : graphAcceptance F F.P₀ A mode p = ∑ B, (μ0 B).toReal * acc B := rfl
    have hc0 := hset μ0 {B | (vc (hardGraph B) : ℝ) ≤ 3*(N : ℝ)/F.a}
    have hc1 : 1 - 1/40 ≤ (μ0.toOuterMeasure
        {B | (vc (hardGraph B) : ℝ) ≤ 3*(N : ℝ)/F.a}).toReal := h0
    rw [hc0] at hc1
    have hle : ∑ B, (μ0 B).toReal * acc B ≤ ∑ B, ((1/3 + 1) * (μ0 B).toReal
        - (if B ∈ {B : NeighborLists N | (vc (hardGraph B) : ℝ) ≤ 3*(N : ℝ)/F.a}
            then (μ0 B).toReal else 0)) := by
      refine Finset.sum_le_sum (fun B _ => ?_)
      have hnn : 0 ≤ (μ0 B).toReal := ENNReal.toReal_nonneg
      split_ifs with h
      · nlinarith [mul_le_mul_of_nonneg_left (hlow B h) hnn]
      · nlinarith [mul_le_mul_of_nonneg_left (hacc1 B) hnn]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum] at hle
    rw [e]
    linarith
  have hA1 : 2/3 * (1 - 1/40) ≤ graphAcceptance F F.P₁ A mode p := by
    have e : graphAcceptance F F.P₁ A mode p = ∑ B, (μ1 B).toReal * acc B := rfl
    have hm0 := hset μ1 {B | (N : ℝ)/4 ≤ (mm (hardGraph B) : ℝ)}
    have hm1 : 1 - 1/40 ≤ (μ1.toOuterMeasure
        {B | (N : ℝ)/4 ≤ (mm (hardGraph B) : ℝ)}).toReal := h1
    rw [hm0] at hm1
    have hle : ∑ B, 2/3 * (if B ∈ {B : NeighborLists N | (N : ℝ)/4 ≤ (mm (hardGraph B) : ℝ)}
          then (μ1 B).toReal else 0) ≤ ∑ B, (μ1 B).toReal * acc B := by
      refine Finset.sum_le_sum (fun B _ => ?_)
      have hnn : 0 ≤ (μ1 B).toReal := ENNReal.toReal_nonneg
      split_ifs with h
      · nlinarith [mul_le_mul_of_nonneg_left (hhigh B h) hnn]
      · rw [mul_zero]; exact mul_nonneg hnn (hacc0 B)
    rw [← Finset.mul_sum] at hle
    rw [e]
    linarith
  unfold graphTestGap
  refine le_trans ?_ (le_abs_self _)
  linarith

end

end CoarseMatching.LowerBound.Dev.L41

namespace CoarseMatching.LowerBound

open Dev.L41 in
theorem chk_lemma_4_1 (F : (N : ℕ) → GraphParameters N) (hF : Admissible F) :
    Tendsto (fun N => coverProbability N (F N)) atTop (nhds 1) ∧
    Tendsto (fun N => matchingProbability N (F N)) atTop (nhds 1) ∧
    ∀ᶠ N in atTop, ∀ (p S : ℕ) (A : Estimator (N+N) S) (mode : Arrival),
      1 ≤ p → Correct A mode p (F N).c true →
        1/4 ≤ graphTestGap (F N) A mode p := by
  obtain ⟨hval, hlim⟩ := hF
  have hcov : Tendsto (fun N => coverProbability N (F N)) atTop (nhds 1) := by
    have hpos : ∀ᶠ N : ℕ in atTop, 0 < (F N).a/(N : ℝ) := by
      filter_upwards [hval, eventually_gt_atTop 0] with N hv hN
      have h24 := (valid_facts (F N) hv).1
      have : (0:ℝ) < N := by exact_mod_cast hN
      exact div_pos (by linarith) this
    have h1 : Tendsto (fun N : ℕ => (N : ℝ)/(F N).a) atTop atTop := by
      have h := (tendsto_nhdsWithin_iff.2 ⟨hlim, hpos⟩ :
        Tendsto (fun N : ℕ => (F N).a/(N : ℝ)) atTop (nhdsWithin 0 (Set.Ioi 0)))
      refine h.inv_tendsto_nhdsGT_zero.congr (fun N => ?_)
      simp [inv_div]
    have hneg : 1 - 2 * Real.log 2 < 0 := by
      have := Real.log_two_gt_d9
      linarith
    have h2 : Tendsto (fun N : ℕ => Real.exp (((N : ℝ)/(F N).a) * (1 - 2 * Real.log 2)))
        atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (h1.atTop_mul_const_of_neg hneg)
    have h3 := (tendsto_const_nhds (x := (1:ℝ))).sub h2
    rw [sub_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 tendsto_const_nhds ?_ ?_
    · filter_upwards [hval] with N hv
      unfold coverProbability
      rw [toReal_compl]
      have := cover_bad (F N) hv
      linarith
    · refine Eventually.of_forall (fun N => ?_)
      unfold coverProbability
      rw [toReal_compl]
      exact sub_le_self _ ENNReal.toReal_nonneg
  have hmat : Tendsto (fun N => matchingProbability N (F N)) atTop (nhds 1) := by
    have h2 : Tendsto (fun N : ℕ => (2/3 : ℝ)^N) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h3 := (tendsto_const_nhds (x := (1:ℝ))).sub h2
    rw [sub_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 tendsto_const_nhds ?_ ?_
    · filter_upwards [hval] with N hv
      unfold matchingProbability
      rw [toReal_compl]
      have := matching_bad (F N) hv
      linarith
    · refine Eventually.of_forall (fun N => ?_)
      unfold matchingProbability
      rw [toReal_compl]
      exact sub_le_self _ ENNReal.toReal_nonneg
  refine ⟨hcov, hmat, ?_⟩
  filter_upwards [hval, eventually_gt_atTop 0,
    hcov.eventually (eventually_ge_nhds (by norm_num : (1:ℝ) - 1/40 < 1)),
    hmat.eventually (eventually_ge_nhds (by norm_num : (1:ℝ) - 1/40 < 1))] with N hv hN h0 h1
  intro p S A mode hp hA
  exact gap_bound (F N) hv hN A mode p hp hA h0 h1

end CoarseMatching.LowerBound
end

theorem solution : type_of% @CoarseMatching.LowerBound.chk_lemma_4_1 := @CoarseMatching.LowerBound.chk_lemma_4_1
