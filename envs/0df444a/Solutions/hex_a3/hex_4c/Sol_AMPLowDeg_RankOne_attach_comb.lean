-- Prove2me | solution 1 for AMPLowDeg.RankOne.attach_comb
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:36.897241+00:00
-- url     : https://prove2.me/submissions/1af4def8-af27-4932-88ac-22c74fabeca2

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib
open MeasureTheory ProbabilityTheory
open Classical
namespace AMPLD_FG
open AMPLowDeg.RankOne

lemma mkEdge_self_pair {n : ℕ} (e : Edge n) : mkEdge e.1.1 e.1.2 = e := by
  unfold mkEdge; rw [dif_pos e.2]

lemma mkEdge_comm {n : ℕ} (v w : Fin n) : mkEdge v w = mkEdge w v := by
  unfold mkEdge
  by_cases h1 : v ≤ w <;> by_cases h2 : w ≤ v
  · have : v = w := le_antisymm h1 h2
    subst this; rfl
  · rw [dif_pos h1, dif_neg h2]
  · rw [dif_neg h1, dif_pos h2]
  · exact absurd (le_of_lt (lt_of_not_ge h1)) h2

lemma incid_mkEdge {n : ℕ} (v w i : Fin n) :
    incid (mkEdge v w) i = (if v = i then 1 else 0) + (if w = i then 1 else 0) := by
  unfold incid mkEdge
  by_cases h : v ≤ w
  · rw [dif_pos h]
  · rw [dif_neg h]; simp only; omega

lemma sum_incid {n : ℕ} (e : Edge n) : ∑ i, incid e i = 2 := by
  simp [incid, Finset.sum_add_distrib]

lemma deg_add {n : ℕ} (α β : Edge n → ℕ) (i : Fin n) : deg (α + β) i = deg α i + deg β i := by
  simp [deg, add_mul, Finset.sum_add_distrib]

lemma absIdx_add {n : ℕ} (α β : Edge n → ℕ) : absIdx (α + β) = absIdx α + absIdx β := by
  simp [absIdx, Finset.sum_add_distrib]

lemma deg_edgeIdx {n : ℕ} (v w i : Fin n) : deg (edgeIdx v w) i = incid (mkEdge v w) i := by
  unfold deg edgeIdx; simp [ite_mul]

lemma absIdx_edgeIdx {n : ℕ} (v w : Fin n) : absIdx (edgeIdx v w) = 1 := by
  unfold absIdx edgeIdx; simp

lemma deg_zero {n : ℕ} (i : Fin n) : deg (0 : Edge n → ℕ) i = 0 := by simp [deg]

lemma absIdx_zero {n : ℕ} : absIdx (0 : Edge n → ℕ) = 0 := by simp [absIdx]

lemma incid_pos_iff {n : ℕ} (e : Edge n) (i : Fin n) : 0 < incid e i ↔ (e.1.1 = i ∨ e.1.2 = i) := by
  unfold incid; split_ifs <;> simp_all

lemma mem_vertexSet_iff {n : ℕ} (α : Edge n → ℕ) (i : Fin n) : i ∈ vertexSet α ↔ 0 < deg α i := by
  unfold vertexSet deg
  rw [Finset.mem_filter, Finset.sum_pos_iff]
  simp only [Finset.mem_univ, true_and, ]
  constructor
  · rintro ⟨e, h1, h2⟩; exact ⟨e, Nat.mul_pos h1 ((incid_pos_iff e i).2 h2)⟩
  · rintro ⟨e, h⟩
    exact ⟨e, Nat.pos_of_mul_pos_right h, (incid_pos_iff e i).1 (Nat.pos_of_mul_pos_left h)⟩

lemma vertexSet_add {n : ℕ} (α β : Edge n → ℕ) : vertexSet (α + β) = vertexSet α ∪ vertexSet β := by
  ext i; simp only [Finset.mem_union, mem_vertexSet_iff, deg_add]; omega

lemma vertexSet_zero {n : ℕ} : vertexSet (0 : Edge n → ℕ) = ∅ := by
  ext i; simp [mem_vertexSet_iff, deg_zero]

lemma vertexSet_edgeIdx {n : ℕ} (v w : Fin n) : vertexSet (edgeIdx v w) = {v, w} := by
  ext i; rw [mem_vertexSet_iff, deg_edgeIdx, incid_mkEdge]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all <;> omega

lemma deg_sum {n : ℕ} (α : Edge n → ℕ) : ∑ i, deg α i = 2 * absIdx α := by
  unfold deg absIdx
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_incid, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma deg_sum_vertexSet {n : ℕ} (α : Edge n → ℕ) : ∑ i ∈ vertexSet α, deg α i = 2 * absIdx α := by
  rw [← deg_sum]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi; rw [mem_vertexSet_iff] at hi; omega

lemma adj_symm {n : ℕ} {α : Edge n → ℕ} {x y : Fin n} (h : adj α x y) : adj α y x := by
  obtain ⟨e, he, h⟩ := h; exact ⟨e, he, h.symm⟩

lemma adj_mem {n : ℕ} {α : Edge n → ℕ} {x y : Fin n} (h : adj α x y) : y ∈ vertexSet α := by
  obtain ⟨e, he, h⟩ := h
  unfold vertexSet; rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, e, he, ?_⟩
  rcases h with h | h
  · exact Or.inr h.2
  · exact Or.inl h.1

lemma rtg_mem {n : ℕ} {α : Edge n → ℕ} {x y : Fin n} (h : Relation.ReflTransGen (adj α) x y)
    (hx : x ∈ vertexSet α) : y ∈ vertexSet α := by
  induction h with
  | refl => exact hx
  | tail _ hbc _ => exact adj_mem hbc

lemma deg_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Edge n → ℕ) (i : Fin n) :
    deg (∑ x ∈ s, f x) i = ∑ x ∈ s, deg (f x) i := by
  unfold deg; simp only [Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm

lemma absIdx_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Edge n → ℕ) :
    absIdx (∑ x ∈ s, f x) = ∑ x ∈ s, absIdx (f x) := by
  unfold absIdx; simp only [Finset.sum_apply]; exact Finset.sum_comm

/-- The star forest: each `c ∈ Ch i` is joined to `i`. -/
noncomputable def starF {n : ℕ} (Ch : Fin n → Finset (Fin n)) : Edge n → ℕ :=
  ∑ i, ∑ c ∈ Ch i, edgeIdx c i

/-- The union of the children sets. -/
noncomputable def unionCh {n : ℕ} (Ch : Fin n → Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.biUnion Ch

def GoodCh {n : ℕ} (V0 : Finset (Fin n)) (Ch : Fin n → Finset (Fin n)) : Prop :=
  (∀ i, i ∉ V0 → Ch i = ∅) ∧ (∀ i, Disjoint (Ch i) V0) ∧ (∀ i j, i ≠ j → Disjoint (Ch i) (Ch j))

lemma mem_unionCh {n : ℕ} (Ch : Fin n → Finset (Fin n)) (x : Fin n) :
    x ∈ unionCh Ch ↔ ∃ i, x ∈ Ch i := by
  simp [unionCh]

lemma deg_starF {n : ℕ} (Ch : Fin n → Finset (Fin n)) (j : Fin n) :
    deg (starF Ch) j = (Finset.univ.filter (fun i => j ∈ Ch i)).card + (Ch j).card := by
  unfold starF
  rw [deg_finset_sum]
  simp_rw [deg_finset_sum, deg_edgeIdx, incid_mkEdge, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.card_filter]
    exact Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_ite_eq'])
  · simp [Finset.sum_ite_eq']

lemma absIdx_starF {n : ℕ} (Ch : Fin n → Finset (Fin n)) :
    absIdx (starF Ch) = ∑ i, (Ch i).card := by
  unfold starF; rw [absIdx_finset_sum]; simp_rw [absIdx_finset_sum, absIdx_edgeIdx]; simp

lemma filter_card_good {n : ℕ} {V0 : Finset (Fin n)} {Ch : Fin n → Finset (Fin n)} (h : GoodCh V0 Ch)
    (j : Fin n) : (Finset.univ.filter (fun i => j ∈ Ch i)).card = if j ∈ unionCh Ch then 1 else 0 := by
  split_ifs with hj
  · obtain ⟨i0, hi0⟩ := (mem_unionCh Ch j).1 hj
    rw [Finset.card_eq_one]; refine ⟨i0, ?_⟩
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi; by_contra hne
      exact Finset.disjoint_left.1 (h.2.2 i i0 hne) hi hi0
    · rintro rfl; exact hi0
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi; exact hj ((mem_unionCh Ch j).2 ⟨i, hi⟩)

lemma unionCh_disj {n : ℕ} {V0 : Finset (Fin n)} {Ch : Fin n → Finset (Fin n)} (h : GoodCh V0 Ch) :
    Disjoint (unionCh Ch) V0 := by
  rw [Finset.disjoint_left]; intro x hx hx0
  obtain ⟨i, hi⟩ := (mem_unionCh Ch x).1 hx
  exact Finset.disjoint_left.1 (h.2.1 i) hi hx0

lemma deg_starF_V0 {n : ℕ} {V0 : Finset (Fin n)} {Ch : Fin n → Finset (Fin n)} (h : GoodCh V0 Ch)
    (i : Fin n) (hi : i ∈ V0) : deg (starF Ch) i = (Ch i).card := by
  rw [deg_starF, filter_card_good h, if_neg (fun hu => Finset.disjoint_left.1 (unionCh_disj h) hu hi)]
  simp

lemma deg_starF_out {n : ℕ} {V0 : Finset (Fin n)} {Ch : Fin n → Finset (Fin n)} (h : GoodCh V0 Ch)
    (j : Fin n) (hj : j ∉ V0) : deg (starF Ch) j = if j ∈ unionCh Ch then 1 else 0 := by
  rw [deg_starF, filter_card_good h, h.1 j hj]; simp

lemma unionCh_sub {n : ℕ} {V0 : Finset (Fin n)} {Ch : Fin n → Finset (Fin n)} (h : GoodCh V0 Ch)
    (x : Fin n) (hx : x ∈ unionCh Ch) : x ∈ vertexSet (starF Ch) := by
  rw [mem_vertexSet_iff, deg_starF_out h x (fun hx0 => Finset.disjoint_left.1 (unionCh_disj h) hx hx0),
    if_pos hx]; omega

lemma card_unionCh {n : ℕ} {V0 : Finset (Fin n)} {Ch : Fin n → Finset (Fin n)} (h : GoodCh V0 Ch) :
    (unionCh Ch).card = ∑ i, (Ch i).card := by
  unfold unionCh
  rw [Finset.card_biUnion]
  intro i _ j _ hij; exact h.2.2 i j hij

lemma attached_insert {n : ℕ} {U : Finset (Fin n)} {G : Edge n → ℕ} (h : Attached U G) (v : Fin n)
    (hv : v ∉ vertexSet G) : Attached (insert v U) G := by
  revert hv
  induction h with
  | zero => intro _; exact Attached.zero
  | @step F v' w' hF hw hv'U hv'F ih =>
    intro hv
    rw [vertexSet_add, vertexSet_edgeIdx] at hv
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    refine Attached.step v' w' (ih hv.1) ?_ ?_ hv'F
    · rcases hw with hw | hw
      · exact Or.inl (Finset.mem_insert_of_mem hw)
      · exact Or.inr hw
    · rw [Finset.mem_insert, not_or]; exact ⟨fun h => hv.2.1 h.symm, hv'U⟩

lemma attached_empty {n : ℕ} {G : Edge n → ℕ} (h : Attached ∅ G) : G = 0 := by
  induction h with
  | zero => rfl
  | @step F v w hF hw hv0 hvF ih =>
    subst ih
    rw [vertexSet_zero] at hw; simp at hw

lemma decomp {n : ℕ} (V0 : Finset (Fin n)) (F : Edge n → ℕ) (hF : Attached V0 F) :
    ∃ (Ch : Fin n → Finset (Fin n)) (G : Edge n → ℕ), GoodCh V0 Ch ∧ Attached (unionCh Ch) G ∧
      Disjoint (vertexSet G) V0 ∧ F = starF Ch + G := by
  induction hF with
  | zero =>
    refine ⟨fun _ => ∅, 0, ⟨fun _ _ => rfl, fun _ => Finset.disjoint_empty_left _,
      fun _ _ _ => Finset.disjoint_empty_left _⟩, Attached.zero, by rw [vertexSet_zero]; simp, ?_⟩
    simp [starF]
  | @step F v w hF hw hv0 hvF ih =>
    obtain ⟨Ch, G, hgood, hA, hdisj, hFeq⟩ := ih
    have hVF : vertexSet F = vertexSet (starF Ch) ∪ vertexSet G := by rw [hFeq, vertexSet_add]
    have hvU : v ∉ unionCh Ch := fun h => hvF (hVF ▸ Finset.mem_union_left _ (unionCh_sub hgood v h))
    have hvG : v ∉ vertexSet G := fun h => hvF (hVF ▸ Finset.mem_union_right _ h)
    by_cases hw0 : w ∈ V0
    · have hvCh : ∀ j, v ∉ Ch j := fun j h => hvU ((mem_unionCh Ch v).2 ⟨j, h⟩)
      refine ⟨Function.update Ch w (insert v (Ch w)), G, ⟨?_, ?_, ?_⟩, ?_, hdisj, ?_⟩
      · intro i hi
        have : i ≠ w := fun h => hi (h ▸ hw0)
        rw [Function.update_of_ne this]; exact hgood.1 i hi
      · intro i
        by_cases hi : i = w
        · subst hi; rw [Function.update_self, Finset.disjoint_insert_left]
          exact ⟨hv0, hgood.2.1 i⟩
        · rw [Function.update_of_ne hi]; exact hgood.2.1 i
      · intro i j hij
        by_cases hi : i = w
        · subst hi; rw [Function.update_self, Function.update_of_ne (Ne.symm hij),
            Finset.disjoint_insert_left]
          exact ⟨hvCh j, hgood.2.2 i j hij⟩
        · rw [Function.update_of_ne hi]
          by_cases hj : j = w
          · subst hj; rw [Function.update_self, Finset.disjoint_insert_right]
            exact ⟨hvCh i, hgood.2.2 i j hij⟩
          · rw [Function.update_of_ne hj]; exact hgood.2.2 i j hij
      · have : unionCh (Function.update Ch w (insert v (Ch w))) = insert v (unionCh Ch) := by
          ext x; simp only [mem_unionCh, Finset.mem_insert]
          constructor
          · rintro ⟨i, hi⟩
            by_cases h : i = w
            · subst h; rw [Function.update_self, Finset.mem_insert] at hi
              rcases hi with hi | hi
              · exact Or.inl hi
              · exact Or.inr ⟨i, hi⟩
            · rw [Function.update_of_ne h] at hi; exact Or.inr ⟨i, hi⟩
          · rintro (hx | ⟨i, hi⟩)
            · refine ⟨w, ?_⟩; rw [Function.update_self, hx]; exact Finset.mem_insert_self _ _
            · by_cases h : i = w
              · subst h; refine ⟨i, ?_⟩; rw [Function.update_self]; exact Finset.mem_insert_of_mem hi
              · exact ⟨i, by rw [Function.update_of_ne h]; exact hi⟩
        rw [this]; exact attached_insert hA v hvG
      · have hstar : starF (Function.update Ch w (insert v (Ch w))) = starF Ch + edgeIdx v w := by
          unfold starF
          have : ∀ i, ∑ c ∈ Function.update Ch w (insert v (Ch w)) i, edgeIdx c i =
              ∑ c ∈ Ch i, edgeIdx c i + (if i = w then edgeIdx v w else 0) := by
            intro i
            by_cases h : i = w
            · subst h; rw [Function.update_self, Finset.sum_insert (hvCh i), if_pos rfl, add_comm]
            · rw [Function.update_of_ne h, if_neg h, add_zero]
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [hstar, hFeq, add_right_comm]
    · have hwUG : w ∈ unionCh Ch ∨ w ∈ vertexSet G := by
        rcases hw with hw | hw
        · exact absurd hw hw0
        · rw [hVF, Finset.mem_union] at hw
          rcases hw with hw | hw
          · left
            rw [mem_vertexSet_iff, deg_starF_out hgood w hw0] at hw
            by_contra h; rw [if_neg h] at hw; omega
          · exact Or.inr hw
      refine ⟨Ch, G + edgeIdx v w, hgood, Attached.step v w hA hwUG hvU hvG, ?_, ?_⟩
      · rw [vertexSet_add, vertexSet_edgeIdx, Finset.disjoint_union_left]
        refine ⟨hdisj, ?_⟩
        rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
        exact ⟨hv0, hw0⟩
      · rw [hFeq, add_assoc]
/-- The summand of the forest count. -/
noncomputable def fT (n : ℕ) (a : ℕ → ℝ) (V0 : Finset (Fin n)) (c : (Fin n → ℕ) → ℝ)
    (F : Edge n → ℕ) : ℝ :=
  c (fun i => if i ∈ V0 then deg F i else 0) * (∏ j ∈ vertexSet F \ V0, a (deg F j - 1)) /
    (n : ℝ) ^ absIdx F

/-- The summand of the inner forest count (after removing the first generation). -/
noncomputable def iT (n : ℕ) (a : ℕ → ℝ) (U : Finset (Fin n)) (G : Edge n → ℕ) : ℝ :=
  (∏ j ∈ U, a (deg G j)) * (∏ j ∈ vertexSet G \ U, a (deg G j - 1)) / (n : ℝ) ^ absIdx G

noncomputable def rT (n : ℕ) (s : ℝ) (c : (Fin n → ℕ) → ℝ) (k : Fin n → ℕ) : ℝ :=
  c k * s ^ (∑ i, k i) / (∏ i, ((k i).factorial : ℝ))

noncomputable def KS (n D : ℕ) (V0 : Finset (Fin n)) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun i : Fin n => if i ∈ V0 then Finset.range (D + 1) else {0})

lemma fT_nonneg (n : ℕ) (a : ℕ → ℝ) (ha0 : ∀ k, 0 ≤ a k) (V0 : Finset (Fin n))
    (c : (Fin n → ℕ) → ℝ) (hc : ∀ k, 0 ≤ c k) (F : Edge n → ℕ) : 0 ≤ fT n a V0 c F := by
  unfold fT
  exact div_nonneg (mul_nonneg (hc _) (Finset.prod_nonneg fun j _ => ha0 _))
    (pow_nonneg (Nat.cast_nonneg _) _)

lemma iT_nonneg (n : ℕ) (a : ℕ → ℝ) (ha0 : ∀ k, 0 ≤ a k) (U : Finset (Fin n)) (G : Edge n → ℕ) :
    0 ≤ iT n a U G := by
  unfold iT
  exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ => ha0 _)
    (Finset.prod_nonneg fun j _ => ha0 _)) (pow_nonneg (Nat.cast_nonneg _) _)

lemma iT_eq_fT (n : ℕ) (a : ℕ → ℝ) (U : Finset (Fin n)) (G : Edge n → ℕ) :
    iT n a U G = fT n a U (fun k => ∏ j ∈ U, a (k j)) G := by
  unfold iT fT
  congr 2
  exact Finset.prod_congr rfl (fun j hj => by simp [hj])

lemma formula {n : ℕ} (hn : 0 < n) (a : ℕ → ℝ) (V0 : Finset (Fin n)) (c : (Fin n → ℕ) → ℝ)
    (Ch : Fin n → Finset (Fin n)) (G : Edge n → ℕ) (hgood : GoodCh V0 Ch)
    (hdisj : Disjoint (vertexSet G) V0) :
    fT n a V0 c (starF Ch + G) =
      c (fun i => (Ch i).card) / (n : ℝ) ^ (∑ i, (Ch i).card) * iT n a (unionCh Ch) G := by
  have hk : (fun i => if i ∈ V0 then deg (starF Ch + G) i else 0) = fun i => (Ch i).card := by
    funext i
    by_cases hi : i ∈ V0
    · rw [if_pos hi, deg_add, deg_starF_V0 hgood i hi]
      have : i ∉ vertexSet G := fun h => Finset.disjoint_left.1 hdisj h hi
      rw [mem_vertexSet_iff] at this; omega
    · rw [if_neg hi, hgood.1 i hi]; rfl
  have hset : vertexSet (starF Ch + G) \ V0 = unionCh Ch ∪ (vertexSet G \ unionCh Ch) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, vertexSet_add]
    constructor
    · rintro ⟨hx | hx, hx0⟩
      · left
        rw [mem_vertexSet_iff, deg_starF_out hgood x hx0] at hx
        by_contra h; rw [if_neg h] at hx; omega
      · by_cases h : x ∈ unionCh Ch
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
    · rintro (hx | ⟨hx, -⟩)
      · exact ⟨Or.inl (unionCh_sub hgood x hx),
          fun h => Finset.disjoint_left.1 (unionCh_disj hgood) hx h⟩
      · exact ⟨Or.inr hx, fun h => Finset.disjoint_left.1 hdisj hx h⟩
  have hprod : ∏ j ∈ vertexSet (starF Ch + G) \ V0, a (deg (starF Ch + G) j - 1) =
      (∏ j ∈ unionCh Ch, a (deg G j)) * ∏ j ∈ vertexSet G \ unionCh Ch, a (deg G j - 1) := by
    rw [hset, Finset.prod_union Finset.disjoint_sdiff]
    congr 1
    · refine Finset.prod_congr rfl (fun j hj => ?_)
      have hj0 : j ∉ V0 := fun h => Finset.disjoint_left.1 (unionCh_disj hgood) hj h
      rw [deg_add, deg_starF_out hgood j hj0, if_pos hj]; congr 1; omega
    · refine Finset.prod_congr rfl (fun j hj => ?_)
      obtain ⟨hjG, hjU⟩ := Finset.mem_sdiff.1 hj
      have hj0 : j ∉ V0 := fun h => Finset.disjoint_left.1 hdisj hjG h
      rw [deg_add, deg_starF_out hgood j hj0, if_neg hjU, zero_add]
  have habs : absIdx (starF Ch + G) = (∑ i, (Ch i).card) + absIdx G := by
    rw [absIdx_add, absIdx_starF]
  unfold fT iT
  rw [hk, hprod, habs, pow_add]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

lemma prod_form {n : ℕ} (s : ℝ) (a : ℕ → ℝ) (U : Finset (Fin n)) (k : Fin n → ℕ) :
    (∏ j ∈ U, a (k j)) * s ^ (∑ i, k i) / (∏ i, ((k i).factorial : ℝ)) =
      ∏ i, ((if i ∈ U then a (k i) else 1) * s ^ (k i) / ((k i).factorial : ℝ)) := by
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pow_eq_pow_sum]

lemma inner_bound (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 ≤ s) (a : ℕ → ℝ) (ha0 : ∀ k, 0 ≤ a k)
    (ha : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), a k * s ^ k / (k.factorial : ℝ) ≤ s)
    (D : ℕ) (U V0 : Finset (Fin n)) (hUD : U.card ≤ D)
    (IH : 0 < U.card → ∀ c : (Fin n → ℕ) → ℝ, (∀ k, 0 ≤ c k) →
      ∑ G ∈ (multiIdx n (D - U.card)).filter (fun G => Attached U G), fT n a U c G ≤
        ∑ k ∈ KS n (D - U.card) U, rT n s c k) :
    ∑ G ∈ (multiIdx n D).filter (fun G => Attached U G ∧ Disjoint (vertexSet G) V0 ∧
      absIdx G + U.card ≤ D), iT n a U G ≤ s ^ U.card := by
  rcases Nat.eq_zero_or_pos U.card with h0 | hpos
  · have hU : U = ∅ := Finset.card_eq_zero.1 h0
    subst hU
    calc _ ≤ ∑ G ∈ ({0} : Finset (Edge n → ℕ)), iT n a ∅ G := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro G hG
            rw [Finset.mem_filter] at hG
            rw [attached_empty hG.2.1]; exact Finset.mem_singleton_self _
          · intro G _ _; exact iT_nonneg n a ha0 _ G
      _ = s ^ (∅ : Finset (Fin n)).card := by
          simp [iT, vertexSet_zero, absIdx_zero]
  · have hc' : ∀ k : Fin n → ℕ, 0 ≤ ∏ j ∈ U, a (k j) := fun k => Finset.prod_nonneg fun j _ => ha0 _
    calc _ ≤ ∑ G ∈ (multiIdx n (D - U.card)).filter (fun G => Attached U G), iT n a U G := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro G hG
            simp only [Finset.mem_filter, multiIdx, Fintype.mem_piFinset, Finset.mem_range] at hG ⊢
            refine ⟨⟨fun e => ?_, by omega⟩, hG.2.1⟩
            have : G e ≤ absIdx G := by
              unfold absIdx
              exact Finset.single_le_sum (f := G) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
            omega
          · intro G _ _; exact iT_nonneg n a ha0 _ G
      _ = ∑ G ∈ (multiIdx n (D - U.card)).filter (fun G => Attached U G),
            fT n a U (fun k => ∏ j ∈ U, a (k j)) G :=
          Finset.sum_congr rfl (fun G _ => iT_eq_fT n a U G)
      _ ≤ ∑ k ∈ KS n (D - U.card) U, rT n s (fun k => ∏ j ∈ U, a (k j)) k := IH hpos _ hc'
      _ = ∏ i, ∑ t ∈ (if i ∈ U then Finset.range (D - U.card + 1) else {0}),
            ((if i ∈ U then a t else 1) * s ^ t / (t.factorial : ℝ)) := by
          rw [Finset.prod_univ_sum]
          unfold KS rT
          exact Finset.sum_congr rfl (fun k _ => prod_form s a U k)
      _ ≤ ∏ i : Fin n, (if i ∈ U then s else 1) := by
          apply Finset.prod_le_prod
          · intro i _
            apply Finset.sum_nonneg; intro t _
            apply div_nonneg _ (Nat.cast_nonneg _)
            apply mul_nonneg _ (pow_nonneg hs _)
            split_ifs
            · exact ha0 t
            · exact zero_le_one
          · intro i _
            by_cases hi : i ∈ U
            · simp only [if_pos hi]; exact ha _
            · simp [hi]
      _ = s ^ U.card := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma counting (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 ≤ s) (D : ℕ) (V0 : Finset (Fin n))
    (c : (Fin n → ℕ) → ℝ) (hc : ∀ k, 0 ≤ c k) :
    ∑ Ch ∈ Finset.univ.filter (fun Ch : Fin n → Finset (Fin n) => GoodCh V0 Ch ∧ ∑ i, (Ch i).card ≤ D),
      c (fun i => (Ch i).card) / (n : ℝ) ^ (∑ i, (Ch i).card) * s ^ (∑ i, (Ch i).card) ≤
    ∑ k ∈ KS n D V0, rT n s c k := by
  have hmaps : ∀ Ch ∈ Finset.univ.filter
      (fun Ch : Fin n → Finset (Fin n) => GoodCh V0 Ch ∧ ∑ i, (Ch i).card ≤ D),
      (fun i => (Ch i).card) ∈ KS n D V0 := by
    intro Ch hCh
    rw [Finset.mem_filter] at hCh
    unfold KS; rw [Fintype.mem_piFinset]; intro i
    by_cases hi : i ∈ V0
    · rw [if_pos hi, Finset.mem_range]
      have := Finset.single_le_sum (f := fun i => (Ch i).card) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    · rw [if_neg hi, hCh.2.1.1 i hi]; simp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro k _
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  calc _ = ∑ Ch ∈ (Finset.univ.filter (fun Ch : Fin n → Finset (Fin n) =>
          GoodCh V0 Ch ∧ ∑ i, (Ch i).card ≤ D)).filter (fun Ch => (fun i => (Ch i).card) = k),
          c k / (n : ℝ) ^ (∑ i, k i) * s ^ (∑ i, k i) := by
        apply Finset.sum_congr rfl
        intro Ch hCh
        rw [(Finset.mem_filter.1 hCh).2]
    _ = ((Finset.univ.filter (fun Ch : Fin n → Finset (Fin n) =>
          GoodCh V0 Ch ∧ ∑ i, (Ch i).card ≤ D)).filter (fun Ch => (fun i => (Ch i).card) = k)).card *
          (c k / (n : ℝ) ^ (∑ i, k i) * s ^ (∑ i, k i)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∏ i, ((n : ℝ) ^ (k i) / ((k i).factorial : ℝ))) *
          (c k / (n : ℝ) ^ (∑ i, k i) * s ^ (∑ i, k i)) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (div_nonneg (hc k) (pow_nonneg hnr.le _))
          (pow_nonneg hs _))
        calc (_ : ℝ) ≤ ((Fintype.piFinset (fun i : Fin n =>
                (Finset.univ : Finset (Fin n)).powersetCard (k i))).card : ℝ) := by
              apply Nat.cast_le.2
              apply Finset.card_le_card
              intro Ch hCh
              have hk := (Finset.mem_filter.1 hCh).2
              rw [Fintype.mem_piFinset]; intro i
              rw [Finset.mem_powersetCard]
              exact ⟨Finset.subset_univ _, by rw [← hk]⟩
          _ = ∏ i, ((n.choose (k i) : ℕ) : ℝ) := by
              rw [Fintype.card_piFinset]; push_cast
              simp [Finset.card_powersetCard]
          _ ≤ _ := by
              apply Finset.prod_le_prod
              · intro i _; exact Nat.cast_nonneg _
              · intro i _; exact Nat.choose_le_pow_div (k i) n
    _ = rT n s c k := by
        unfold rT
        rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
        have h1 : (n : ℝ) ^ (∑ i, k i) ≠ 0 := pow_ne_zero _ hnr.ne'
        have h2 : (∏ i, ((k i).factorial : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 (fun i _ => by exact_mod_cast (Nat.factorial_pos _).ne')
        field_simp
lemma main_bound (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 ≤ s) (a : ℕ → ℝ) (ha0 : ∀ k, 0 ≤ a k)
    (ha : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), a k * s ^ k / (k.factorial : ℝ) ≤ s) (D : ℕ) :
    ∀ (V0 : Finset (Fin n)) (c : (Fin n → ℕ) → ℝ), (∀ k, 0 ≤ c k) →
      ∑ F ∈ (multiIdx n D).filter (fun F => Attached V0 F), fT n a V0 c F ≤
        ∑ k ∈ KS n D V0, rT n s c k := by
  induction D using Nat.strong_induction_on with
  | _ D IH =>
  intro V0 c hc
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨ChSet, hChSet⟩ : ∃ X : Finset (Fin n → Finset (Fin n)), X = Finset.univ.filter
      (fun Ch : Fin n → Finset (Fin n) => GoodCh V0 Ch ∧ ∑ i, (Ch i).card ≤ D) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Finset ((Fin n → Finset (Fin n)) × (Edge n → ℕ)),
      P = (ChSet ×ˢ multiIdx n D).filter (fun p => Attached (unionCh p.1) p.2 ∧
        Disjoint (vertexSet p.2) V0 ∧ absIdx p.2 + (unionCh p.1).card ≤ D) := ⟨_, rfl⟩
  have hsub : (multiIdx n D).filter (fun F => Attached V0 F) ⊆
      P.image (fun p => starF p.1 + p.2) := by
    intro F hF
    rw [Finset.mem_filter] at hF
    obtain ⟨Ch, G, hgood, hA, hdisj, hFeq⟩ := decomp V0 F hF.2
    have habs : absIdx F = (∑ i, (Ch i).card) + absIdx G := by
      rw [hFeq, absIdx_add, absIdx_starF]
    have hF1 := hF.1
    simp only [multiIdx, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hF1
    rw [Finset.mem_image]
    refine ⟨(Ch, G), ?_, hFeq.symm⟩
    rw [hP, Finset.mem_filter, Finset.mem_product, hChSet, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, multiIdx, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range]
    rw [card_unionCh hgood]
    refine ⟨⟨⟨hgood, by omega⟩, fun e => ?_, by omega⟩, hA, hdisj, by omega⟩
    have := hF1.1 e
    rw [hFeq, Pi.add_apply] at this; omega
  have hfn : ∀ F, 0 ≤ fT n a V0 c F := fT_nonneg n a ha0 V0 c hc
  calc ∑ F ∈ (multiIdx n D).filter (fun F => Attached V0 F), fT n a V0 c F
      ≤ ∑ F ∈ P.image (fun p => starF p.1 + p.2), fT n a V0 c F :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun F _ _ => hfn F)
    _ ≤ ∑ p ∈ P, fT n a V0 c (starF p.1 + p.2) :=
        Finset.sum_image_le_of_nonneg (fun F _ => hfn F)
    _ = ∑ p ∈ P, c (fun i => (p.1 i).card) / (n : ℝ) ^ (∑ i, (p.1 i).card) *
          iT n a (unionCh p.1) p.2 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [hP, Finset.mem_filter, Finset.mem_product, hChSet, Finset.mem_filter] at hp
        exact formula hn a V0 c p.1 p.2 hp.1.1.2.1 hp.2.2.1
    _ = ∑ Ch ∈ ChSet, c (fun i => (Ch i).card) / (n : ℝ) ^ (∑ i, (Ch i).card) *
          ∑ G ∈ (multiIdx n D).filter (fun G => Attached (unionCh Ch) G ∧
            Disjoint (vertexSet G) V0 ∧ absIdx G + (unionCh Ch).card ≤ D),
            iT n a (unionCh Ch) G := by
        rw [hP, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl (fun Ch _ => ?_)
        rw [Finset.mul_sum, Finset.sum_filter]
    _ ≤ ∑ Ch ∈ ChSet, c (fun i => (Ch i).card) / (n : ℝ) ^ (∑ i, (Ch i).card) *
          s ^ (∑ i, (Ch i).card) := by
        apply Finset.sum_le_sum
        intro Ch hCh
        rw [hChSet, Finset.mem_filter] at hCh
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (hc _) (pow_nonneg hnr.le _))
        rw [← card_unionCh hCh.2.1]
        apply inner_bound n hn s hs a ha0 ha D (unionCh Ch) V0
          (by rw [card_unionCh hCh.2.1]; exact hCh.2.2)
        intro hpos c' hc'
        have h1 := card_unionCh hCh.2.1
        have h2 := hCh.2.2
        exact IH (D - (unionCh Ch).card) (by omega) (unionCh Ch) c' hc'
    _ ≤ ∑ k ∈ KS n D V0, rT n s c k := by
        rw [hChSet]; exact counting n hn s hs D V0 c hc

end AMPLD_FG

open AMPLowDeg.RankOne AMPLD_FG

theorem solution (n D : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 ≤ s) (a : ℕ → ℝ) (ha0 : ∀ k, 0 ≤ a k)
    (ha : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), a k * s ^ k / (k.factorial : ℝ) ≤ s)
    (V0 : Finset (Fin n)) (c : (Fin n → ℕ) → ℝ) (hc : ∀ k, 0 ≤ c k) :
    ∑ F ∈ (multiIdx n D).filter (fun F => Attached V0 F),
        c (fun i => if i ∈ V0 then deg F i else 0) *
          (∏ j ∈ vertexSet F \ V0, a (deg F j - 1)) / (n : ℝ) ^ absIdx F ≤
      ∑ k ∈ Fintype.piFinset (fun i : Fin n => if i ∈ V0 then Finset.range (D + 1) else {0}),
        c k * s ^ (∑ i, k i) / (∏ i, ((k i).factorial : ℝ)) :=
  main_bound n hn s hs a ha0 ha D V0 c hc
