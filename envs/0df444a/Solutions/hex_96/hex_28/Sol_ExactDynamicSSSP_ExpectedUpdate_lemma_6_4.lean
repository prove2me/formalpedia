-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.lemma_6_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:02:06.812822+00:00
-- url     : https://prove2.me/submissions/a5cdaadd-d1a2-4fe2-af34-2c5023127377

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel
import Definitions.hex_38.hex_ca.Def_ExactDynamicSSSP_ExpectedUpdate_Graph
import Definitions.hex_9f.hex_e5.Def_ExactDynamicSSSP_ExpectedUpdate_Algorithm
import Theorems.hex_43.hex_45.Thm_ExactDynamicSSSP_ExpectedUpdate_reachable_inv
import Theorems.hex_1d.hex_ad.Thm_ExactDynamicSSSP_ExpectedUpdate_hop_measurable

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.GEN
open ExactDynamicSSSP.ExpectedUpdate

instance unifIco_finite (C : ℝ) : IsFiniteMeasure (unifIco C) := by
  unfold unifIco; infer_instance

theorem pi_unifIco_eq {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 < C) :
    Measure.pi (fun _ : ι => unifIco C) =
      ((volume (Set.Ico (0:ℝ) C))⁻¹ ^ Fintype.card ι) •
        (volume : Measure (ι → ℝ)).restrict (Set.univ.pi fun _ => Set.Ico (0:ℝ) C) := by
  refine Measure.pi_eq (μ := fun _ : ι => unifIco C) fun s hs => ?_
  rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib,
    volume_pi_pi, smul_eq_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [unifIco, cond_apply measurableSet_Ico, Set.inter_comm]

theorem pi_unifIco_ac {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 < C) :
    Measure.pi (fun _ : ι => unifIco C) ≪ (volume : Measure (ι → ℝ)) := by
  rw [pi_unifIco_eq hC]
  exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _

theorem ae_pi_unifIco_nonneg {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 < C) :
    ∀ᵐ w ∂(Measure.pi (fun _ : ι => unifIco C)), ∀ i, 0 ≤ w i := by
  rw [pi_unifIco_eq hC]
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)] with w hw i
  exact (hw i (Set.mem_univ _)).1

theorem hyperplane_null {ι : Type*} [Fintype ι] [DecidableEq ι] {C : ℝ} (hC : 0 < C)
    (A B : Finset ι) (hAB : A ≠ B) :
    Measure.pi (fun _ : ι => unifIco C) {w | ∑ i ∈ A, w i = ∑ i ∈ B, w i} = 0 := by
  let L : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i ∈ A, LinearMap.proj i - ∑ i ∈ B, LinearMap.proj i
  have hL : ∀ w, L w = ∑ i ∈ A, w i - ∑ i ∈ B, w i := by
    intro w; simp [L]
  have hset : {w : ι → ℝ | ∑ i ∈ A, w i = ∑ i ∈ B, w i} = (LinearMap.ker L : Set (ι → ℝ)) := by
    ext w; simp [hL, sub_eq_zero]
  rw [hset]
  apply pi_unifIco_ac hC
  apply Measure.addHaar_submodule
  intro htop
  obtain ⟨i, hi⟩ : ∃ i, (i ∈ A ∧ i ∉ B) ∨ (i ∈ B ∧ i ∉ A) := by
    by_contra h
    push Not at h
    apply hAB; ext i
    constructor
    · intro hA; exact (h i).1 hA
    · intro hB; exact (h i).2 hB
  have hmem : (Pi.single i 1 : ι → ℝ) ∈ LinearMap.ker L := by rw [htop]; trivial
  rw [LinearMap.mem_ker, hL] at hmem
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Finset.sum_pi_single' i (1:ℝ) A, Finset.sum_pi_single' i (1:ℝ) B] at hmem
    simp [h1, h2] at hmem
  · rw [Finset.sum_pi_single' i (1:ℝ) A, Finset.sum_pi_single' i (1:ℝ) B] at hmem
    simp [h1, h2] at hmem

/-- Generic weight vectors: nonnegative, and distinct arc sets have distinct total weights. -/
def GoodW {n : ℕ} (w : Fin n × Fin n → ℝ) : Prop :=
  (∀ e, 0 ≤ w e) ∧ ∀ A B : Finset (Fin n × Fin n), A ≠ B → ∑ e ∈ A, w e ≠ ∑ e ∈ B, w e

theorem ae_goodW {n : ℕ} {C : ℝ} (hC : 0 < C) :
    ∀ᵐ w ∂(Measure.pi (fun _ : Fin n × Fin n => unifIco C)), GoodW w := by
  refine (ae_pi_unifIco_nonneg hC).and ?_
  rw [ae_all_iff]; intro A
  rw [ae_all_iff]; intro B
  by_cases hAB : A = B
  · exact Filter.Eventually.of_forall fun _ h => absurd hAB h
  · rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) (hyperplane_null hC A B hAB)
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hw ⊢
    obtain ⟨_, h⟩ := hw; exact h

theorem ae_gnm_goodW {n : ℕ} {C : ℝ} (hC : 0 < C) (j : ℕ) :
    ∀ᵐ g ∂(gnm n C j), GoodW g.2 := by
  have h := ae_goodW (n := n) hC
  rw [ae_iff] at h ⊢
  unfold gnm
  refine measure_mono_null (t := Set.univ ×ˢ {w | ¬ GoodW w}) (fun g hg => ⟨trivial, hg⟩) ?_
  rw [Measure.prod_prod, h, mul_zero]

end ExactDynamicSSSP.ExpectedUpdate.GEN


open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.GENW

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem adj_iff_ewt_ne_top (G : WDigraph n) (x y : Fin n) : G.Adj x y ↔ G.ewt x y ≠ ⊤ := by
  unfold WDigraph.Adj WDigraph.ewt
  rcases h : G.wt x y with _ | w
  · simp only [Option.isSome_none, Bool.false_eq_true, ne_eq, not_true_eq_false]
  · simp only [Option.isSome_some, ne_eq, true_iff]; exact ENNReal.coe_ne_top

theorem ewt_of_wt (G : WDigraph n) {x y : Fin n} {w : ℝ≥0} (h : G.wt x y = some w) :
    G.ewt x y = (w : ℝ≥0∞) := by
  unfold WDigraph.ewt; rw [h]

theorem adj_of_wt (G : WDigraph n) {x y : Fin n} {w : ℝ≥0} (h : G.wt x y = some w) :
    G.Adj x y := by
  unfold WDigraph.Adj; rw [h]; rfl

theorem walkWeight_cons_cons (G : WDigraph n) (x y : Fin n) (l : List (Fin n)) :
    G.walkWeight (x :: y :: l) = G.ewt x y + G.walkWeight (y :: l) := rfl

theorem isWalkFrom_singleton (G : WDigraph n) (a b c : Fin n) :
    G.IsWalkFrom a b [c] ↔ a = c ∧ b = c := by
  simp only [WDigraph.IsWalkFrom, WDigraph.IsWalk, List.head?_cons, List.getLast?_singleton,
    Option.some.injEq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨by simp, List.isChain_singleton _⟩, h1.symm, h2.symm⟩

theorem isWalkFrom_cons_cons (G : WDigraph n) (a b c d : Fin n) (l : List (Fin n)) :
    G.IsWalkFrom a b (c :: d :: l) ↔ a = c ∧ G.Adj c d ∧ G.IsWalkFrom d b (d :: l) := by
  simp only [WDigraph.IsWalkFrom, WDigraph.IsWalk, List.head?_cons, List.getLast?_cons_cons,
    Option.some.injEq, List.isChain_cons_cons, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h3.symm, h1, h2, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h2, h3⟩, h1.symm, h4⟩

theorem walk_ne_nil {G : WDigraph n} {a b : Fin n} {l : List (Fin n)}
    (h : G.IsWalkFrom a b l) : l ≠ [] := h.1.1

theorem walk_eq_cons {G : WDigraph n} {a b : Fin n} {l : List (Fin n)}
    (h : G.IsWalkFrom a b l) : ∃ t, l = a :: t := by
  cases l with
  | nil => exact absurd rfl (walk_ne_nil h)
  | cons c t =>
    have : c = a := by simpa using h.2.1
    exact ⟨t, by rw [this]⟩

theorem dist_le (G : WDigraph n) {a b : Fin n} {l : List (Fin n)} (h : G.IsWalkFrom a b l) :
    G.dist a b ≤ G.walkWeight l :=
  iInf₂_le l h

theorem walkWeight_le_cons (G : WDigraph n) (a : Fin n) (m : List (Fin n)) :
    G.walkWeight m ≤ G.walkWeight (a :: m) := by
  cases m with
  | nil => simp [WDigraph.walkWeight]
  | cons b m => rw [walkWeight_cons_cons]; exact le_add_self

theorem walkWeight_le_append (G : WDigraph n) (p q : List (Fin n)) :
    G.walkWeight q ≤ G.walkWeight (p ++ q) := by
  induction p with
  | nil => simp
  | cons a p ih => exact ih.trans (walkWeight_le_cons G a (p ++ q))

/-- Suffix of a walk starting at an occurrence of `c`. -/
theorem isWalkFrom_suffix (G : WDigraph n) {a b c : Fin n} (q : List (Fin n)) :
    ∀ (p : List (Fin n)), G.IsWalkFrom a b (p ++ c :: q) → G.IsWalkFrom c b (c :: q) := by
  intro p
  induction p generalizing a with
  | nil => intro h; exact ⟨h.1, rfl, h.2.2⟩
  | cons d p ih =>
    intro h
    cases p with
    | nil => exact ((isWalkFrom_cons_cons G a b d c q).1 h).2.2
    | cons e p =>
      have h' := ((isWalkFrom_cons_cons G a b d e (p ++ c :: q)).1 h).2.2
      exact ih h'

/-- Appending an arc at the end of a walk. -/
theorem isWalkFrom_append_single (G : WDigraph n) {b c : Fin n} (hbc : G.Adj b c) :
    ∀ (l : List (Fin n)) (a : Fin n), G.IsWalkFrom a b l →
      G.IsWalkFrom a c (l ++ [c]) ∧ G.walkWeight (l ++ [c]) = G.walkWeight l + G.ewt b c := by
  intro l
  induction l with
  | nil => intro a h; exact absurd rfl (walk_ne_nil h)
  | cons d l ih =>
    intro a h
    cases l with
    | nil =>
      obtain ⟨h1, h2⟩ := (isWalkFrom_singleton G a b d).1 h
      subst h1 h2
      exact ⟨(isWalkFrom_cons_cons G _ _ _ _ []).2 ⟨rfl, hbc, (isWalkFrom_singleton G _ _ _).2 ⟨rfl, rfl⟩⟩,
        by simp [WDigraph.walkWeight]⟩
    | cons e l =>
      obtain ⟨rfl, hde, hw⟩ := (isWalkFrom_cons_cons G a b d e l).1 h
      obtain ⟨h1, h2⟩ := ih e hw
      refine ⟨(isWalkFrom_cons_cons G a c a e (l ++ [c])).2 ⟨rfl, hde, h1⟩, ?_⟩
      change G.ewt a e + G.walkWeight ((e :: l) ++ [c]) = G.ewt a e + G.walkWeight (e :: l) + G.ewt b c
      rw [h2, add_assoc]

/-- Triangle inequality: `d(a,c) ≤ d(a,b) + w(b,c)`. -/
theorem dist_le_dist_add_ewt (G : WDigraph n) (a b c : Fin n) :
    G.dist a c ≤ G.dist a b + G.ewt b c := by
  by_cases hbc : G.Adj b c
  · unfold WDigraph.dist
    rw [ENNReal.iInf_add]
    refine le_iInf fun l => ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun hl => ?_
    obtain ⟨h1, h2⟩ := isWalkFrom_append_single G hbc l a hl
    rw [← h2]
    exact iInf₂_le (l ++ [c]) h1
  · rw [(adj_iff_ewt_ne_top G b c).not, not_not] at hbc
    rw [hbc]; simp

/-- Every walk can be shortcut to a simple walk (no repeated vertex) of no larger weight. -/
theorem exists_nodup (G : WDigraph n) (b : Fin n) :
    ∀ (l : List (Fin n)) (a : Fin n), G.IsWalkFrom a b l →
      ∃ l', G.IsWalkFrom a b l' ∧ l'.Nodup ∧ G.walkWeight l' ≤ G.walkWeight l := by
  intro l
  induction l with
  | nil => intro a h; exact absurd rfl (walk_ne_nil h)
  | cons c l ih =>
    intro a h
    cases l with
    | nil => exact ⟨[c], h, List.nodup_singleton c, le_rfl⟩
    | cons d l =>
      obtain ⟨rfl, hcd, hw⟩ := (isWalkFrom_cons_cons G a b c d l).1 h
      obtain ⟨r, hr, hrn, hrw⟩ := ih d hw
      by_cases hmem : a ∈ r
      · obtain ⟨p, q, rfl⟩ := List.append_of_mem hmem
        refine ⟨a :: q, isWalkFrom_suffix G q p hr, hrn.sublist (List.sublist_append_right p _), ?_⟩
        calc G.walkWeight (a :: q) ≤ G.walkWeight (p ++ a :: q) := walkWeight_le_append G p _
          _ ≤ G.walkWeight (d :: l) := hrw
          _ ≤ G.walkWeight (a :: d :: l) := walkWeight_le_cons G a _
      · obtain ⟨t, rfl⟩ := walk_eq_cons hr
        refine ⟨a :: d :: t, (isWalkFrom_cons_cons G a b a d t).2 ⟨rfl, hcd, hr⟩,
          List.nodup_cons.2 ⟨hmem, hrn⟩, ?_⟩
        rw [walkWeight_cons_cons, walkWeight_cons_cons]
        exact add_le_add le_rfl hrw

/-- Walks that never traverse the arc `u → v` are the same in two graphs agreeing off `u → v`. -/
theorem walk_transfer (G G' : WDigraph n) (u v : Fin n)
    (h : ∀ x y, ¬ (x = u ∧ y = v) → G'.wt x y = G.wt x y) (b : Fin n) :
    ∀ (l : List (Fin n)) (a : Fin n), ¬ [u, v] <:+: l →
      (G'.IsWalkFrom a b l ↔ G.IsWalkFrom a b l) ∧ G'.walkWeight l = G.walkWeight l := by
  intro l
  induction l with
  | nil => intro a _; simp [WDigraph.IsWalkFrom, WDigraph.IsWalk, WDigraph.walkWeight]
  | cons c l ih =>
    intro a hl
    cases l with
    | nil =>
      exact ⟨by simp only [isWalkFrom_singleton], rfl⟩
    | cons d l =>
      have hcd : ¬ (c = u ∧ d = v) := by
        rintro ⟨rfl, rfl⟩; exact hl (List.IsPrefix.isInfix ⟨l, rfl⟩)
      have hl' : ¬ [u, v] <:+: d :: l := fun hh => hl (List.infix_cons hh)
      obtain ⟨ih1, ih2⟩ := ih d hl'
      have hadj : G'.Adj c d ↔ G.Adj c d := by
        unfold WDigraph.Adj; rw [h c d hcd]
      have hewt : G'.ewt c d = G.ewt c d := by
        unfold WDigraph.ewt; rw [h c d hcd]
      rw [isWalkFrom_cons_cons, isWalkFrom_cons_cons, hadj, ih1, walkWeight_cons_cons,
        walkWeight_cons_cons, hewt, ih2]
      exact ⟨Iff.rfl, rfl⟩

/-- Pointwise smaller arc weights give pointwise smaller distances. -/
theorem dist_mono (G G' : WDigraph n) (hle : ∀ x y, G'.ewt x y ≤ G.ewt x y) (a b : Fin n) :
    G'.dist a b ≤ G.dist a b := by
  have key : ∀ (l : List (Fin n)) (a : Fin n), G.IsWalkFrom a b l →
      G'.IsWalkFrom a b l ∧ G'.walkWeight l ≤ G.walkWeight l := by
    intro l
    induction l with
    | nil => intro a h; exact absurd rfl (walk_ne_nil h)
    | cons c l ih =>
      intro a h
      cases l with
      | nil =>
        exact ⟨(isWalkFrom_singleton G' a b c).2 ((isWalkFrom_singleton G a b c).1 h), le_rfl⟩
      | cons d l =>
        obtain ⟨rfl, hcd, hw⟩ := (isWalkFrom_cons_cons G a b c d l).1 h
        obtain ⟨h1, h2⟩ := ih d hw
        have hcd' : G'.Adj a d := by
          rw [adj_iff_ewt_ne_top] at hcd ⊢
          exact ne_top_of_le_ne_top hcd (hle a d)
        refine ⟨(isWalkFrom_cons_cons G' a b a d l).2 ⟨rfl, hcd', h1⟩, ?_⟩
        rw [walkWeight_cons_cons, walkWeight_cons_cons]
        exact add_le_add (hle a d) h2
  refine le_iInf₂ fun l hl => ?_
  obtain ⟨h1, h2⟩ := key l a hl
  exact (dist_le G' h1).trans h2

end ExactDynamicSSSP.ExpectedUpdate.GENW


open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.GENQ

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem anc_succ' (par : Fin n → Option (Fin n)) (x : Fin n) (k : ℕ) :
    anc par x (k + 1) = (par x).bind (fun y => anc par y k) := by
  induction k with
  | zero => simp [anc]
  | succ k ih =>
    show (anc par x (k + 1)).bind par = _
    rw [ih]
    cases par x with
    | none => rfl
    | some y => rfl

theorem anc_add (par : Fin n → Option (Fin n)) (x : Fin n) (i m : ℕ) :
    anc par x (i + m) = (anc par x i).bind (fun z => anc par z m) := by
  induction m with
  | zero => cases h : anc par x i <;> simp [anc, h]
  | succ m ih =>
    show (anc par x (i + m)).bind par = _
    rw [ih]
    cases h : anc par x i with
    | none => rfl
    | some z => rfl

theorem anc_none_of_source {s : Fin n} {par : Fin n → Option (Fin n)} (hs : par s = none)
    (k : ℕ) : anc par s (k + 1) = none := by
  rw [anc_succ', hs]; rfl

/-- walkWeight of a snoc. -/
theorem walkWeight_snoc (G : WDigraph n) :
    ∀ (l : List (Fin n)) (y x : Fin n),
      G.walkWeight (l ++ [y, x]) = G.walkWeight (l ++ [y]) + G.ewt y x
  | [], y, x => by simp [WDigraph.walkWeight]
  | [a], y, x => by simp [WDigraph.walkWeight]
  | a :: b :: l, y, x => by
    have := walkWeight_snoc G (b :: l) y x
    simp only [List.cons_append] at this ⊢
    rw [WDigraph.walkWeight, WDigraph.walkWeight, this, add_assoc]

/-- The ancestor list `[anc 0, …, anc D]` (all defined). -/
noncomputable def ancList (par : Fin n → Option (Fin n)) (x : Fin n) : ℕ → List (Fin n)
  | 0 => [x]
  | k + 1 => match par x with
    | none => [x]
    | some y => x :: ancList par y k

/-- Structure of the chain of a vertex whose ancestors reach `s` in exactly `D` steps. -/
theorem chain_facts (G : WDigraph n) (s : Fin n) (par : Fin n → Option (Fin n))
    (hT : IsSPT G s par) :
    ∀ (D : ℕ) (x : Fin n), anc par x D = some s → (∀ k < D, anc par x k ≠ some s) →
      (∀ fuel, D ≤ fuel → parentChain par s fuel x = ancList par x D) ∧
      G.IsWalkFrom s x (ancList par x D).reverse ∧
      G.walkWeight (ancList par x D).reverse = G.dist s x ∧
      G.dist s x ≠ ⊤ := by
  intro D
  induction D with
  | zero =>
    intro x hx _
    simp [anc] at hx
    subst hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro fuel _
      cases fuel with
      | zero => simp [parentChain, ancList]
      | succ f => simp [parentChain, ancList]
    · simp [ancList, WDigraph.IsWalkFrom, WDigraph.IsWalk]
    · simp only [ancList, List.reverse_singleton, WDigraph.walkWeight]
      symm
      apply le_antisymm _ (zero_le)
      unfold WDigraph.dist
      exact iInf₂_le_of_le [x] (by simp [WDigraph.IsWalkFrom, WDigraph.IsWalk]) (by simp [WDigraph.walkWeight])
    · intro h
      have : G.dist x x ≤ 0 := by
        unfold WDigraph.dist
        exact iInf₂_le_of_le [x] (by simp [WDigraph.IsWalkFrom, WDigraph.IsWalk]) (by simp [WDigraph.walkWeight])
      rw [h] at this; exact absurd this (by simp)
  | succ D ih =>
    intro x hx hmin
    have hxs : x ≠ s := by
      intro h; exact hmin 0 (Nat.succ_pos _) (by simp [anc, h])
    rw [anc_succ'] at hx
    cases hp : par x with
    | none => rw [hp] at hx; exact absurd hx (by simp)
    | some y =>
      rw [hp] at hx
      have hx' : anc par y D = some s := hx
      have hmin' : ∀ k < D, anc par y k ≠ some s := by
        intro k hk h
        apply hmin (k + 1) (Nat.succ_lt_succ hk)
        rw [anc_succ', hp]; exact h
      obtain ⟨h1, h2, h3, h4⟩ := ih y hx' hmin'
      obtain ⟨w, hw, hd⟩ := hT.tight x y hp
      have hl : ancList par x (D + 1) = x :: ancList par y D := by simp [ancList, hp]
      -- the list for y ends in y? its reverse starts at s and ends at y
      have hylast : (ancList par y D).reverse.getLast? = some y := h2.2.2
      have hne : (ancList par y D).reverse ≠ [] := h2.1.1
      obtain ⟨L, hL⟩ : ∃ L, (ancList par y D).reverse = L ++ [y] := by
        refine ⟨(ancList par y D).reverse.dropLast, ?_⟩
        have := List.dropLast_append_getLast hne
        rw [List.getLast?_eq_some_getLast hne] at hylast
        have hy : (ancList par y D).reverse.getLast hne = y := Option.some.inj hylast
        rw [hy] at this
        exact this.symm
      have hrev : (ancList par x (D + 1)).reverse = L ++ [y, x] := by
        rw [hl, List.reverse_cons, hL]; simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro fuel hf
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        simp only [parentChain, hxs, if_false, hp]
        rw [h1 f (by omega), hl]
      · rw [hrev]
        refine ⟨⟨by simp, ?_⟩, ?_, by simp⟩
        · have hc := h2.1.2
          rw [hL] at hc
          have : (L ++ [y, x]) = (L ++ [y]) ++ [x] := by simp
          rw [this, List.isChain_append]
          refine ⟨hc, by simp, ?_⟩
          intro a ha b hb
          simp at hb ha; subst hb; subst ha
          show (G.wt y x).isSome
          rw [hw]; rfl
        · have := h2.2.1
          rw [hL] at this
          rw [show L ++ [y, x] = (L ++ [y]) ++ [x] by simp, List.head?_append, this]; rfl
      · rw [hrev, walkWeight_snoc, ← hL, h3, hd]
        simp [WDigraph.ewt, hw]
      · rw [hd]; exact ENNReal.add_ne_top.2 ⟨h4, ENNReal.coe_ne_top⟩

/-- Ancestors before the first visit of `s` are distinct. -/
theorem ancList_nodup (s : Fin n) (par : Fin n → Option (Fin n)) (hs : par s = none) :
    ∀ (D : ℕ) (x : Fin n), anc par x D = some s → (∀ k < D, anc par x k ≠ some s) →
      (ancList par x D).Nodup ∧ ∀ k ≤ D, ∃ z, anc par x k = some z ∧ z ∈ ancList par x D := by
  intro D
  induction D with
  | zero =>
    intro x _ _
    refine ⟨by simp [ancList], ?_⟩
    intro k hk; obtain rfl : k = 0 := by omega
    exact ⟨x, by simp [anc], by simp [ancList]⟩
  | succ D ih =>
    intro x hx hmin
    rw [anc_succ'] at hx
    cases hp : par x with
    | none => rw [hp] at hx; exact absurd hx (by simp)
    | some y =>
      rw [hp] at hx
      have hmin' : ∀ k < D, anc par y k ≠ some s := by
        intro k hk h
        apply hmin (k + 1) (Nat.succ_lt_succ hk)
        rw [anc_succ', hp]; exact h
      obtain ⟨hnd, hmem⟩ := ih y hx hmin'
      have hl : ancList par x (D + 1) = x :: ancList par y D := by simp [ancList, hp]
      refine ⟨?_, ?_⟩
      · rw [hl]
        refine List.nodup_cons.2 ⟨?_, hnd⟩
        -- if x = anc y k for some k ≤ D then the chain from x cycles and never reaches s in time
        intro hxm
        have : ∃ k ≤ D, anc par y k = some x := by
          clear hmem
          -- elements of ancList are ancestors
          have key : ∀ (D : ℕ) (z w : Fin n), w ∈ ancList par z D → ∃ k ≤ D, anc par z k = some w := by
            intro D
            induction D with
            | zero => intro z w hw; simp [ancList] at hw; exact ⟨0, le_refl _, by simp [anc, hw]⟩
            | succ D ih2 =>
              intro z w hw
              cases hz : par z with
              | none => simp [ancList, hz] at hw; exact ⟨0, by omega, by simp [anc, hw]⟩
              | some z' =>
                simp only [ancList, hz, List.mem_cons] at hw
                rcases hw with hw | hw
                · exact ⟨0, by omega, by simp [anc, hw]⟩
                · obtain ⟨k, hk, hk'⟩ := ih2 z' w hw
                  exact ⟨k + 1, by omega, by rw [anc_succ', hz]; exact hk'⟩
          exact key D y x hxm
        obtain ⟨k, hk, hkx⟩ := this
        -- anc x (k+1) = some x, so anc x (D+1) = anc x (D+1 - (k+1)) ... contradiction with minimality
        have hper : anc par x (k + 1) = some x := by rw [anc_succ', hp]; exact hkx
        have hsD : anc par x (D + 1) = some s := by rw [anc_succ', hp]; exact hx
        have : anc par x (D + 1 - (k + 1)) = some s := by
          have e : D + 1 = (k + 1) + (D + 1 - (k + 1)) := by omega
          rw [e, anc_add, hper] at hsD
          simpa using hsD
        exact hmin _ (by omega) this
      · intro k hk
        cases k with
        | zero => exact ⟨x, by simp [anc], by rw [hl]; simp⟩
        | succ k =>
          obtain ⟨z, hz, hzm⟩ := hmem k (by omega)
          exact ⟨z, by rw [anc_succ', hp]; exact hz, by rw [hl]; exact List.mem_cons_of_mem _ hzm⟩

end ExactDynamicSSSP.ExpectedUpdate.GENQ

namespace ExactDynamicSSSP.ExpectedUpdate.GENQ
open ExactDynamicSSSP.ExpectedUpdate
variable {n : ℕ}

theorem ancList_length (par : Fin n → Option (Fin n)) (s : Fin n) :
    ∀ (D : ℕ) (x : Fin n), anc par x D = some s → (ancList par x D).length = D + 1 := by
  intro D
  induction D with
  | zero => intro x _; simp [ancList]
  | succ D ih =>
    intro x hx
    rw [anc_succ'] at hx
    cases hp : par x with
    | none => rw [hp] at hx; exact absurd hx (by simp)
    | some y =>
      rw [hp] at hx
      simp [ancList, hp, ih y hx]

/-- The reported path of a reachable vertex. -/
theorem report_facts (G : WDigraph n) (s : Fin n) (par : Fin n → Option (Fin n))
    (hT : IsSPT G s par) (v : Fin n) (hv : G.dist s v ≠ ⊤) :
    G.IsWalkFrom s v (parentChain par s n v).reverse ∧ (parentChain par s n v).reverse.Nodup ∧
      G.walkWeight (parentChain par s n v).reverse = G.dist s v := by
  classical
  have hex : ∃ k, anc par v k = some s := hT.reaches_src v hv
  set D := Nat.find hex with hD
  have hDs : anc par v D = some s := Nat.find_spec hex
  have hmin : ∀ k < D, anc par v k ≠ some s := fun k hk => Nat.find_min hex hk
  obtain ⟨hnd, -⟩ := ancList_nodup s par hT.src_none D v hDs hmin
  have hlen := ancList_length par s D v hDs
  have hDn : D ≤ n := by
    have := hnd.length_le_card
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨h1, h2, h3, -⟩ := chain_facts G s par hT D v hDs hmin
  rw [h1 n hDn]
  exact ⟨h2, List.nodup_reverse.2 hnd, h3⟩

end ExactDynamicSSSP.ExpectedUpdate.GENQ


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.GEN
open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

/-- The list of consecutive pairs (arcs) of a vertex list. -/
def arcL : List (Fin n) → List (Fin n × Fin n)
  | x :: y :: l => (x, y) :: arcL (y :: l)
  | _ => []

/-- Real total weight of a vertex list. -/
def wsum (w : Fin n × Fin n → ℝ) (l : List (Fin n)) : ℝ := ((arcL l).map w).sum

theorem arcL_mem : ∀ (l : List (Fin n)) (e : Fin n × Fin n), e ∈ arcL l → e.1 ∈ l ∧ e.2 ∈ l
  | [], e, h => by simp [arcL] at h
  | [x], e, h => by simp [arcL] at h
  | x :: y :: l, e, h => by
    simp only [arcL, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h1, h2⟩ := arcL_mem (y :: l) e h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem arcL_nodup : ∀ (l : List (Fin n)), l.Nodup → (arcL l).Nodup
  | [], _ => by simp [arcL]
  | [x], _ => by simp [arcL]
  | x :: y :: l, h => by
    simp only [arcL]
    refine List.nodup_cons.2 ⟨fun hm => ?_, arcL_nodup (y :: l) h.of_cons⟩
    have := (arcL_mem (y :: l) _ hm).1
    exact (List.nodup_cons.1 h).1 this

theorem arcL_cons_cons (x y : Fin n) (l : List (Fin n)) :
    (arcL (x :: y :: l)).toFinset = insert (x, y) (arcL (y :: l)).toFinset := by
  simp [arcL]

/-- A simple vertex list is determined by its start and its arc set. -/
theorem arcL_inj : ∀ (l m : List (Fin n)), l.Nodup → m.Nodup → l.head? = m.head? →
    (arcL l).toFinset = (arcL m).toFinset → l = m
  | [], m, _, _, h, _ => by
    cases m with
    | nil => rfl
    | cons _ _ => simp at h
  | [x], m, _, hm, h, ha => by
    cases m with
    | nil => simp at h
    | cons z m =>
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      cases m with
      | nil => rfl
      | cons y m =>
        exfalso
        have : (x, y) ∈ (arcL (x :: y :: m)).toFinset := by simp [arcL]
        rw [← ha] at this; simp [arcL] at this
  | x :: y :: l, m, hl, hm, h, ha => by
    cases m with
    | nil => simp at h
    | cons z m =>
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      cases m with
      | nil =>
        exfalso
        have : (x, y) ∈ (arcL (x :: y :: l)).toFinset := by simp [arcL]
        rw [ha] at this; simp [arcL] at this
      | cons c m =>
        have hxy : (x, y) ∈ (arcL (x :: c :: m)).toFinset := by rw [← ha]; simp [arcL]
        have hyc : y = c := by
          rw [arcL_cons_cons, Finset.mem_insert] at hxy
          rcases hxy with h | h
          · exact (Prod.mk.inj h).2
          · exfalso
            have := (arcL_mem (c :: m) _ (List.mem_toFinset.1 h)).1
            exact (List.nodup_cons.1 hm).1 this
        subst hyc
        have hnot1 : (x, y) ∉ (arcL (y :: l)).toFinset := fun h =>
          (List.nodup_cons.1 hl).1 (arcL_mem (y :: l) _ (List.mem_toFinset.1 h)).1
        have hnot2 : (x, y) ∉ (arcL (y :: m)).toFinset := fun h =>
          (List.nodup_cons.1 hm).1 (arcL_mem (y :: m) _ (List.mem_toFinset.1 h)).1
        rw [arcL_cons_cons, arcL_cons_cons] at ha
        have ha' : (arcL (y :: l)).toFinset = (arcL (y :: m)).toFinset := by
          have := congrArg (fun s => Finset.erase s (x, y)) ha
          simp only [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at this
          exact this
        rw [arcL_inj (y :: l) (y :: m) hl.of_cons hm.of_cons rfl ha']

theorem wsum_eq_sum (w : Fin n × Fin n → ℝ) (l : List (Fin n)) (hl : l.Nodup) :
    wsum w l = ∑ e ∈ (arcL l).toFinset, w e := by
  unfold wsum; rw [List.sum_toFinset _ (arcL_nodup l hl)]

theorem adj_iff (g : Sample n) (x y : Fin n) : g.graph.Adj x y ↔ (x, y) ∈ g.1 ∧ x ≠ y := by
  unfold WDigraph.Adj
  by_cases h : (x, y) ∈ g.1 ∧ x ≠ y
  · have hw : g.graph.wt x y = some (g.2 (x, y)).toNNReal := if_pos h
    rw [hw]; simp only [Option.isSome_some, true_iff]; exact h
  · have hw : g.graph.wt x y = none := if_neg h
    rw [hw]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact h

theorem ewt_of_adj (g : Sample n) {x y : Fin n} (h : g.graph.Adj x y) :
    g.graph.ewt x y = ENNReal.ofReal (g.2 (x, y)) := by
  rw [adj_iff] at h
  have hw : g.graph.wt x y = some (g.2 (x, y)).toNNReal := if_pos h
  unfold WDigraph.ewt
  rw [hw]; rfl

theorem walkWeight_eq (g : Sample n) (hw : ∀ e, 0 ≤ g.2 e) :
    ∀ l : List (Fin n), l.IsChain (fun x y => g.graph.Adj x y) →
      g.graph.walkWeight l = ENNReal.ofReal (wsum g.2 l)
  | [], _ => by simp [WDigraph.walkWeight, wsum, arcL]
  | [x], _ => by simp [WDigraph.walkWeight, wsum, arcL]
  | x :: y :: l, h => by
    rw [List.isChain_cons_cons] at h
    rw [GENW.walkWeight_cons_cons, walkWeight_eq g hw (y :: l) h.2, ewt_of_adj g h.1]
    unfold wsum
    simp only [arcL, List.map_cons, List.sum_cons]
    rw [ENNReal.ofReal_add (hw _) (List.sum_nonneg fun a ha => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.1 ha; exact hw e)]

/-- Under a generic weight vector, two simple walks with the same endpoints and equal weights
coincide. -/
theorem generic_eq (g : Sample n) (hg : GoodW g.2) {a b : Fin n} {P Q : List (Fin n)}
    (hP : g.graph.IsWalkFrom a b P) (hQ : g.graph.IsWalkFrom a b Q) (hPn : P.Nodup) (hQn : Q.Nodup)
    (hw : g.graph.walkWeight P = g.graph.walkWeight Q) : P = Q := by
  rw [walkWeight_eq g hg.1 P hP.1.2, walkWeight_eq g hg.1 Q hQ.1.2] at hw
  have h0 : ∀ l : List (Fin n), 0 ≤ wsum g.2 l := fun l =>
    List.sum_nonneg fun a ha => by obtain ⟨e, _, rfl⟩ := List.mem_map.1 ha; exact hg.1 e
  rw [ENNReal.ofReal_eq_ofReal_iff (h0 P) (h0 Q), wsum_eq_sum _ _ hPn, wsum_eq_sum _ _ hQn] at hw
  have hfs : (arcL P).toFinset = (arcL Q).toFinset := by
    by_contra hne; exact hg.2 _ _ hne hw
  exact arcL_inj P Q hPn hQn (by rw [hP.2.1, hQ.2.1]) hfs

end ExactDynamicSSSP.ExpectedUpdate.GEN


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.GEN
open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem relaxArc_graph (al : Bool) (x y : Fin n)
    (acc : DS n × ℕ × Finset (Fin n) × Finset (Fin n × Fin n)) :
    (relaxArc al x y acc).1.graph = acc.1.graph := by
  unfold relaxArc; dsimp only; split <;> rfl

theorem foldl_relaxArc_graph (f : Fin n → Bool) (x : Fin n) :
    ∀ (l : List (Fin n)) (acc : DS n × ℕ × Finset (Fin n) × Finset (Fin n × Fin n)),
      (l.foldl (fun acc y => relaxArc (f y) x y acc) acc).1.graph = acc.1.graph
  | [], _ => rfl
  | y :: l, acc => by
    rw [List.foldl_cons, foldl_relaxArc_graph f x l, relaxArc_graph]

theorem relaxLoop_graph (inc : Bool) (A : Finset (Fin n)) :
    ∀ (fuel : ℕ) (ds : DS n) (S : Finset (Fin n)) (c : ℕ) (P : Finset (Fin n))
      (E : Finset (Fin n × Fin n)), (relaxLoop inc A fuel ds S c P E).ds.graph = ds.graph
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, ds, S, c, P, E => by
    cases inc <;>
    · simp only [relaxLoop, Bool.false_eq_true, if_false, if_true]
      split
      · rfl
      · rw [relaxLoop_graph _ A fuel, foldl_relaxArc_graph]

theorem initDS_graph (G : WDigraph n) (s : Fin n) : (initDS G s).ds.graph = G := by
  unfold initDS
  simp only
  rw [relaxLoop_graph]

theorem spt_isSPT (G : WDigraph n) (s : Fin n) : IsSPT G s (spt G s) :=
  (reachable_inv G s (initDS G s).ds ⟨G, [], rfl, initDS_graph G s⟩).2.2.1

theorem walkWeight_ne_top (G : WDigraph n) :
    ∀ l : List (Fin n), l.IsChain (fun x y => G.Adj x y) → G.walkWeight l ≠ ⊤
  | [], _ => by simp [WDigraph.walkWeight]
  | [x], _ => by simp [WDigraph.walkWeight]
  | x :: y :: l, h => by
    rw [List.isChain_cons_cons] at h
    rw [GENW.walkWeight_cons_cons]
    exact ENNReal.add_ne_top.2 ⟨(GENW.adj_iff_ewt_ne_top G x y).1 h.1, walkWeight_ne_top G _ h.2⟩

theorem dist_ne_top_of_walk (G : WDigraph n) {a b : Fin n} {l : List (Fin n)}
    (h : G.IsWalkFrom a b l) : G.dist a b ≠ ⊤ :=
  ne_top_of_le_ne_top (walkWeight_ne_top G l h.1.2) (GENW.dist_le G h)

/-- Tree path of a reachable vertex: a simple walk of weight `dist` with `hop + 1` vertices. -/
theorem tree_path (g : Sample n) (s x : Fin n) (hx : g.graph.dist s x ≠ ⊤) :
    ∃ P, g.graph.IsWalkFrom s x P ∧ P.Nodup ∧ g.graph.walkWeight P = g.graph.dist s x ∧
      hop s g x + 1 = P.length := by
  classical
  have hT := spt_isSPT g.graph s
  have hex : ∃ k, anc (spt g.graph s) x k = some s := hT.reaches_src x hx
  set D := Nat.find hex with hD
  have hDs : anc (spt g.graph s) x D = some s := Nat.find_spec hex
  have hmin : ∀ k < D, anc (spt g.graph s) x k ≠ some s := fun k hk => Nat.find_min hex hk
  obtain ⟨hnd, -⟩ := GENQ.ancList_nodup s _ hT.src_none D x hDs hmin
  have hlen := GENQ.ancList_length (spt g.graph s) s D x hDs
  obtain ⟨-, h2, h3, -⟩ := GENQ.chain_facts g.graph s _ hT D x hDs hmin
  refine ⟨_, h2, List.nodup_reverse.2 hnd, h3, ?_⟩
  rw [List.length_reverse, hlen]
  have : hop s g x = D := by
    unfold hop treeDepth
    apply le_antisymm (Nat.sInf_le hDs)
    have hmem : sInf {k | anc (spt g.graph s) x k = some s} ∈ {k | anc (spt g.graph s) x k = some s} :=
      Nat.sInf_mem hex
    by_contra hlt
    exact hmin _ (lt_of_not_ge hlt) hmem
  rw [this]

theorem hop_unreach (g : Sample n) (s x : Fin n) (hx : g.graph.dist s x = ⊤) : hop s g x = 0 := by
  classical
  have hT := spt_isSPT g.graph s
  unfold hop treeDepth
  have hemp : {k | anc (spt g.graph s) x k = some s} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hk
    have hex : ∃ k, anc (spt g.graph s) x k = some s := ⟨k, hk⟩
    have hmin : ∀ k < Nat.find hex, anc (spt g.graph s) x k ≠ some s :=
      fun k hk => Nat.find_min hex hk
    exact (GENQ.chain_facts g.graph s _ hT _ x (Nat.find_spec hex) hmin).2.2.2 hx
  rw [hemp, Nat.sInf_empty]

/-- Under generic weights, a simple walk minimizing the weight among all walks from `s` to `x`
has exactly `hop s g x` arcs. -/
theorem hop_eq_of_min (g : Sample n) (hg : GoodW g.2) {s x : Fin n} {P : List (Fin n)}
    (hP : g.graph.IsWalkFrom s x P) (hPn : P.Nodup)
    (hmin : ∀ Q, g.graph.IsWalkFrom s x Q → g.graph.walkWeight P ≤ g.graph.walkWeight Q) :
    hop s g x + 1 = P.length := by
  obtain ⟨P0, h1, h2, h3, h4⟩ := tree_path g s x (dist_ne_top_of_walk _ hP)
  have hw : g.graph.walkWeight P = g.graph.walkWeight P0 := by
    apply le_antisymm (hmin P0 h1)
    rw [h3]; exact GENW.dist_le _ hP
  rw [generic_eq g hg hP h1 hPn h2 hw, h4]

theorem parentChain_head (par : Fin n → Option (Fin n)) (s : Fin n) :
    ∀ (k : ℕ) (y : Fin n), ∃ t, parentChain par s k y = y :: t
  | 0, y => ⟨[], rfl⟩
  | k + 1, y => by
    unfold parentChain
    split_ifs
    · exact ⟨[], rfl⟩
    · cases par y with
      | none => exact ⟨[], rfl⟩
      | some z => exact ⟨_, rfl⟩

/-- Under generic weights every shortest-path tree equals the computed one. -/
theorem spt_unique_of_goodW (g : Sample n) (hg : GoodW g.2) (s : Fin n)
    (par : Fin n → Option (Fin n)) (hpar : IsSPT g.graph s par) : par = spt g.graph s := by
  have hT := spt_isSPT g.graph s
  funext x
  by_cases hxs : x = s
  · subst hxs; rw [hpar.src_none, hT.src_none]
  by_cases hd : g.graph.dist s x = ⊤
  · rw [(hpar.none_iff x).2 (Or.inr hd), (hT.none_iff x).2 (Or.inr hd)]
  obtain ⟨a1, b1, c1⟩ := GENQ.report_facts g.graph s par hpar x hd
  obtain ⟨a2, b2, c2⟩ := GENQ.report_facts g.graph s _ hT x hd
  have heq := generic_eq g hg a1 a2 b1 b2 (by rw [c1, c2])
  rw [List.reverse_inj] at heq
  obtain ⟨y1, hy1⟩ : ∃ y, par x = some y := by
    cases h : par x with
    | none => exact absurd ((hpar.none_iff x).1 h) (by tauto)
    | some y => exact ⟨y, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y, spt g.graph s x = some y := by
    cases h : spt g.graph s x with
    | none => exact absurd ((hT.none_iff x).1 h) (by tauto)
    | some y => exact ⟨y, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := x.2; omega⟩
  rw [hy1, hy2]
  have e1 : parentChain par s (m + 1) x = x :: parentChain par s m y1 := by
    simp only [parentChain, hxs, if_false, hy1]
  have e2 : parentChain (spt g.graph s) s (m + 1) x = x :: parentChain (spt g.graph s) s m y2 := by
    simp only [parentChain, hxs, if_false, hy2]
  rw [e1, e2, List.cons.injEq] at heq
  obtain ⟨t1, ht1⟩ := parentChain_head par s m y1
  obtain ⟨t2, ht2⟩ := parentChain_head (spt g.graph s) s m y2
  rw [ht1, ht2, List.cons.injEq] at heq
  rw [heq.2.1]

end ExactDynamicSSSP.ExpectedUpdate.GEN


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.GEN
open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem no_infix_of_nodup_last {u v : Fin n} {l : List (Fin n)} (hl : l.Nodup)
    (hlast : l.getLast? = some u) : ¬ [u, v] <:+: l := by
  rintro ⟨a, b, rfl⟩
  have hu : u ∈ v :: b := by
    have : (a ++ [u, v] ++ b).getLast? = (v :: b).getLast? := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [List.getLast?_append_of_ne_nil _ (by simp)]
      rw [List.getLast?_cons_cons]
    rw [hlast] at this
    exact List.mem_of_getLast? this.symm
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hl
  have := (List.nodup_append.1 hl).2.1
  exact (List.nodup_cons.1 this).1 hu

theorem walk_prefix (G : WDigraph n) {a b : Fin n} (R : List (Fin n)) (hR : R ≠ [])
    (h : G.IsWalkFrom a b (R ++ [b])) {c : Fin n} (hc : R.getLast? = some c) :
    G.IsWalkFrom a c R := by
  refine ⟨⟨hR, ?_⟩, ?_, hc⟩
  · exact (List.isChain_append.1 h.1.2).1
  · rw [← h.2.1, List.head?_append_of_ne_nil _ hR]

/-- Graph of `(insert (u,v) S, w)` vs `(S, w)`. -/
theorem ins_wt (S : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) (u v : Fin n) :
    ∀ x y, ¬ (x = u ∧ y = v) →
      (Sample.graph ((insert (u, v) S, w) : Sample n)).wt x y =
        (Sample.graph ((S, w) : Sample n)).wt x y := by
  intro x y hxy
  have : (x, y) ∈ insert (u, v) S ↔ (x, y) ∈ S := by
    rw [Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact absurd (Prod.mk.inj h) hxy
      · exact h
    · exact Or.inr
  show (if (x, y) ∈ insert (u, v) S ∧ x ≠ y then _ else _) =
    (if (x, y) ∈ S ∧ x ≠ y then _ else _)
  simp only [this]

theorem ins_ewt_le (S : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) (u v : Fin n)
    (huv : u ≠ v) (he : (u, v) ∉ S) (x y : Fin n) :
    (Sample.graph ((insert (u, v) S, w) : Sample n)).ewt x y ≤
      (Sample.graph ((S, w) : Sample n)).ewt x y := by
  by_cases hxy : x = u ∧ y = v
  · obtain ⟨rfl, rfl⟩ := hxy
    have : (Sample.graph ((S, w) : Sample n)).wt x y = none := if_neg (by tauto)
    unfold WDigraph.ewt; rw [this]; exact le_top
  · unfold WDigraph.ewt; rw [ins_wt S w u v x y hxy]

theorem ins_adj (S : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) (u v : Fin n)
    (huv : u ≠ v) : (Sample.graph ((insert (u, v) S, w) : Sample n)).Adj u v := by
  rw [adj_iff]; exact ⟨Finset.mem_insert_self _ _, huv⟩

/-- Adding an arc out of `u` does not change the hop count of `u` (generic weights). -/
theorem hop_out (S : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) (hg : GoodW w) (s u v : Fin n) :
    hop s ((insert (u, v) S, w) : Sample n) u = hop s ((S, w) : Sample n) u := by
  set g : Sample n := (S, w)
  set g' : Sample n := (insert (u, v) S, w)
  have tr := GENW.walk_transfer g.graph g'.graph u v (ins_wt S w u v) u
  by_cases hd : g.graph.dist s u = ⊤
  · have hd' : g'.graph.dist s u = ⊤ := by
      by_contra hne
      obtain ⟨P, h1, h2, -, -⟩ := tree_path g' s u hne
      have hni := no_infix_of_nodup_last (v := v) h2 h1.2.2
      exact (dist_ne_top_of_walk _ ((tr P s hni).1.1 h1)) hd
    rw [hop_unreach g' s u hd', hop_unreach g s u hd]
  · obtain ⟨P, h1, h2, h3, h4⟩ := tree_path g s u hd
    have hni := no_infix_of_nodup_last (v := v) h2 h1.2.2
    have h1' : g'.graph.IsWalkFrom s u P := (tr P s hni).1.2 h1
    have key := hop_eq_of_min g' hg h1' h2 (fun Q hQ => by
      obtain ⟨Q', hQ', hQn, hQw⟩ := GENW.exists_nodup g'.graph u Q s hQ
      have hni' := no_infix_of_nodup_last (v := v) hQn hQ'.2.2
      rw [(tr P s hni).2, h3]
      refine le_trans ?_ hQw
      rw [(tr Q' s hni').2]
      exact GENW.dist_le _ ((tr Q' s hni').1.1 hQ'))
    omega

theorem walk_mono (G G' : WDigraph n) (hle : ∀ x y, G'.ewt x y ≤ G.ewt x y) (b : Fin n) :
    ∀ (l : List (Fin n)) (a : Fin n), G.IsWalkFrom a b l →
      G'.IsWalkFrom a b l ∧ G'.walkWeight l ≤ G.walkWeight l := by
  intro l
  induction l with
  | nil => intro a h; exact absurd rfl (GENW.walk_ne_nil h)
  | cons c l ih =>
    intro a h
    cases l with
    | nil =>
      exact ⟨(GENW.isWalkFrom_singleton G' a b c).2 ((GENW.isWalkFrom_singleton G a b c).1 h), le_rfl⟩
    | cons d l =>
      obtain ⟨rfl, hcd, hw⟩ := (GENW.isWalkFrom_cons_cons G a b c d l).1 h
      obtain ⟨h1, h2⟩ := ih d hw
      have hcd' : G'.Adj a d := by
        rw [GENW.adj_iff_ewt_ne_top] at hcd ⊢
        exact ne_top_of_le_ne_top hcd (hle a d)
      refine ⟨(GENW.isWalkFrom_cons_cons G' a b a d l).2 ⟨rfl, hcd', h1⟩, ?_⟩
      rw [GENW.walkWeight_cons_cons, GENW.walkWeight_cons_cons]
      exact add_le_add (hle a d) h2

/-- Adding the arc `u → v` increases the hop count of `v` by at most `H_u + 1` (generic weights). -/
theorem hop_in (S : Finset (Fin n × Fin n)) (w : Fin n × Fin n → ℝ) (hg : GoodW w) (s u v : Fin n)
    (huv : u ≠ v) (he : (u, v) ∉ S) :
    hop s ((insert (u, v) S, w) : Sample n) v ≤
      hop s ((S, w) : Sample n) v + hop s ((S, w) : Sample n) u + 1 := by
  set g : Sample n := (S, w)
  set g' : Sample n := (insert (u, v) S, w)
  have hle := ins_ewt_le S w u v huv he
  by_cases hd' : g'.graph.dist s v = ⊤
  · rw [hop_unreach g' s v hd']; omega
  obtain ⟨P, h1, h2, h3, h4⟩ := tree_path g' s v hd'
  by_cases hinf : [u, v] <:+: P
  · obtain ⟨a, b, rfl⟩ := hinf
    have hb : b = [] := by
      by_contra hb
      have hl : (a ++ [u, v] ++ b).getLast? = b.getLast? := List.getLast?_append_of_ne_nil _ hb
      rw [h1.2.2] at hl
      have hvb : v ∈ b := List.mem_of_getLast? hl.symm
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h2
      have := (List.nodup_append.1 h2).2.1
      exact (List.nodup_cons.1 (List.nodup_cons.1 this).2).1 hvb
    subst hb
    simp only [List.append_nil] at h1 h2 h3 h4
    have hP : a ++ [u, v] = (a ++ [u]) ++ [v] := by simp
    rw [hP] at h1 h2 h3 h4
    have hRlast : (a ++ [u]).getLast? = some u := by simp
    have hR : g'.graph.IsWalkFrom s u (a ++ [u]) := walk_prefix _ _ (by simp) h1 hRlast
    have hRn : (a ++ [u]).Nodup := h2.sublist (List.sublist_append_left _ _)
    have hni := no_infix_of_nodup_last (v := v) hRn hRlast
    have tr := GENW.walk_transfer g.graph g'.graph u v (ins_wt S w u v) u
    have hRG : g.graph.IsWalkFrom s u (a ++ [u]) := (tr _ s hni).1.1 hR
    have hadj := ins_adj S w u v huv
    have hw' := (GENW.isWalkFrom_append_single g'.graph hadj (a ++ [u]) s hR).2
    have hcfin : g'.graph.ewt u v ≠ ⊤ := (GENW.adj_iff_ewt_ne_top _ u v).1 hadj
    have key := hop_eq_of_min g hg hRG hRn (fun Q hQ => by
      obtain ⟨hQ', hQw⟩ := walk_mono g.graph g'.graph hle u Q s hQ
      obtain ⟨hQv, hQvw⟩ := GENW.isWalkFrom_append_single g'.graph hadj Q s hQ'
      have := GENW.dist_le _ hQv
      rw [← h3, hw', hQvw] at this
      have := (ENNReal.add_le_add_iff_right hcfin).1 this
      rw [← (tr _ s hni).2]
      exact this.trans hQw)
    simp only [List.length_append, List.length_singleton] at h4 key
    omega
  · have tr := GENW.walk_transfer g.graph g'.graph u v (ins_wt S w u v) v
    have hPG : g.graph.IsWalkFrom s v P := (tr P s hinf).1.1 h1
    have key := hop_eq_of_min g hg hPG h2 (fun Q hQ => by
      rw [← (tr P s hinf).2, h3]
      exact (GENW.dist_mono g.graph g'.graph hle s v).trans (GENW.dist_le _ hQ))
    omega

end ExactDynamicSSSP.ExpectedUpdate.GEN


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.GEN
open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

def arcFin (n j : ℕ) : Finset (Finset (Fin n × Fin n)) := (offDiagPairs n).powersetCard j

theorem arcSets_eq (n j : ℕ) : arcSetsOfSize n j = ↑(arcFin n j) := by
  ext S; simp [arcSetsOfSize, arcFin, Finset.mem_powersetCard]

theorem lintegral_uniformOn {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (A : Finset α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(uniformOn (A : Set α)) = (A.card : ℝ≥0∞)⁻¹ * ∑ x ∈ A, f x := by
  rw [uniformOn, ProbabilityTheory.cond, lintegral_smul_measure, lintegral_finset, Measure.count_apply_finset]
  simp

theorem lintegral_gnm (C : ℝ) (j : ℕ) (F : Sample n → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ g, F g ∂(gnm n C j) = ((arcFin n j).card : ℝ≥0∞)⁻¹ *
      ∑ S ∈ arcFin n j, ∫⁻ w, F (S, w) ∂(Measure.pi fun _ : Fin n × Fin n => unifIco C) := by
  unfold gnm
  rw [lintegral_prod _ hF.aemeasurable, arcSets_eq, lintegral_uniformOn]

theorem hop_meas_w (s x : Fin n) (S : Finset (Fin n × Fin n)) :
    Measurable (fun w : Fin n × Fin n → ℝ => (hop s ((S, w) : Sample n) x : ℝ≥0∞)) :=
  (Measurable.of_discrete (f := fun k : ℕ => (k : ℝ≥0∞))).comp
    ((hop_measurable s x).comp measurable_prodMk_left)

theorem outDeg_meas (x : Fin n) : Measurable (fun g : Sample n => (g.graph.outDeg x : ℝ≥0∞)) := by
  have : (fun g : Sample n => (g.graph.outDeg x : ℝ≥0∞)) =
      (fun S : Finset (Fin n × Fin n) =>
        ((Finset.univ.filter fun y => (x, y) ∈ S ∧ x ≠ y).card : ℝ≥0∞)) ∘ Prod.fst := by
    funext g; simp only [Function.comp, WDigraph.outDeg]
    congr 2; ext y; simp [adj_iff]
  rw [this]; exact (Measurable.of_discrete).comp measurable_fst

theorem inDeg_meas (x : Fin n) : Measurable (fun g : Sample n => (g.graph.inDeg x : ℝ≥0∞)) := by
  have : (fun g : Sample n => (g.graph.inDeg x : ℝ≥0∞)) =
      (fun S : Finset (Fin n × Fin n) =>
        ((Finset.univ.filter fun y => (y, x) ∈ S ∧ y ≠ x).card : ℝ≥0∞)) ∘ Prod.fst := by
    funext g; simp only [Function.comp, WDigraph.inDeg]
    congr 2; ext y; simp [adj_iff]
  rw [this]; exact (Measurable.of_discrete).comp measurable_fst

theorem hop_meas (s x : Fin n) : Measurable (fun g : Sample n => (hop s g x : ℝ≥0∞)) :=
  (Measurable.of_discrete (f := fun k : ℕ => (k : ℝ≥0∞))).comp (hop_measurable s x)

/-- Reindexing `(S, e ∈ S)` with `|S| = j` by `(S \ e, e)`. -/
theorem reindex (j : ℕ) (hj : 1 ≤ j) (φ : Finset (Fin n × Fin n) → Fin n × Fin n → ℝ≥0∞) :
    ∑ S ∈ arcFin n j, ∑ e ∈ S, φ S e =
      ∑ S ∈ arcFin n (j - 1), ∑ e ∈ offDiagPairs n \ S, φ (insert e S) e := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.1.erase p.2, p.2⟩) (fun p _ => ⟨insert p.2 p.1, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, e⟩ h
    simp only [Finset.mem_sigma, arcFin, Finset.mem_powersetCard] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨⟨(Finset.erase_subset _ _).trans h1, ?_⟩, Finset.mem_sdiff.2 ⟨h1 h3, ?_⟩⟩
    · rw [Finset.card_erase_of_mem h3, h2]
    · simp
  · rintro ⟨S, e⟩ h
    simp only [Finset.mem_sigma, arcFin, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    refine ⟨⟨Finset.insert_subset h3 h1, ?_⟩, Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem h4, h2]; omega
  · rintro ⟨S, e⟩ h
    simp only [Finset.mem_sigma] at h
    simp [Finset.insert_erase h.2]
  · rintro ⟨S, e⟩ h
    simp only [Finset.mem_sigma, Finset.mem_sdiff] at h
    simp [Finset.erase_insert h.2.2]
  · rintro ⟨S, e⟩ h
    simp only [Finset.mem_sigma] at h
    simp [Finset.insert_erase h.2]

theorem offDiag_eq_filter (n : ℕ) :
    offDiagPairs n = Finset.univ.filter fun e : Fin n × Fin n => e.1 ≠ e.2 := by
  ext e; simp [offDiagPairs, Finset.mem_offDiag]

theorem sum_offDiag_fst (f : Fin n → ℝ≥0∞) :
    ∑ e ∈ offDiagPairs n, f e.1 = ((n - 1 : ℕ) : ℝ≥0∞) * ∑ x, f x := by
  rw [offDiag_eq_filter, Finset.mul_sum, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : (Finset.univ.filter fun y : Fin n => x ≠ y) = Finset.univ.erase x := by
    ext y; simp [eq_comm]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

theorem sum_offDiag_snd (f : Fin n → ℝ≥0∞) :
    ∑ e ∈ offDiagPairs n, f e.2 = ((n - 1 : ℕ) : ℝ≥0∞) * ∑ x, f x := by
  rw [offDiag_eq_filter, Finset.mul_sum, Finset.sum_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : (Finset.univ.filter fun y : Fin n => y ≠ x) = Finset.univ.erase x := by
    ext y; simp
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

theorem adj_S {S : Finset (Fin n × Fin n)} (hS : S ⊆ offDiagPairs n) (w : Fin n × Fin n → ℝ)
    (x y : Fin n) : (Sample.graph ((S, w) : Sample n)).Adj x y ↔ (x, y) ∈ S := by
  rw [adj_iff]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have := hS h
    simp only [offDiagPairs, Finset.mem_offDiag] at this
    exact this.2.2

theorem out_sum (S : Finset (Fin n × Fin n)) (hS : S ⊆ offDiagPairs n) (w : Fin n × Fin n → ℝ)
    (h : Fin n → ℝ≥0∞) :
    ∑ x, ((Sample.graph ((S, w) : Sample n)).outDeg x : ℝ≥0∞) * h x = ∑ e ∈ S, h e.1 := by
  calc ∑ x, ((Sample.graph ((S, w) : Sample n)).outDeg x : ℝ≥0∞) * h x
      = ∑ x, ∑ y, (if (x, y) ∈ S then h (x, y).1 else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [WDigraph.outDeg, Finset.card_filter]
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [adj_S hS]
        split_ifs <;> simp
    _ = ∑ e, (if e ∈ S then h e.1 else 0) := (Fintype.sum_prod_type' _).symm
    _ = ∑ e ∈ S, h e.1 := by rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem in_sum (S : Finset (Fin n × Fin n)) (hS : S ⊆ offDiagPairs n) (w : Fin n × Fin n → ℝ)
    (h : Fin n → ℝ≥0∞) :
    ∑ x, ((Sample.graph ((S, w) : Sample n)).inDeg x : ℝ≥0∞) * h x = ∑ e ∈ S, h e.2 := by
  calc ∑ x, ((Sample.graph ((S, w) : Sample n)).inDeg x : ℝ≥0∞) * h x
      = ∑ x, ∑ y, (if (y, x) ∈ S then h (y, x).2 else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [WDigraph.inDeg, Finset.card_filter]
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [adj_S hS]
        split_ifs <;> simp
    _ = ∑ e, (if e ∈ S then h e.2 else 0) := (Fintype.sum_prod_type_right' _).symm
    _ = ∑ e ∈ S, h e.2 := by rw [Finset.sum_ite_mem, Finset.univ_inter]

end ExactDynamicSSSP.ExpectedUpdate.GEN


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.GEN
open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem unifIco_prob {C : ℝ} (hC : 0 < C) : IsProbabilityMeasure (unifIco C) := by
  unfold unifIco
  exact cond_isProbabilityMeasure_of_finite (by simp [hC]) (by simp)

/-- `I S x = ∫ H_x(S, w) dw`. -/
noncomputable def II (C : ℝ) (s : Fin n) (S : Finset (Fin n × Fin n)) (x : Fin n) : ℝ≥0∞ :=
  ∫⁻ w, (hop s ((S, w) : Sample n) x : ℝ≥0∞) ∂(Measure.pi fun _ : Fin n × Fin n => unifIco C)

theorem hop_empty (w : Fin n × Fin n → ℝ) (s x : Fin n) :
    hop s ((∅, w) : Sample n) x = 0 := by
  by_cases hd : (Sample.graph ((∅, w) : Sample n)).dist s x = ⊤
  · exact hop_unreach _ s x hd
  · obtain ⟨P, h1, -, -, h4⟩ := tree_path _ s x hd
    match P, h1, h4 with
    | [], h1, _ => exact absurd rfl h1.1.1
    | [a], _, h4 => simpa using h4
    | a :: b :: l, h1, _ =>
      exfalso
      have := (List.isChain_cons_cons.1 h1.1.2).1
      rw [adj_iff] at this
      simp at this

theorem int_out (C : ℝ) (s : Fin n) (S : Finset (Fin n × Fin n)) (hS : S ⊆ offDiagPairs n) :
    ∫⁻ w, ∑ x, ((Sample.graph ((S, w) : Sample n)).outDeg x : ℝ≥0∞) *
        (hop s ((S, w) : Sample n) x : ℝ≥0∞) ∂(Measure.pi fun _ : Fin n × Fin n => unifIco C) =
      ∑ e ∈ S, II C s S e.1 := by
  simp_rw [out_sum S hS _ (fun x => (hop s ((S, _) : Sample n) x : ℝ≥0∞))]
  rw [lintegral_finsetSum _ fun e _ => hop_meas_w s e.1 S]
  rfl

theorem int_in (C : ℝ) (s : Fin n) (S : Finset (Fin n × Fin n)) (hS : S ⊆ offDiagPairs n) :
    ∫⁻ w, ∑ x, ((Sample.graph ((S, w) : Sample n)).inDeg x : ℝ≥0∞) *
        (hop s ((S, w) : Sample n) x : ℝ≥0∞) ∂(Measure.pi fun _ : Fin n × Fin n => unifIco C) =
      ∑ e ∈ S, II C s S e.2 := by
  simp_rw [in_sum S hS _ (fun x => (hop s ((S, _) : Sample n) x : ℝ≥0∞))]
  rw [lintegral_finsetSum _ fun e _ => hop_meas_w s e.2 S]
  rfl

theorem II_ins_out {C : ℝ} (hC : 0 < C) (s : Fin n) (S : Finset (Fin n × Fin n))
    (e : Fin n × Fin n) : II C s (insert e S) e.1 = II C s S e.1 := by
  obtain ⟨u, v⟩ := e
  unfold II
  refine lintegral_congr_ae ?_
  filter_upwards [ae_goodW hC] with w hw
  rw [hop_out S w hw s u v]

theorem II_ins_in {C : ℝ} (hC : 0 < C) (s : Fin n) (S : Finset (Fin n × Fin n))
    (e : Fin n × Fin n) (he : e ∈ offDiagPairs n \ S) :
    II C s (insert e S) e.2 ≤ II C s S e.2 + II C s S e.1 + 1 := by
  have := unifIco_prob hC
  obtain ⟨u, v⟩ := e
  rw [Finset.mem_sdiff] at he
  have huv : u ≠ v := by
    have := he.1; simp only [offDiagPairs, Finset.mem_offDiag] at this; exact this.2.2
  unfold II
  calc ∫⁻ w, (hop s ((insert (u, v) S, w) : Sample n) v : ℝ≥0∞)
        ∂(Measure.pi fun _ : Fin n × Fin n => unifIco C)
      ≤ ∫⁻ w, ((hop s ((S, w) : Sample n) v : ℝ≥0∞) + (hop s ((S, w) : Sample n) u : ℝ≥0∞) + 1)
        ∂(Measure.pi fun _ : Fin n × Fin n => unifIco C) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_goodW hC] with w hw
        exact_mod_cast hop_in S w hw s u v huv he.2
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_left (hop_meas_w s v S),
          lintegral_const, measure_univ, mul_one]

theorem T_eq (C : ℝ) (s : Fin n) (k : ℕ) :
    ∑ S ∈ arcFin n k, ∫⁻ w, ∑ x, (hop s ((S, w) : Sample n) x : ℝ≥0∞)
        ∂(Measure.pi fun _ : Fin n × Fin n => unifIco C) =
      ((arcFin n k).card : ℝ≥0∞) * totalHop n C s k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : arcFin n 0 = {∅} := by simp [arcFin]
    rw [this, Finset.sum_singleton]
    simp [hop_empty, totalHop]
  · unfold totalHop
    rw [if_neg (by omega)]
    have hmeas : Measurable (fun g : Sample n => (((∑ x, hop s g x : ℕ)) : ℝ≥0∞)) :=
      (Measurable.of_discrete (f := fun k : ℕ => (k : ℝ≥0∞))).comp
        (Finset.measurable_sum _ fun x _ => hop_measurable s x)
    rw [lintegral_gnm C k _ hmeas]
    by_cases h0 : (arcFin n k).card = 0
    · rw [Finset.card_eq_zero.1 h0]; simp
    · rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast h0) (by simp), one_mul]
      push_cast; rfl

end ExactDynamicSSSP.ExpectedUpdate.GEN


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.GEN
open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem card_offDiag (n : ℕ) : (offDiagPairs n).card = numPairs n := by
  rw [offDiagPairs, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, numPairs,
    Nat.mul_sub_one]

theorem card_arcFin (n j : ℕ) : (arcFin n j).card = (numPairs n).choose j := by
  rw [arcFin, Finset.card_powersetCard, card_offDiag]

theorem inv_mul_nat_eq_ofReal (a p : ℕ) (ha : 0 < a) :
    (a : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞) = ENNReal.ofReal ((p : ℝ) / a) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast ha), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]

theorem coef_real (n k N a b : ℕ) (hN : N = n * (n - 1)) (hn : 2 ≤ n) (hk : k < N)
    (hab : a * (k + 1) = b * (N - k)) (ha : 0 < a) :
    (((n - 1 : ℕ) * b : ℕ) : ℝ) / a = (1 - (((k + 1 : ℕ) : ℝ) - 1) / N)⁻¹ * ((k + 1 : ℕ) / n) := by
  have hab' : (a : ℝ) * (k + 1) = b * ((N : ℝ) - k) := by
    have := congrArg (fun m : ℕ => (m : ℝ)) hab
    push_cast [Nat.cast_sub hk.le] at this
    exact this
  have hN' : (N : ℝ) = n * ((n : ℝ) - 1) := by
    rw [hN]; push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hNk : (0 : ℝ) < N - k := by
    have : (k : ℝ) < N := by exact_mod_cast hk
    linarith
  have hNpos : (0 : ℝ) < N := by
    have : (k : ℝ) < N := by exact_mod_cast hk
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
  have e1 : (1 : ℝ) - ((k : ℝ) + 1 - 1) / N = (N - k) / N := by field_simp; ring
  rw [e1, inv_div]
  rw [div_eq_iff hapos.ne']
  field_simp
  rw [hN'] at hab' ⊢
  nlinarith [hab']

/-- The coefficient `C(N,j-1)(n-1)/C(N,j) = κ_j j / n`. -/
theorem coef1 (n j : ℕ) (hn : 2 ≤ n) (hj : 1 ≤ j) (hjN : j ≤ numPairs n) :
    ((arcFin n j).card : ℝ≥0∞)⁻¹ * (((n - 1 : ℕ) : ℝ≥0∞) * (arcFin n (j - 1)).card) =
      ENNReal.ofReal ((1 - ((j : ℝ) - 1) / numPairs n)⁻¹ * (j / n)) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel, card_arcFin]
  have ha : 0 < (numPairs n).choose (k + 1) := Nat.choose_pos hjN
  rw [← Nat.cast_mul, inv_mul_nat_eq_ofReal _ _ ha]
  congr 1
  exact coef_real n k (numPairs n) _ _ rfl hn (by omega) (Nat.choose_succ_right_eq _ _) ha

theorem coef2 (n j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ numPairs n) :
    ((arcFin n j).card : ℝ≥0∞)⁻¹ * ((arcFin n (j - 1)).card * ((numPairs n - (j - 1) : ℕ) : ℝ≥0∞))
      = j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel, card_arcFin]
  have ha : 0 < (numPairs n).choose (k + 1) := Nat.choose_pos hjN
  rw [← Nat.cast_mul, ← Nat.choose_succ_right_eq, Nat.cast_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast ha.ne') (by simp), one_mul]

theorem sum_II_eq (C : ℝ) (s : Fin n) (S : Finset (Fin n × Fin n)) :
    ∑ x, II C s S x = ∫⁻ w, ∑ x, (hop s ((S, w) : Sample n) x : ℝ≥0∞)
        ∂(Measure.pi fun _ : Fin n × Fin n => unifIco C) := by
  rw [lintegral_finsetSum _ fun x _ => hop_meas_w s x S]; rfl

theorem part9a {C : ℝ} (hC : 0 < C) (hn : 2 ≤ n) (s : Fin n) (j : ℕ) (hj : 1 ≤ j)
    (hjN : j ≤ numPairs n) :
    ∫⁻ g, ∑ x, (g.graph.outDeg x : ℝ≥0∞) * (hop s g x : ℝ≥0∞) ∂(gnm n C j) ≤
      ENNReal.ofReal ((1 - ((j : ℝ) - 1) / numPairs n)⁻¹ * (j / n)) * totalHop n C s (j - 1) := by
  have hmeas : Measurable (fun g : Sample n => ∑ x, (g.graph.outDeg x : ℝ≥0∞) * (hop s g x : ℝ≥0∞)) :=
    Finset.measurable_sum _ fun x _ => (outDeg_meas x).mul (hop_meas s x)
  rw [lintegral_gnm C j _ hmeas]
  have step : ∀ S ∈ arcFin n j, ∫⁻ w, ∑ x, ((Sample.graph ((S, w) : Sample n)).outDeg x : ℝ≥0∞) *
        (hop s ((S, w) : Sample n) x : ℝ≥0∞) ∂(Measure.pi fun _ : Fin n × Fin n => unifIco C) =
      ∑ e ∈ S, II C s S e.1 := fun S hS =>
    int_out C s S (Finset.mem_powersetCard.1 hS).1
  rw [Finset.sum_congr rfl step, reindex j hj]
  rw [← coef1 n j hn hj hjN, mul_assoc, mul_assoc]
  gcongr
  rw [← T_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun S hS => ?_
  rw [← sum_II_eq, ← sum_offDiag_fst]
  calc ∑ e ∈ offDiagPairs n \ S, II C s (insert e S) e.1
      = ∑ e ∈ offDiagPairs n \ S, II C s S e.1 :=
        Finset.sum_congr rfl fun e _ => II_ins_out hC s S e
    _ ≤ ∑ e ∈ offDiagPairs n, II C s S e.1 :=
        Finset.sum_le_sum_of_subset Finset.sdiff_subset

theorem part9b {C : ℝ} (hC : 0 < C) (hn : 2 ≤ n) (s : Fin n) (j : ℕ) (hj : 1 ≤ j)
    (hjN : j ≤ numPairs n) :
    ∫⁻ g, ∑ x, (g.graph.inDeg x : ℝ≥0∞) * (hop s g x : ℝ≥0∞) ∂(gnm n C j) ≤
      ENNReal.ofReal ((1 - ((j : ℝ) - 1) / numPairs n)⁻¹) *
        (ENNReal.ofReal (2 * j / n) * totalHop n C s (j - 1) + (j : ℝ≥0∞)) := by
  have hmeas : Measurable (fun g : Sample n => ∑ x, (g.graph.inDeg x : ℝ≥0∞) * (hop s g x : ℝ≥0∞)) :=
    Finset.measurable_sum _ fun x _ => (inDeg_meas x).mul (hop_meas s x)
  rw [lintegral_gnm C j _ hmeas]
  have step : ∀ S ∈ arcFin n j, ∫⁻ w, ∑ x, ((Sample.graph ((S, w) : Sample n)).inDeg x : ℝ≥0∞) *
        (hop s ((S, w) : Sample n) x : ℝ≥0∞) ∂(Measure.pi fun _ : Fin n × Fin n => unifIco C) =
      ∑ e ∈ S, II C s S e.2 := fun S hS =>
    int_in C s S (Finset.mem_powersetCard.1 hS).1
  rw [Finset.sum_congr rfl step, reindex j hj]
  set κ : ℝ := (1 - ((j : ℝ) - 1) / numPairs n)⁻¹ with hκ
  set A := totalHop n C s (j - 1)
  set c : ℝ≥0∞ := ((arcFin n j).card : ℝ≥0∞)⁻¹
  set m : ℝ≥0∞ := ((n - 1 : ℕ) : ℝ≥0∞)
  set K : ℝ≥0∞ := ((numPairs n - (j - 1) : ℕ) : ℝ≥0∞)
  have inner : ∀ S ∈ arcFin n (j - 1), ∑ e ∈ offDiagPairs n \ S, II C s (insert e S) e.2 ≤
      m * ∑ x, II C s S x + m * ∑ x, II C s S x + K := by
    intro S hS
    obtain ⟨hS1, hS2⟩ := Finset.mem_powersetCard.1 hS
    calc ∑ e ∈ offDiagPairs n \ S, II C s (insert e S) e.2
        ≤ ∑ e ∈ offDiagPairs n \ S, (II C s S e.2 + II C s S e.1 + 1) :=
          Finset.sum_le_sum fun e he => II_ins_in hC s S e he
      _ = ∑ e ∈ offDiagPairs n \ S, II C s S e.2 + ∑ e ∈ offDiagPairs n \ S, II C s S e.1 + K := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_one,
            Finset.card_sdiff_of_subset hS1, card_offDiag, hS2]
      _ ≤ ∑ e ∈ offDiagPairs n, II C s S e.2 + ∑ e ∈ offDiagPairs n, II C s S e.1 + K := by
          gcongr <;> exact Finset.sdiff_subset
      _ = m * ∑ x, II C s S x + m * ∑ x, II C s S x + K := by
          rw [sum_offDiag_fst, sum_offDiag_snd]
  have hsum := Finset.sum_le_sum inner
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  simp_rw [sum_II_eq] at hsum
  rw [T_eq] at hsum
  calc c * ∑ S ∈ arcFin n (j - 1), ∑ e ∈ offDiagPairs n \ S, II C s (insert e S) e.2
      ≤ c * (m * ((arcFin n (j - 1)).card * A) + m * ((arcFin n (j - 1)).card * A) +
          (arcFin n (j - 1)).card * K) := by gcongr
    _ = 2 * (c * (m * (arcFin n (j - 1)).card)) * A + c * ((arcFin n (j - 1)).card * K) := by
          ring
    _ = 2 * ENNReal.ofReal (κ * (j / n)) * A + j := by
          rw [coef1 n j hn hj hjN, coef2 n j hj hjN]
    _ ≤ ENNReal.ofReal κ * (ENNReal.ofReal (2 * j / n) * A + (j : ℝ≥0∞)) := by
          have hκ1 : 1 ≤ κ := by
            rw [hκ]
            apply one_le_inv₀ (by
              have : ((j : ℝ) - 1) / numPairs n < 1 := by
                rw [div_lt_one (by exact_mod_cast (by omega : 0 < numPairs n))]
                have : (j : ℝ) ≤ numPairs n := by exact_mod_cast hjN
                linarith
              linarith) |>.2
            have : 0 ≤ ((j : ℝ) - 1) / numPairs n :=
              div_nonneg (by have : (1 : ℝ) ≤ j := by exact_mod_cast hj
                             linarith) (Nat.cast_nonneg _)
            linarith
          have e2 : κ * (2 * j / n) = 2 * (κ * (j / n)) := by ring
          have h1 : ENNReal.ofReal κ * ENNReal.ofReal (2 * j / n) =
              2 * ENNReal.ofReal (κ * (j / n)) := by
            rw [← ENNReal.ofReal_mul (by linarith), e2, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
            norm_num
          rw [mul_add, ← mul_assoc, h1]
          gcongr
          calc (j : ℝ≥0∞) = 1 * j := (one_mul _).symm
            _ ≤ ENNReal.ofReal κ * j := by
                gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hκ1

end ExactDynamicSSSP.ExpectedUpdate.GEN


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.GEN
open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem fin_arith (J nn A' Aj L E1 E2 : ℝ≥0∞) (hJ0 : J ≠ 0) (hJt : J ≠ ⊤)
    (h1 : E1 ≤ 2 * J / nn * A') (h2 : E2 ≤ 2 * (2 * J / nn * A' + J)) :
    J⁻¹ * (E1 + E2 + J * L * Aj) ≤ 6 * (1 + A' / nn + L * Aj) := by
  calc J⁻¹ * (E1 + E2 + J * L * Aj)
      ≤ J⁻¹ * (2 * J / nn * A' + 2 * (2 * J / nn * A' + J) + J * L * Aj) := by gcongr
    _ = J⁻¹ * (J * (6 * (A' / nn) + 2 + L * Aj)) := by
        simp only [div_eq_mul_inv]; ring
    _ = 6 * (A' / nn) + 2 + L * Aj := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hJ0 hJt, one_mul]
    _ ≤ 6 * (1 + A' / nn + L * Aj) := by
        rw [mul_add, mul_add, mul_one]
        have : (2 : ℝ≥0∞) ≤ 6 := by norm_num
        have h3 : L * Aj ≤ 6 * (L * Aj) := le_mul_of_one_le_left zero_le (by norm_num)
        calc 6 * (A' / nn) + 2 + L * Aj = 2 + 6 * (A' / nn) + L * Aj := by ring
          _ ≤ 6 + 6 * (A' / nn) + 6 * (L * Aj) := by gcongr

theorem ofReal_two_mul_div (j n : ℕ) (hn : 0 < n) :
    ENNReal.ofReal (2 * ((j : ℝ) / n)) = 2 * (j : ℝ≥0∞) / n := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos (by exact_mod_cast hn),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, mul_div_assoc]

theorem cost_split {C : ℝ} (hn : 1 ≤ n) (s : Fin n) (j : ℕ) (hj : 1 ≤ j) :
    ∫⁻ g, ∑ x, ENNReal.ofReal (((g.graph.outDeg x + g.graph.inDeg x : ℕ) : ℝ) + Real.log n) *
        (hop s g x : ℝ≥0∞) ∂(gnm n C j) =
      ∫⁻ g, ∑ x, (g.graph.outDeg x : ℝ≥0∞) * (hop s g x : ℝ≥0∞) ∂(gnm n C j) +
      ∫⁻ g, ∑ x, (g.graph.inDeg x : ℝ≥0∞) * (hop s g x : ℝ≥0∞) ∂(gnm n C j) +
      ENNReal.ofReal (Real.log n) * totalHop n C s j := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hpt : ∀ g : Sample n, ∑ x, ENNReal.ofReal (((g.graph.outDeg x + g.graph.inDeg x : ℕ) : ℝ) +
        Real.log n) * (hop s g x : ℝ≥0∞) =
      ∑ x, (g.graph.outDeg x : ℝ≥0∞) * (hop s g x : ℝ≥0∞) +
      ∑ x, (g.graph.inDeg x : ℝ≥0∞) * (hop s g x : ℝ≥0∞) +
      ENNReal.ofReal (Real.log n) * (((∑ x, hop s g x : ℕ)) : ℝ≥0∞) := by
    intro g
    rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) hlog, ENNReal.ofReal_natCast, Nat.cast_add]
    ring
  simp_rw [hpt]
  have m1 : Measurable (fun g : Sample n => ∑ x, (g.graph.outDeg x : ℝ≥0∞) * (hop s g x : ℝ≥0∞)) :=
    Finset.measurable_sum _ fun x _ => (outDeg_meas x).mul (hop_meas s x)
  have m2 : Measurable (fun g : Sample n => ∑ x, (g.graph.inDeg x : ℝ≥0∞) * (hop s g x : ℝ≥0∞)) :=
    Finset.measurable_sum _ fun x _ => (inDeg_meas x).mul (hop_meas s x)
  have m3 : Measurable (fun g : Sample n => (((∑ x, hop s g x : ℕ)) : ℝ≥0∞)) :=
    (Measurable.of_discrete (f := fun k : ℕ => (k : ℝ≥0∞))).comp
      (Finset.measurable_sum _ fun x _ => hop_measurable s x)
  have m12 : Measurable (fun g : Sample n => ∑ x, (g.graph.outDeg x : ℝ≥0∞) * (hop s g x : ℝ≥0∞) +
      ∑ x, (g.graph.inDeg x : ℝ≥0∞) * (hop s g x : ℝ≥0∞)) := m1.add m2
  rw [lintegral_add_left m12, lintegral_add_left m1, lintegral_const_mul _ m3]
  unfold totalHop
  rw [if_neg (by omega)]

end ExactDynamicSSSP.ExpectedUpdate.GEN

open ExactDynamicSSSP.ExpectedUpdate in
theorem solution (C : ℝ) (hC : 0 < C) :
    (∀ n : ℕ, 3 ≤ n → ∀ (s : Fin n) (j : ℕ), 1 ≤ j → j ≤ numPairs n →
      ∫⁻ g, ∑ x, (g.graph.outDeg x : ℝ≥0∞) * (hop s g x : ℝ≥0∞) ∂(gnm n C j) ≤
          ENNReal.ofReal ((1 - ((j : ℝ) - 1) / numPairs n)⁻¹ * (j / n)) *
            totalHop n C s (j - 1) ∧
      ∫⁻ g, ∑ x, (g.graph.inDeg x : ℝ≥0∞) * (hop s g x : ℝ≥0∞) ∂(gnm n C j) ≤
          ENNReal.ofReal ((1 - ((j : ℝ) - 1) / numPairs n)⁻¹) *
            (ENNReal.ofReal (2 * j / n) * totalHop n C s (j - 1) + (j : ℝ≥0∞))) ∧
    (∀ c : ℝ, 0 < c → ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ n →
      ∀ (s : Fin n) (j : ℕ), 1 ≤ j → (j : ℝ) ≤ c * n → j ≤ numPairs n →
        costFunctional n C s j ≤
          ENNReal.ofReal K * (1 + totalHop n C s (j - 1) / (n : ℝ≥0∞) +
            ENNReal.ofReal (Real.log n / j) * totalHop n C s j)) := by
  refine ⟨fun n hn s j hj hjN =>
    ⟨GEN.part9a hC (by omega) s j hj hjN, GEN.part9b hC (by omega) s j hj hjN⟩, ?_⟩
  intro c hc
  refine ⟨6, by norm_num, ⌈2 * c⌉₊ + 1, ?_⟩
  intro n hn0 hn s j hj hjc hjN
  set κ : ℝ := (1 - ((j : ℝ) - 1) / numPairs n)⁻¹ with hκ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hNcast : (numPairs n : ℝ) = n * ((n : ℝ) - 1) := by
    unfold numPairs; push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hNpos : (0 : ℝ) < numPairs n := by
    rw [hNcast]; have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    nlinarith
  have hc2 : 2 * c ≤ (n : ℝ) - 1 := by
    have h1 : 2 * c ≤ (⌈2 * c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 * c⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn0
    push_cast at h2
    linarith
  have hq : ((j : ℝ) - 1) / numPairs n ≤ 1 / 2 := by
    rw [div_le_iff₀ hNpos, hNcast]
    have : (j : ℝ) ≤ c * n := hjc
    nlinarith
  have hq0 : 0 ≤ ((j : ℝ) - 1) / numPairs n :=
    div_nonneg (by have : (1 : ℝ) ≤ j := by exact_mod_cast hj
                   linarith) hNpos.le
  have hκ2 : κ ≤ 2 := by
    rw [hκ]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact inv_nonneg.2 (by linarith)
  obtain ⟨h9a, h9b⟩ := (⟨GEN.part9a hC (by omega) s j hj hjN, GEN.part9b hC (by omega) s j hj hjN⟩ :
    _ ∧ _)
  have hJ : (j : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have e1 : ENNReal.ofReal (2 * j / n) = 2 * (j : ℝ≥0∞) / n := by
    rw [mul_div_assoc]; exact GEN.ofReal_two_mul_div j n (by omega)
  have hlog : ENNReal.ofReal (Real.log n) = (j : ℝ≥0∞) * ENNReal.ofReal (Real.log n / j) := by
    have hjr : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hjr.le, mul_div_cancel₀ _ hjr.ne']
  unfold costFunctional
  rw [GEN.cost_split (by omega) s j hj, hlog, ENNReal.ofReal_ofNat]
  apply GEN.fin_arith _ _ _ _ _ _ _ hJ (by simp)
  · refine h9a.trans ?_
    gcongr
    rw [← GEN.ofReal_two_mul_div j n (by omega)]
    apply ENNReal.ofReal_le_ofReal
    have : (0 : ℝ) ≤ j / n := div_nonneg (Nat.cast_nonneg _) hnpos.le
    nlinarith
  · refine h9b.trans ?_
    rw [e1]
    gcongr
    calc ENNReal.ofReal κ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hκ2
      _ = 2 := by norm_num
