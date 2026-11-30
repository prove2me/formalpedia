-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.spt_unique_ae
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:47:37.548302+00:00
-- url     : https://prove2.me/submissions/55f667d9-9dbe-437b-8701-37205de03ee1

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel
import Definitions.hex_38.hex_ca.Def_ExactDynamicSSSP_ExpectedUpdate_Graph
import Definitions.hex_9f.hex_e5.Def_ExactDynamicSSSP_ExpectedUpdate_Algorithm
import Theorems.hex_43.hex_45.Thm_ExactDynamicSSSP_ExpectedUpdate_reachable_inv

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

open ExactDynamicSSSP.ExpectedUpdate in
theorem solution {n : ℕ} (C : ℝ) (hC : 0 < C) (s : Fin n) (j : ℕ) :
    ∀ᵐ g ∂(gnm n C j), ∀ par : Fin n → Option (Fin n),
      IsSPT g.graph s par → par = spt g.graph s := by
  filter_upwards [GEN.ae_gnm_goodW hC j] with g hg par hpar
  exact GEN.spt_unique_of_goodW g hg s par hpar
