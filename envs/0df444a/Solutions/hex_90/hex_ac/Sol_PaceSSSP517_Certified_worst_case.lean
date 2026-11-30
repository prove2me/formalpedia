-- Prove2me | solution 1 for PaceSSSP517.Certified.worst_case
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:37:16.003898+00:00
-- url     : https://prove2.me/submissions/ec8b3a0e-6096-4223-97b3-3838a3b52829

import Theorems.hex_b0.hex_9b.Thm_PaceSSSP517_Certified_markov_union
import Theorems.hex_6a.hex_9d.Thm_PaceSSSP517_Certified_sampling
import Theorems.hex_d2.hex_29.Thm_PaceSSSP517_Certified_size_round
import Theorems.hex_39.hex_2c.Thm_PaceSSSP517_Certified_sample_support
import Theorems.hex_e8.hex_b2.Thm_PaceSSSP517_Certified_deterministic_core
import Theorems.hex_6e.hex_85.Thm_PaceSSSP517_Certified_peak_bound
import Definitions.hex_72.hex_80.Def_PaceSSSP517_Certified_Resources
set_option autoImplicit false
open scoped ENNReal NNReal
open Classical
namespace PaceSSSP517.Certified
theorem wc_prob_compl {γ : Type*} (p : PMF γ) (s : Set γ) :
    p.toOuterMeasure sᶜ = 1 - p.toOuterMeasure s := by
  have h : p.toOuterMeasure s + p.toOuterMeasure sᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    simp only [Set.indicator_self_add_compl_apply]
    exact PMF.tsum_coe p
  have hfin : p.toOuterMeasure s ≠ ⊤ := by
    intro htop; rw [htop, top_add] at h; exact ENNReal.top_ne_one h
  exact ENNReal.eq_sub_of_add_eq hfin (by rw [add_comm]; exact h)
theorem wc_traj_append {n : ℕ} (G : WeightedGraph n) (H : Finset (Edge n)) (s₀ : Fin n)
    (k : ℕ) (ε : ℝ) (Fs : List (Finset (Edge n))) (F : Finset (Edge n)) :
    trajectory G H s₀ k ε (Fs ++ [F]) = advance G H s₀ k ε (trajectory G H s₀ k ε Fs) F := by
  simp [trajectory, List.foldl_append]
theorem wc_take_append {α : Type*} (Fs : List α) (F : α) (i : ℕ) (hi : i ≤ Fs.length) :
    (Fs ++ [F]).take i = Fs.take i := List.take_append_of_le_length hi
theorem wc_getD_append_lt {α : Type*} (Fs : List α) (F d : α) (i : ℕ) (hi : i < Fs.length) :
    (Fs ++ [F]).getD i d = Fs.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
theorem wc_getD_append_eq {α : Type*} (Fs : List α) (F d : α) :
    (Fs ++ [F]).getD Fs.length d = F := by
  simp [List.getD_eq_getElem?_getD]
def wcSupp {n : ℕ} (G : WeightedGraph n) (a : State n) (F : Finset (Edge n)) : Prop :=
  F ⊆ G.edges ∧ ∀ e ∈ G.edges,
    (1 ≤ a.rate * edgeWeight G a e / a.Q → e ∈ F) ∧
    (a.rate * edgeWeight G a e / a.Q ≤ 0 → e ∉ F)
theorem wc_supp_prob {n : ℕ} (G : WeightedGraph n) (a : State n) :
    probability (sampleLaw G a) {F | ¬ wcSupp G a F} = 0 := by
  unfold probability
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro F hF hbad
  apply hbad
  have h := sample_support (inclusion G a) _ G.edges.toList F hF
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa using h1, fun e he => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · apply h2 e (Finset.mem_toList.mpr he)
    apply NNReal.eq
    show max 0 (min 1 (a.rate * edgeWeight G a e / a.Q)) = ((1 : ℝ≥0) : ℝ)
    rw [min_eq_left hx]; simp
  · apply h3 e (Finset.mem_toList.mpr he)
    apply NNReal.eq
    show max 0 (min 1 (a.rate * edgeWeight G a e / a.Q)) = ((0 : ℝ≥0) : ℝ)
    rw [min_eq_right (le_trans hx zero_le_one)]; simpa using hx
end PaceSSSP517.Certified
open PaceSSSP517.Certified in
theorem solution (A : SpannerRoutine) (C_H : ℝ) (hA : SpannerInterface A C_H) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (n k : ℕ) (ε : ℝ) (G : WeightedGraph n) (s₀ : Fin n)
        (σ : List (Edge n)),
        Parameters n k ε → Connected G.edges → StreamOf G σ →
        let H := spannerOutput A G k ε σ
        let Rwc := roundCap k ε
        ENNReal.ofReal (1 - (Rwc : ℝ) * ((n : ℝ)^n)⁻¹ -
          (Rwc : ℝ) * Real.exp (-budget n k ε / 3)) ≤
        probability (runLaw G H s₀ k ε Rwc)
          {ts |
              (∀ e ∈ G.edges, failureCount G ts e ≤ 6 * k) ∧
              1 ≤ ts.length ∧ ts.length ≤ roundCap k ε ∧ stopped ts ∧
              (∃ t, ts.getLast? = some t ∧
                t.tree ⊆ G.edges ∧ Connected t.tree ∧ t.tree.card + 1 = n ∧
                ∀ x, edistance G G.edges s₀ x ≠ ⊤ ∧
                  (∃ p, IsWalk G.edges s₀ x p ∧ pathCost G p = distance G G.edges s₀ x) ∧
                  distance G G.edges s₀ x ≤ t.d x ∧
                  t.d x ≤ (1 + ε) * distance G G.edges s₀ x ∧
                  edistance G t.tree s₀ x = ENNReal.ofReal (t.d x)) ∧
              Vcount G ts ≤ G.edges.card ∧ (Vcount G ts : ℝ) ≤ ts.length * budget n k ε / 2 ∧
              (∀ orders : ℕ → List (Edge n), (∀ r, StreamOf G (orders r)) →
                (peakWords G H k ε (spannerPeak A G k ε σ) orders ts : ℝ) ≤
                  C₁ * (budget n k ε + ts.length * n + Vcount G ts) ∧
                (peakWords G H k ε (spannerPeak A G k ε σ) orders ts : ℝ) ≤
                  C₂ * (ε⁻¹^2 * (k : ℝ)^3 * (n : ℝ)^(1 + 1/(k : ℝ)) * Real.log n)) ∧
              passCount ts = 2 * ts.length + 1          } := by
  classical
  obtain ⟨hCH, hAint⟩ := hA
  obtain ⟨C₁, C₂, hC₁, hC₂, hpeak⟩ := peak_bound C_H hCH
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro n k ε G s₀ σ hpar hconn hstream H Rwc
  obtain ⟨hspan, hHcard, hHpeak⟩ := hAint n k ε G σ hpar hconn hstream
  let Good : List (Finset (Edge n)) → Prop := fun Fs => ∀ i < Fs.length,
      (∀ t ∈ (trajectory G H s₀ k ε (Fs.take i)).rounds, t.stopping = false) →
      violatingWeight G (trajectory G H s₀ k ε (Fs.take i))
          (freshProfile G H s₀ (trajectory G H s₀ k ε (Fs.take i)) (Fs.getD i ∅)) ≤
        2 * theta n k ε * (trajectory G H s₀ k ε (Fs.take i)).Q ∧
      (((Fs.getD i ∅) ∩ G.edges).card : ℝ) ≤ 2 * budget n k ε
  let Inv : ℕ → State n → Prop := fun r a => ∃ Fs : List (Finset (Edge n)),
      Fs.length = r ∧ a = trajectory G H s₀ k ε Fs ∧ SampleTrace G H s₀ k ε Fs ∧ Good Fs
  let x : ℝ := ((n : ℝ)^n)⁻¹
  let y : ℝ := Real.exp (-budget n k ε / 3)
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  let δ : ℝ≥0∞ := ENNReal.ofReal x + ENNReal.ofReal y
  have hInv0 : Inv 0 (initial G k ε) :=
    ⟨[], rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have hstep : ∀ r a, Inv r a →
      probability (sampleLaw G a) {b | ¬ Inv (r + 1) (advance G H s₀ k ε a b)} ≤ δ := by
    rintro r a ⟨Fs, hlen, rfl, hST, hGood⟩
    set a := trajectory G H s₀ k ε Fs with ha_def
    have hpres : ∀ F, wcSupp G a F →
        ((∀ t ∈ a.rounds, t.stopping = false) →
          violatingWeight G a (freshProfile G H s₀ a F) ≤ 2 * theta n k ε * a.Q ∧
          ((F ∩ G.edges).card : ℝ) ≤ 2 * budget n k ε) →
        Inv (r + 1) (advance G H s₀ k ε a F) := by
      intro F hsupp hgoodF
      refine ⟨Fs ++ [F], by simp [hlen], (wc_traj_append G H s₀ k ε Fs F).symm, ?_, ?_⟩
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · rw [wc_take_append Fs F i hi.le, wc_getD_append_lt Fs F ∅ i hi]
          exact hST i hi
        · subst hi
          rw [wc_take_append Fs F _ le_rfl, List.take_length, wc_getD_append_eq]
          exact hsupp
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · rw [wc_take_append Fs F i hi.le, wc_getD_append_lt Fs F ∅ i hi]
          exact hGood i hi
        · subst hi
          rw [wc_take_append Fs F _ le_rfl, List.take_length, wc_getD_append_eq]
          exact hgoodF
    by_cases hns : ∀ t ∈ a.rounds, t.stopping = false
    · have hpre : PreHistory G H s₀ k ε a := ⟨Fs, hST, rfl, hns⟩
      have hW := sampling n k ε G H s₀ hpar hconn hspan a hpre
      have hS := size_round n k ε G H s₀ hpar hconn hspan a hpre
      have hsub : {b | ¬ Inv (r + 1) (advance G H s₀ k ε a b)} ⊆
          {F | ¬ wcSupp G a F} ∪
          ({F | violatingWeight G a (freshProfile G H s₀ a F) ≤ 2 * theta n k ε * a.Q ∧
              fraction G a (freshProfile G H s₀ a F) ≤ 2 * theta n k ε}ᶜ ∪
           {F | 2 * budget n k ε < ((F ∩ G.edges).card : ℝ)}) := by
        intro F hF
        by_contra hc
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff, not_or, not_not,
          not_lt] at hc
        exact hF (hpres F hc.1 (fun _ => ⟨hc.2.1.1, hc.2.2⟩))
      have hWc : probability (sampleLaw G a)
          {F | violatingWeight G a (freshProfile G H s₀ a F) ≤ 2 * theta n k ε * a.Q ∧
              fraction G a (freshProfile G H s₀ a F) ≤ 2 * theta n k ε}ᶜ ≤ ENNReal.ofReal x := by
        unfold probability at hW ⊢
        rw [wc_prob_compl]
        calc 1 - (sampleLaw G a).toOuterMeasure _ ≤ 1 - ENNReal.ofReal (1 - x) :=
              tsub_le_tsub_left hW _
          _ ≤ ENNReal.ofReal x := by
              rw [ENNReal.ofReal_sub _ hx0, ENNReal.ofReal_one]
              exact tsub_tsub_le_tsub_add.trans (by simp)
      calc probability (sampleLaw G a) {b | ¬ Inv (r + 1) (advance G H s₀ k ε a b)}
          ≤ probability (sampleLaw G a) ({F | ¬ wcSupp G a F} ∪
              ({F | violatingWeight G a (freshProfile G H s₀ a F) ≤ 2 * theta n k ε * a.Q ∧
                fraction G a (freshProfile G H s₀ a F) ≤ 2 * theta n k ε}ᶜ ∪
               {F | 2 * budget n k ε < ((F ∩ G.edges).card : ℝ)})) :=
            (sampleLaw G a).toOuterMeasure.mono hsub
        _ ≤ probability (sampleLaw G a) {F | ¬ wcSupp G a F} +
            (probability (sampleLaw G a)
              {F | violatingWeight G a (freshProfile G H s₀ a F) ≤ 2 * theta n k ε * a.Q ∧
                fraction G a (freshProfile G H s₀ a F) ≤ 2 * theta n k ε}ᶜ +
             probability (sampleLaw G a) {F | 2 * budget n k ε < ((F ∩ G.edges).card : ℝ)}) := by
            unfold probability
            exact (MeasureTheory.measure_union_le _ _).trans (add_le_add le_rfl (MeasureTheory.measure_union_le _ _))
        _ ≤ 0 + (ENNReal.ofReal x + ENNReal.ofReal y) := by
            rw [wc_supp_prob]
            exact add_le_add le_rfl (add_le_add hWc hS)
        _ = δ := zero_add _
    · have hsub : {b | ¬ Inv (r + 1) (advance G H s₀ k ε a b)} ⊆ {F | ¬ wcSupp G a F} := by
        intro F hF hsupp
        exact hF (hpres F hsupp (fun h => absurd h hns))
      calc probability (sampleLaw G a) {b | ¬ Inv (r + 1) (advance G H s₀ k ε a b)}
          ≤ probability (sampleLaw G a) {F | ¬ wcSupp G a F} :=
            (sampleLaw G a).toOuterMeasure.mono hsub
        _ = 0 := wc_supp_prob G a
        _ ≤ δ := zero_le
  have hmk := markov_union (initial G k ε) (sampleLaw G) (advance G H s₀ k ε)
    (virtualLaw G H s₀ k ε) rfl (fun r => rfl) Inv δ hInv0 hstep Rwc
  set E := {ts : List (Round n) |
              (∀ e ∈ G.edges, failureCount G ts e ≤ 6 * k) ∧
              1 ≤ ts.length ∧ ts.length ≤ roundCap k ε ∧ stopped ts ∧
              (∃ t, ts.getLast? = some t ∧
                t.tree ⊆ G.edges ∧ Connected t.tree ∧ t.tree.card + 1 = n ∧
                ∀ x, edistance G G.edges s₀ x ≠ ⊤ ∧
                  (∃ p, IsWalk G.edges s₀ x p ∧ pathCost G p = distance G G.edges s₀ x) ∧
                  distance G G.edges s₀ x ≤ t.d x ∧
                  t.d x ≤ (1 + ε) * distance G G.edges s₀ x ∧
                  edistance G t.tree s₀ x = ENNReal.ofReal (t.d x)) ∧
              Vcount G ts ≤ G.edges.card ∧ (Vcount G ts : ℝ) ≤ ts.length * budget n k ε / 2 ∧
              (∀ orders : ℕ → List (Edge n), (∀ r, StreamOf G (orders r)) →
                (peakWords G H k ε (spannerPeak A G k ε σ) orders ts : ℝ) ≤
                  C₁ * (budget n k ε + ts.length * n + Vcount G ts) ∧
                (peakWords G H k ε (spannerPeak A G k ε σ) orders ts : ℝ) ≤
                  C₂ * (ε⁻¹^2 * (k : ℝ)^3 * (n : ℝ)^(1 + 1/(k : ℝ)) * Real.log n)) ∧
              passCount ts = 2 * ts.length + 1} with hE
  have hinc : {a | Inv Rwc a} ⊆ (fun a : State n => execution a.rounds) ⁻¹' E := by
    rintro a ⟨Fs, hlen, rfl, hST, hGood⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      deterministic_core n k ε G H s₀ hpar hconn hspan Fs hST hlen hGood
    refine ⟨h1, h2, h3, h4, h5, h6, h7, fun orders _ => ?_, rfl⟩
    exact hpeak n k ε G H (spannerPeak A G k ε σ) _ hpar hHcard hHpeak h2 h3 h7 h8 orders
  have hprob : probability (runLaw G H s₀ k ε Rwc) E ≥ 1 - (Rwc : ℝ≥0∞) * δ := by
    unfold probability runLaw
    rw [PMF.toOuterMeasure_map_apply]
    have hmono : (virtualLaw G H s₀ k ε Rwc).toOuterMeasure {a | Inv Rwc a} ≤
        (virtualLaw G H s₀ k ε Rwc).toOuterMeasure ((fun a : State n => execution a.rounds) ⁻¹' E) :=
      (virtualLaw G H s₀ k ε Rwc).toOuterMeasure.mono hinc
    have hc : (virtualLaw G H s₀ k ε Rwc).toOuterMeasure {a | Inv Rwc a} =
        1 - (virtualLaw G H s₀ k ε Rwc).toOuterMeasure {a | ¬ Inv Rwc a} := by
      have := wc_prob_compl (virtualLaw G H s₀ k ε Rwc) {a | ¬ Inv Rwc a}
      have hcc : ({a | ¬ Inv Rwc a}ᶜ : Set (State n)) = {a | Inv Rwc a} := by
        ext a; simp
      rw [hcc] at this; exact this
    refine le_trans ?_ hmono
    rw [hc]
    exact tsub_le_tsub_left hmk _
  have hδ : (Rwc : ℝ≥0∞) * δ = ENNReal.ofReal ((Rwc : ℝ) * x + (Rwc : ℝ) * y) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_add]
  calc ENNReal.ofReal (1 - (Rwc : ℝ) * ((n : ℝ)^n)⁻¹ - (Rwc : ℝ) * Real.exp (-budget n k ε / 3))
      = ENNReal.ofReal (1 - ((Rwc : ℝ) * x + (Rwc : ℝ) * y)) := by congr 1; ring
    _ = 1 - (Rwc : ℝ≥0∞) * δ := by
        rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, hδ]
    _ ≤ probability (runLaw G H s₀ k ε Rwc) E := hprob
