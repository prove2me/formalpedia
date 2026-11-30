-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.integral_flow_assignment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:35:42.443875+00:00
-- url     : https://prove2.me/submissions/8adc5c23-79e7-4f61-a8c3-080a467c8cc4

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace IFA

variable {n m : ℕ}

lemma ite_inst {α : Type} {c : Prop} (i1 i2 : Decidable c) (a b : α) :
    @ite α c i1 a b = @ite α c i2 a b := by
  cases i1 <;> cases i2 <;> first | rfl | contradiction

lemma iteF {α : Type} (i : Decidable False) (a b : α) : @ite α False i a b = b := by
  cases i with
  | isFalse _ => rfl
  | isTrue h => exact h.elim

lemma balance_eq {V : Type} [Fintype V] [DecidableEq V] (H : Network V (V × V))
    (adj : V → V → Prop)
    (hH : H.graph = ⟨Prod.fst, Prod.snd, Finset.univ.filter (fun a => adj a.1 a.2)⟩)
    (g : V × V → ℝ) (v : V) :
    balance H g v = (∑ u, if adj u v then g (u, v) else 0) -
      ∑ w, if adj v w then g (v, w) else 0 := by
  unfold balance
  rw [hH]
  simp only [Finset.filter_filter, Finset.sum_filter]
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · rw [Fintype.sum_prod_type]
    simp only
    rw [Finset.sum_eq_single v]
    · apply Finset.sum_congr rfl; intro w _; simp
    · intro b _ hb
      apply Finset.sum_eq_zero; intro w _; simp [hb]
    · simp

lemma warm_graph (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ) :
    (warmNetwork G r T q).graph =
      ⟨Prod.fst, Prod.snd, Finset.univ.filter (fun a => warmAdj G r T a.1 a.2)⟩ := by
  unfold warmNetwork; congr

section
variable (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
  (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g)
include hg

lemma bal_s (v : {v : Fin n // v ≠ r}) :
    ∑ e ∈ G.arcs.filter (fun e => G.head e = v.val),
      g (.inl v, .inr (.inl e)) = 1 := by
  have h := hg.2.2 (.inl v)
  rw [balance_eq _ _ (warm_graph G r T q)] at h
  simp only [warmNetwork] at h
  simp only [Fintype.sum_sum_type] at h
  simp only [warmAdj] at h
  simp at h
  rw [← h, Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.subset_univ G.arcs)]
  · apply Finset.sum_congr rfl; intro e he; simp [he]
  · intro e _ he; simp [he]

lemma bal_y (e : Fin m) :
    ∑ f : {f : Fin m // f ∈ T}, (if e ∈ G.arcs ∧ f.val ∈ pathEdges G T e then
        g (.inr (.inl e), .inr (.inr f)) else 0) =
      ∑ v : {v : Fin n // v ≠ r}, (if e ∈ G.arcs ∧ G.head e = v.val then
        g (.inl v, .inr (.inl e)) else 0) := by
  have h := hg.2.2 (.inr (.inl e))
  rw [balance_eq _ _ (warm_graph G r T q)] at h
  simp only [warmNetwork] at h
  simp only [Fintype.sum_sum_type] at h
  simp only [warmAdj] at h
  simp at h
  rw [sub_eq_zero] at h
  convert h.symm using 2
  all_goals first | exact ite_inst _ _ _ _ | exact Finset.univ_eq_attach T

lemma bal_t (f : {f : Fin m // f ∈ T}) :
    ∑ e : Fin m, (if e ∈ G.arcs ∧ f.val ∈ pathEdges G T e then
        g (.inr (.inl e), .inr (.inr f)) else 0) = 1 := by
  have h := hg.2.2 (.inr (.inr f))
  rw [balance_eq _ _ (warm_graph G r T q)] at h
  simp only [warmNetwork] at h
  simp only [Fintype.sum_sum_type] at h
  simp only [warmAdj] at h
  simp at h
  convert h using 3
  exact ite_inst _ _ _ _

end

lemma proj_eq (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
    (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g)
    (e : Fin m) :
    warmProjection G r T g e = ∑ v : {v : Fin n // v ≠ r},
      (if e ∈ G.arcs ∧ G.head e = v.val then g (.inl v, .inr (.inl e)) else 0) := by
  unfold warmProjection
  by_cases h : G.head e ≠ r
  · rw [dif_pos h, Finset.sum_eq_single ⟨G.head e, h⟩]
    · by_cases he : e ∈ G.arcs
      · simp [he]
      · rw [if_neg (by tauto)]
        apply hg.2.1
        rw [warm_graph]
        intro hmem
        rw [Finset.mem_filter] at hmem
        exact he hmem.2.1
    · intro b _ hb
      rw [if_neg]
      rintro ⟨_, h2⟩
      exact hb (Subtype.ext h2.symm)
    · simp
  · rw [dif_neg h]
    symm
    apply Finset.sum_eq_zero
    intro v _
    rw [if_neg]
    rintro ⟨_, h2⟩
    exact v.2 (h2 ▸ (not_not.mp h))

lemma sum01 {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hs : ∑ i, x i = 1) : ∃! i, x i = 1 := by
  have hnn : ∀ i, 0 ≤ x i := fun i => by rcases hx i with h | h <;> rw [h] <;> norm_num
  obtain ⟨i, hi⟩ : ∃ i, x i = 1 := by
    by_contra hc
    push_neg at hc
    have : ∑ i, x i = 0 := Finset.sum_eq_zero (fun i _ => (hx i).resolve_right (hc i))
    linarith
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hne
  have : x j + x i ≤ ∑ k, x k := by
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hnn k)
  linarith

lemma sum01_le {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (hx : ∀ i, x i = 0 ∨ x i = 1)
    {i j : ι} (hij : i ≠ j) (hi : x i = 1) (hj : x j = 1) : 2 ≤ ∑ k, x k := by
  have hnn : ∀ i, 0 ≤ x i := fun i => by rcases hx i with h | h <;> rw [h] <;> norm_num
  have : x i + x j ≤ ∑ k, x k := by
    rw [← Finset.sum_pair hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hnn k)
  linarith

lemma ite01 {c : Prop} [Decidable c] {y : ℝ} (hy : y = 0 ∨ y = 1) :
    (if c then y else 0) = 0 ∨ (if c then y else 0) = 1 := by
  split_ifs
  · exact hy
  · exact Or.inl rfl

theorem main (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
    (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g)
    (hint : ∀ a, g a = 0 ∨ g a = 1) :
    ∃ (R : Finset (Fin m)) (σ : {f // f ∈ T} → Fin m),
      R ⊆ G.arcs ∧ (∀ a ∈ R, G.head a ≠ r) ∧ (∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v) ∧
      Function.Injective σ ∧ (∀ e ∈ R, ∃ f, σ f = e) ∧
      (∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) ∧
      warmProjection G r T g = incidence R := by
  set P := warmProjection G r T g with hPdef
  have hP01 : ∀ e, P e = 0 ∨ P e = 1 := by
    intro e; rw [hPdef]; unfold warmProjection; split_ifs
    · exact hint _
    · exact Or.inl rfl
  have hPe : ∀ e, P e = ∑ v : {v : Fin n // v ≠ r},
      (if e ∈ G.arcs ∧ G.head e = v.val then g (.inl v, .inr (.inl e)) else 0) :=
    fun e => proj_eq G r T q g hg e
  have hParc : ∀ e, P e = 1 → e ∈ G.arcs := by
    intro e he
    by_contra hna
    have : P e = 0 := by
      rw [hPe]; apply Finset.sum_eq_zero; intro v _; rw [if_neg (fun h => hna h.1)]
    linarith
  have hProot : ∀ e, P e = 1 → G.head e ≠ r := by
    intro e he hr
    have : P e = 0 := by rw [hPdef]; unfold warmProjection; rw [dif_neg (not_not.2 hr)]
    linarith
  let R : Finset (Fin m) := Finset.univ.filter (fun e => P e = 1)
  have hmemR : ∀ e, e ∈ R ↔ P e = 1 := fun e => by simp [R]

  let X : {f // f ∈ T} → Fin m → ℝ := fun f e =>
    if e ∈ G.arcs ∧ f.val ∈ pathEdges G T e then g (.inr (.inl e), .inr (.inr f)) else 0
  have hX01 : ∀ f e, X f e = 0 ∨ X f e = 1 := fun f e => ite01 (hint _)
  have hXs : ∀ f, ∑ e, X f e = 1 := fun f => bal_t G r T q g hg f
  choose σ hσ hσu using fun f => sum01 (X f) (hX01 f) (hXs f)
  have hσc : ∀ f, σ f ∈ G.arcs ∧ f.val ∈ pathEdges G T (σ f) := by
    intro f
    have h := hσ f
    simp only [X] at h
    split_ifs at h with hc
    · exact hc
    · norm_num at h

  have hY : ∀ e, ∑ f, X f e = P e := fun e => by rw [hPe]; exact bal_y G r T q g hg e
  have hσR : ∀ f, σ f ∈ R := by
    intro f
    rw [hmemR]
    have hge : X f (σ f) ≤ ∑ f', X f' (σ f) :=
      Finset.single_le_sum (f := fun f' => X f' (σ f))
        (fun f' _ => by rcases hX01 f' (σ f) with h | h <;> rw [h] <;> norm_num) (Finset.mem_univ f)
    rw [hY, hσ f] at hge
    rcases hP01 (σ f) with h | h <;> [linarith; exact h]
  refine ⟨R, σ, fun e he => hParc e ((hmemR e).1 he), fun a ha => hProot a ((hmemR a).1 ha),
    ?_, ?_, ?_, fun f => ⟨hσR f, (hσc f).2⟩, ?_⟩
  · intro v hv
    let Y : Fin m → ℝ := fun e =>
      if e ∈ G.arcs ∧ G.head e = v then g (.inl ⟨v, hv⟩, .inr (.inl e)) else 0
    have hYs : ∑ e, Y e = 1 := by
      rw [← bal_s G r T q g hg ⟨v, hv⟩, Finset.sum_filter,
        ← Finset.sum_subset (Finset.subset_univ G.arcs)]
      · apply Finset.sum_congr rfl; intro e he; simp [Y, he]
      · intro e _ he; simp [Y, he]
    have hYP : ∀ e, Y e = 1 ↔ (P e = 1 ∧ G.head e = v) := by
      intro e
      constructor
      · intro h
        simp only [Y] at h
        split_ifs at h with hc
        · refine ⟨?_, hc.2⟩
          rw [hPdef]; unfold warmProjection
          have hne : G.head e ≠ r := hc.2 ▸ hv
          rw [dif_pos hne]
          have hsv : (⟨G.head e, hne⟩ : {v : Fin n // v ≠ r}) = ⟨v, hv⟩ := Subtype.ext hc.2
          rw [hsv]; exact h
        · norm_num at h
      · rintro ⟨h1, h2⟩
        simp only [Y]
        rw [if_pos ⟨hParc e h1, h2⟩]
        have hne : G.head e ≠ r := h2 ▸ hv
        rw [hPdef] at h1; unfold warmProjection at h1
        rw [dif_pos hne] at h1
        have hsv : (⟨G.head e, hne⟩ : {v : Fin n // v ≠ r}) = ⟨v, hv⟩ := Subtype.ext h2
        rw [hsv] at h1; exact h1
    obtain ⟨a, ha, hau⟩ := sum01 Y (fun e => ite01 (hint _)) hYs
    refine ⟨a, ⟨(hmemR a).2 ((hYP a).1 ha).1, ((hYP a).1 ha).2⟩, fun b hb => ?_⟩
    exact hau b ((hYP b).2 ⟨(hmemR b).1 hb.1, hb.2⟩)
  · intro f f' h
    by_contra hne
    have h2 := sum01_le (fun f'' => X f'' (σ f)) (fun f'' => hX01 f'' (σ f)) hne (hσ f)
      (show X f' (σ f) = 1 by rw [h]; exact hσ f')
    rw [hY] at h2
    rcases hP01 (σ f) with h3 | h3 <;> rw [h3] at h2 <;> norm_num at h2
  · intro e he
    have h1 : ∑ f, X f e = 1 := by rw [hY]; exact (hmemR e).1 he
    obtain ⟨f, hf, _⟩ := sum01 (fun f => X f e) (fun f => hX01 f e) h1
    exact ⟨f, (hσu f e hf).symm⟩
  · funext e
    unfold incidence
    by_cases he : e ∈ R
    · rw [if_pos he]; exact (hmemR e).1 he
    · rw [if_neg he]
      rcases hP01 e with h | h
      · exact h
      · exact absurd ((hmemR e).2 h) he

end IFA

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (q : Fin m → ℝ)
    (g : (WarmNode r T × WarmNode r T) → ℝ) (hg : DemandFlow (warmNetwork G r T q) g)
    (hint : ∀ a, g a = 0 ∨ g a = 1) :
    ∃ (R : Finset (Fin m)) (σ : {f // f ∈ T} → Fin m),
      R ⊆ G.arcs ∧ (∀ a ∈ R, G.head a ≠ r) ∧ (∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v) ∧
      Function.Injective σ ∧ (∀ e ∈ R, ∃ f, σ f = e) ∧
      (∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) ∧
      warmProjection G r T g = incidence R :=
  IFA.main G r T q g hg hint
