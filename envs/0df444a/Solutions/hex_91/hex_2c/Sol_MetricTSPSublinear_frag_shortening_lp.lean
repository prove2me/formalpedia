-- Prove2me | solution 1 for MetricTSPSublinear.frag_shortening_lp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:14:49.138666+00:00
-- url     : https://prove2.me/submissions/13639369-50eb-4446-91a6-7a347d00e006

import Mathlib
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_fc.hex_6e.Def_MetricTSPSublinear_IsAdmissibleFragShortening

open MetricTSPSublinear
open scoped Classical

theorem solution {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) (o : Fin n) (lam r : ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → {e // e ∈ insideEdges E F} → ℝ) (b : ι → ℝ),
      Fintype.card ι = 2 * (insideEdges E F).card + F.card ^ 2 + 2 * F.card ∧
      ∀ t : Sym2 (Fin n) → ℝ, (∀ e, e ∉ insideEdges E F → t e = 0) →
        (IsAdmissibleFragShortening d E F o lam r t ↔ ∀ i, ∑ e, a i e * t e.1 ≤ b i) := by
  set EF := {e // e ∈ insideEdges E F}
  set VF := {v // v ∈ F}
  -- path indicator
  set P : Fin n → Fin n → EF → ℝ := fun u v e => if e.1 ∈ pathEdges E u v then 1 else 0 with hP
  set m : Fin n → ℝ := fun v => if h : (Finset.univ \ F).Nonempty then (Finset.univ \ F).inf' h (d v) else 0
    with hm
  let ι := ((EF ⊕ EF) ⊕ (VF × VF)) ⊕ (VF ⊕ VF)
  let a : ι → EF → ℝ := fun i e => match i with
    | .inl (.inl (.inl f)) => if e = f then -1 else 0
    | .inl (.inl (.inr f)) => if e = f then 1 else 0
    | .inl (.inr (u, v)) => P u.1 v.1 e
    | .inr (.inl v) => if (Finset.univ \ F).Nonempty then P v.1 o e else 0
    | .inr (.inr v) => P v.1 o e
  let b : ι → ℝ := fun i => match i with
    | .inl (.inl (.inl _)) => 0
    | .inl (.inl (.inr f)) => DoublingMST.edgeCost d f.1
    | .inl (.inr (u, v)) => d u.1 v.1
    | .inr (.inl v) => m v.1
    | .inr (.inr _) => lam * r
  refine ⟨ι, inferInstance, a, b, ?_, ?_⟩
  · simp only [ι, Fintype.card_sum, Fintype.card_prod, EF, VF, Fintype.card_coe]
    ring
  intro t ht
  -- tree distances as linear forms
  have htd : ∀ u v, treeDist E t u v = ∑ e : EF, P u v e * t e.1 := by
    intro u v
    unfold treeDist
    calc ∑ e ∈ pathEdges E u v, t e = ∑ e ∈ pathEdges E u v, (if e ∈ insideEdges E F then t e else 0) := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          by_cases h : e ∈ insideEdges E F
          · rw [if_pos h]
          · rw [if_neg h, ht e h]
      _ = ∑ e ∈ insideEdges E F, (if e ∈ pathEdges E u v then t e else 0) := by
          rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_comm]
      _ = ∑ e : EF, P u v e * t e.1 := by
          rw [← Finset.sum_coe_sort (insideEdges E F)]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          simp only [hP]
          split_ifs <;> simp
  have hdelta : ∀ (f : EF) (c : ℝ), ∑ e : EF, (if e = f then c else 0) * t e.1 = c * t f.1 := by
    intro f c
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ f (fun e => c * t e.1)]
    simp
  have hnn : ∀ x y, 0 ≤ d x y := by
    intro x y
    obtain ⟨h0, hs, htr⟩ := hd
    have := htr x y x
    rw [(h0 x x).2 rfl, hs y x] at this; linarith
  have hcost : ∀ e, 0 ≤ DoublingMST.edgeCost d e := by
    intro e
    induction e using Sym2.ind with
    | _ x y => simp only [DoublingMST.edgeCost, Sym2.lift_mk]; exact le_min (hnn x y) (hnn y x)
  have hinE : ∀ e ∈ insideEdges E F, e ∈ E := fun e he => (Finset.mem_filter.mp he).1
  unfold IsAdmissibleFragShortening
  constructor
  · rintro ⟨-, hb, hpair, hout, hdepth⟩ i
    rcases i with ((f | f) | ⟨u, v⟩) | (v | v)
    · show ∑ e : EF, (if e = f then -1 else 0) * t e.1 ≤ 0
      rw [hdelta]; linarith [(hb f.1 (hinE _ f.2)).1]
    · show ∑ e : EF, (if e = f then 1 else 0) * t e.1 ≤ DoublingMST.edgeCost d f.1
      rw [hdelta]; linarith [(hb f.1 (hinE _ f.2)).2]
    · show ∑ e : EF, P u.1 v.1 e * t e.1 ≤ d u.1 v.1
      rw [← htd]; exact hpair u.1 u.2 v.1 v.2
    · show ∑ e : EF, (if (Finset.univ \ F).Nonempty then P v.1 o e else 0) * t e.1 ≤ m v.1
      by_cases hne : (Finset.univ \ F).Nonempty
      · simp only [if_pos hne]
        rw [← htd]
        simp only [hm, dif_pos hne]
        apply Finset.le_inf'
        intro x hx
        exact hout v.1 v.2 x (Finset.mem_sdiff.mp hx).2
      · simp only [if_neg hne, zero_mul, Finset.sum_const_zero, hm, dif_neg hne, le_refl]
    · show ∑ e : EF, P v.1 o e * t e.1 ≤ lam * r
      rw [← htd]; exact hdepth v.1 v.2
  · intro hall
    refine ⟨ht, ?_, ?_, ?_, ?_⟩
    · intro e he
      by_cases hin : e ∈ insideEdges E F
      · have h1 := hall (.inl (.inl (.inl ⟨e, hin⟩)))
        have h2 := hall (.inl (.inl (.inr ⟨e, hin⟩)))
        change ∑ x : EF, (if x = ⟨e, hin⟩ then -1 else 0) * t x.1 ≤ 0 at h1
        change ∑ x : EF, (if x = ⟨e, hin⟩ then 1 else 0) * t x.1 ≤ DoublingMST.edgeCost d e at h2
        rw [hdelta] at h1 h2
        constructor <;> linarith
      · rw [ht e hin]; exact ⟨le_rfl, hcost e⟩
    · intro u hu v hv
      have h := hall (.inl (.inr (⟨u, hu⟩, ⟨v, hv⟩)))
      change ∑ x : EF, P u v x * t x.1 ≤ d u v at h
      rw [htd]; exact h
    · intro v hv x hx
      have hne : (Finset.univ \ F).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩
      have h := hall (.inr (.inl ⟨v, hv⟩))
      change ∑ e : EF, (if (Finset.univ \ F).Nonempty then P v o e else 0) * t e.1 ≤ m v at h
      simp only [if_pos hne, hm, dif_pos hne] at h
      rw [htd]
      exact h.trans (Finset.inf'_le _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩))
    · intro v hv
      have h := hall (.inr (.inr ⟨v, hv⟩))
      change ∑ e : EF, P v o e * t e.1 ≤ lam * r at h
      rw [htd]; exact h
