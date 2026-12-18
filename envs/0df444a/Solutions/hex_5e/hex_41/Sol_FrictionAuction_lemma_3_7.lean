-- Prove2me | solution 1 for FrictionAuction.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:50:36.173612+00:00
-- url     : https://prove2.me/submissions/a7c59036-f37e-45c4-8c55-9bfaca855196

import Definitions.hex_62.hex_3a.Def_FrictionAuction_Market

open FrictionAuction Filter Topology
theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d : M → ℝ) (hp : ∀ j, 0 ≤ p j) (hd : ∀ j, 0 ≤ d j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → ∀ i : N,
      demand mk i (p + ε • d) ⊆ demand mk i p ∧ minDemand mk i (p + ε • d) ⊆ minDemand mk i p := by
  classical
  let P := fun e : ℝ => p + (max e 0) • d
  have hP (e : ℝ) (j : M) : p j ≤ P e j := by
    change p j ≤ p j + max e 0 * d j
    exact le_add_of_nonneg_right (mul_nonneg (le_max_right ..) (hd j))
  have hcont (i : N) (x : M → ℤ) : Continuous (fun e => utility mk i x (P e)) := by
    apply continuous_const.sub
    apply continuous_finsetSum
    intro j _
    apply Continuous.mul _ continuous_const
    apply (mk.q_cont i j).comp_continuous
    · change Continuous (fun e : ℝ => p j + max e 0 * d j)
      fun_prop
    · exact fun e => (hp j).trans (hP e j)
  have hbox (x : M → ℤ) : x ∈ boxFin mk.s ↔ x ∈ box mk.s := by
    simp [boxFin, box, Fintype.mem_piFinset]
  have keep (i : N) (x : M → ℤ) : ∀ᶠ e in 𝓝 (0 : ℝ), x ∈ demand mk i (P e) → x ∈ demand mk i p := by
    by_cases hx : x ∈ demand mk i p
    · exact Eventually.of_forall fun _ _ => hx
    by_cases hb : x ∈ box mk.s
    · obtain ⟨y, hy, hlt⟩ : ∃ y ∈ box mk.s, utility mk i x p < utility mk i y p := by
        by_contra! h
        exact hx ⟨hb,h⟩
      have h0 : P 0 = p := by simp [P]
      have he := (hcont i x).continuousAt.eventually_lt (hcont i y).continuousAt
        (x₀ := 0) (by simpa [h0] using hlt)
      filter_upwards [he] with e he hx'
      exact (he.not_ge (hx'.2 y hy)).elim
    · exact Eventually.of_forall fun _ h => (hb h.1).elim
  have hall : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i : N, ∀ x ∈ boxFin mk.s,
      x ∈ demand mk i (P e) → x ∈ demand mk i p :=
    eventually_all.mpr fun i => (eventually_all_finset _).mpr fun x _ => keep i x
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨δ,hδ,fun e he heδ i => ?_⟩
  have hin := hb (show e ∈ Metric.ball (0 : ℝ) δ by simpa [Real.dist_eq, abs_of_pos he] using heδ)
  have sub : demand mk i (P e) ⊆ demand mk i p := fun x hx => hin i x ((hbox x).2 hx.1) hx
  have eqP : P e = p + e • d := by simp [P, he.le]
  rw [← eqP]
  refine ⟨sub,fun x hx => ⟨sub hx.1,fun y hy hyx => hx.2 y ⟨hy.1,?_⟩ hyx⟩⟩
  intro z hz
  apply (hx.1.2 z hz).trans
  have hb := hy.2 x (sub hx.1).1
  have cost := Finset.sum_nonneg (s := Finset.univ) (fun j _ =>
    mul_nonneg (sub_nonneg.mpr ((mk.q_strictMono i j).monotoneOn (hp j) ((hp j).trans (hP e j)) (hP e j)))
      (sub_nonneg.mpr (show (y j : ℝ) ≤ x j by exact_mod_cast hyx j)))
  unfold utility at *
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib] at cost
  linarith
