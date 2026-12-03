-- Prove2me | solution 1 for Arxiv1801_00461.multi_term_model_superposition
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T22:35:12.757807+00:00
-- url     : https://prove2.me/submissions/7a16b828-a8d1-4c2a-a49a-496c9d84167d

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic
import Theorems.hex_39.hex_c9.Thm_Arxiv1801_00461_model_apparent_conductivity_deviation

open MeasureTheory Filter Topology Arxiv1801_00461

private lemma hasHilbert_zero (ω : ℝ) : HasHilbert (fun _ : ℝ => (0 : ℝ)) ω 0 := by
  constructor
  · exact Filter.Eventually.of_forall fun δ => by
      simp only [zero_div]
      exact integrableOn_zero
  · have h : hilbertTrunc (fun _ : ℝ => (0 : ℝ)) ω = fun _ => 0 := by
      ext δ
      unfold hilbertTrunc
      simp only [zero_div, integral_zero, mul_zero]
    rw [h]
    exact tendsto_const_nhds

private lemma hasHilbert_const_mul {f : ℝ → ℝ} {ω v : ℝ} (c : ℝ) (hf : HasHilbert f ω v) :
    HasHilbert (fun a => c * f a) ω (c * v) := by
  constructor
  · filter_upwards [hf.1] with δ hδ
    have hmul := hδ.const_mul c
    refine hmul.congr (Filter.Eventually.of_forall fun a => ?_)
    ring
  · have hlim := hf.2.const_mul c
    refine hlim.congr' ?_
    filter_upwards [hf.1] with δ _
    unfold hilbertTrunc
    have hmul : ∫ a in pvRegion ω δ, c * f a / (a - ω) =
        c * ∫ a in pvRegion ω δ, f a / (a - ω) := by
      rw [← integral_const_mul]
      congr 1 with a
      ring
    rw [hmul]
    ring

private lemma hasHilbert_add {f g : ℝ → ℝ} {ω u v : ℝ}
    (hf : HasHilbert f ω u) (hg : HasHilbert g ω v) :
    HasHilbert (fun a => f a + g a) ω (u + v) := by
  constructor
  · filter_upwards [hf.1, hg.1] with δ h1 h2
    have hsum := h1.add h2
    refine hsum.congr (Filter.Eventually.of_forall fun a => ?_)
    dsimp only [Pi.add_apply]
    ring
  · have hlim := hf.2.add hg.2
    refine hlim.congr' ?_
    filter_upwards [hf.1, hg.1] with δ h1 h2
    unfold hilbertTrunc
    rw [← mul_add, ← integral_add h1 h2]
    congr 1
    congr 1 with a
    ring

private lemma hasHilbert_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (v : ι → ℝ)
    (ω : ℝ) (hf : ∀ i ∈ s, HasHilbert (f i) ω (v i)) :
    HasHilbert (fun a => ∑ i ∈ s, f i a) ω (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasHilbert_zero ω
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hadd := hasHilbert_add hfi hfs
    have hfun : (fun a => f i a + ∑ j ∈ s, f j a) = (fun a => ∑ j ∈ insert i s, f j a) := by
      ext a
      exact (Finset.sum_insert (f := fun j => f j a) hi).symm
    rw [hfun, ← Finset.sum_insert hi] at hadd
    exact hadd

theorem solution {N : ℕ} (eps0 : ℝ) (heps0 : 0 < eps0)
    (kappa x : Fin N → ℝ) (hx1 : ∀ j, -1 < x j) (hx2 : ∀ j, x j < 1) (ω : ℝ) (hω : 0 < ω) :
    HasHilbert (fun a => a * (epsMultiModel eps0 kappa x a - eps0)) ω
      (∑ j, kappaOne (kappa j) (x j) / ω ^ (1 + x j)) := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      HasHilbert (fun a => kappa j * omegaEpsDev eps0 1 (x j) a) ω
        (kappaOne (kappa j) (x j) / ω ^ (1 + x j)) := by
    intro j _
    have hm12 := (model_apparent_conductivity_deviation eps0 1 (x j) heps0 zero_le_one
      (hx1 j) (hx2 j)).2 ω hω
    have hscaled := hasHilbert_const_mul (kappa j) hm12
    have hval : kappa j * (kappaOne 1 (x j) / ω ^ (1 + x j)) =
        kappaOne (kappa j) (x j) / ω ^ (1 + x j) := by
      unfold kappaOne
      ring
    rwa [hval] at hscaled
  have hsum := hasHilbert_finset_sum Finset.univ
    (fun j a => kappa j * omegaEpsDev eps0 1 (x j) a)
    (fun j => kappaOne (kappa j) (x j) / ω ^ (1 + x j)) ω hterm
  have hfun : (fun a => ∑ j : Fin N, kappa j * omegaEpsDev eps0 1 (x j) a) =
      (fun a => a * (epsMultiModel eps0 kappa x a - eps0)) := by
    ext a
    unfold epsMultiModel omegaEpsDev epsModel
    rw [add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rwa [hfun] at hsum
