-- Prove2me | solution 1 for PositivityTheory.jumpWindows.ConjugationOnUnits.rapidFam_span
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:43:58.002422+00:00
-- url     : https://prove2.me/submissions/1e40c43d-cdf1-4f19-bea4-076d6faa776f

import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.ConjugationOnUnits

section
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X))

theorem aux_oadd (v w : X) : orb ρ (v + w) = orb ρ v + orb ρ w := by
  funext M
  show orb ρ (v + w) M = orb ρ v M + orb ρ w M
  unfold PositivityTheory.jumpWindows.orb
  split_ifs
  · rw [map_add]
  · rw [add_zero]

theorem aux_osmul (c : ℂ) (v : X) : orb ρ (c • v) = fun M => c • orb ρ v M := by
  funext M
  unfold PositivityTheory.jumpWindows.orb
  split_ifs
  · rw [map_smul]
  · rw [smul_zero]

variable {V : Type} [NormedAddCommGroup V] {ρ} {𝒢 : Submodule ℂ (V → X)}

theorem aux_gadd {G1 G2 : V → X} (h1 : Good ρ 𝒢 G1) (h2 : Good ρ 𝒢 G2) : Good ρ 𝒢 (G1 + G2) := by
  obtain ⟨c1, r1, D1, m1, d1⟩ := h1
  obtain ⟨c2, r2, D2, m2, d2⟩ := h2
  refine ⟨c1.add c2, fun N => ?_, fun Z => D1 Z + D2 Z, fun Z => 𝒢.add_mem (m1 Z) (m2 Z), fun y => ?_⟩
  · obtain ⟨A, hA⟩ := r1 N
    obtain ⟨B, hB⟩ := r2 N
    refine ⟨A + B, fun y => ?_⟩
    have h0 : (0:ℝ) ≤ (1 + ‖y‖) ^ N := by positivity
    refine (mul_le_mul_of_nonneg_left (norm_add_le (G1 y) (G2 y)) h0).trans ?_
    rw [mul_add]
    exact add_le_add (hA y) (hB y)
  · obtain ⟨E1, e1, f1⟩ := d1 y
    obtain ⟨E2, e2, f2⟩ := d2 y
    refine ⟨E1 + E2, fun Z => ?_, ?_⟩
    · show E1 Z + E2 Z = D1 Z y + D2 Z y
      rw [e1, e2]
    · rw [Pi.add_apply, aux_oadd]
      exact f1.add f2

theorem aux_gzero : Good ρ 𝒢 (0 : V → X) := by
  refine ⟨continuous_const, fun N => ⟨0, fun y => by simp⟩, 0, fun _ => 𝒢.zero_mem, fun y => ⟨0, fun _ => rfl, ?_⟩⟩
  have : orb ρ ((0 : V → X) y) = fun _ => 0 := by
    funext M
    unfold PositivityTheory.jumpWindows.orb
    split_ifs
    · exact map_zero _
    · rfl
  rw [this]
  exact hasFDerivAt_const _ _

theorem aux_gsmul (c : ℂ) {G : V → X} (h : Good ρ 𝒢 G) : Good ρ 𝒢 (c • G) := by
  obtain ⟨c1, r1, D1, m1, d1⟩ := h
  refine ⟨c1.const_smul c, fun N => ?_, fun Z => c • D1 Z, fun Z => 𝒢.smul_mem c (m1 Z), fun y => ?_⟩
  · obtain ⟨A, hA⟩ := r1 N
    refine ⟨‖c‖ * A, fun y => ?_⟩
    show (1 + ‖y‖) ^ N * ‖c • G y‖ ≤ _
    rw [norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hA y) (norm_nonneg _)
  · obtain ⟨E1, e1, f1⟩ := d1 y
    refine ⟨c • E1, fun Z => ?_, ?_⟩
    · show c • E1 Z = c • D1 Z y
      rw [e1]
    · rw [Pi.smul_apply, aux_osmul]
      exact f1.const_smul c
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.ConjugationOnUnits
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (ρ : GL (Fin a) (ι → ℂ) →* (X →L[ℂ] X)) {V : Type} [NormedAddCommGroup V]
variable {ρ} {𝒢 : Submodule ℂ (V → X)}
theorem _root_.solution {s : Set (V → X)} (h : ∀ G ∈ s, Good ρ (Submodule.span ℂ s) G) :
    RapidFam ρ (Submodule.span ℂ s)  := by
  intro G hG
  show Good ρ (Submodule.span ℂ s) G
  induction hG using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact aux_gzero
  | add x y _ _ hx hy => exact aux_gadd hx hy
  | smul c x _ hx => exact aux_gsmul c hx

