-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.mechanism_psi_pos_of_exists_pos
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T06:56:39.31657+00:00
-- url     : https://prove2.me/submissions/dc7bd2bb-b4eb-44a3-aec1-867ec99c4205

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_63.hex_66.Thm_Kyprianou_Ch10_Draft_guard_mechanism_psi_at_zero
import Theorems.hex_84.hex_61.Thm_Kyprianou_Ch10_Grey_positive_root_iff_supercritical
import Theorems.hex_6c.hex_87.Thm_Kyprianou_Ch10_Grey_largest_mechanism_root_exists_and_tail_positive
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)
-- CARD-PREAMBLE-END

namespace Kyprianou.Ch10.Round17
/-- No killing means the mechanism vanishes at the origin. -/
lemma psi_zero_of_no_killing (T : Mechanism.Parameters) (hk : T.killing = 0) :
    Mechanism.psi T 0 = 0 := by
  have h := (Kyprianou.Ch10.Draft.guard_mechanism_psi_at_zero T).1
  rw [h]
  have hcast : (T.killing : ℝ) = 0 := by exact_mod_cast hk
  rw [hcast]
  norm_num

/-- The secant slope of the mechanism from the origin is nondecreasing. -/
lemma secant_slope_monotone (T : Mechanism.Parameters)
    (hconv : ConvexOn ℝ (Ici 0) (fun x : ℝ => Mechanism.psi T (Real.toNNReal x)))
    (hzero : Mechanism.psi T 0 = 0) {a b : Time} (ha : 0 < a) (hab : a ≤ b) :
    Mechanism.psi T a / (a : ℝ) ≤ Mechanism.psi T b / (b : ℝ) := by
  have hcast (t : Time) : Real.toNNReal (t : ℝ) = t := by
    apply NNReal.coe_injective
    simpa using Real.coe_toNNReal (t : ℝ) (NNReal.coe_nonneg t)
  have hcast0 : Real.toNNReal (0 : ℝ) = 0 := by
    apply NNReal.coe_injective
    simpa using Real.coe_toNNReal (0 : ℝ) (by norm_num)
  have hmem0 : (0 : ℝ) ∈ Ici 0 := by simp
  have hmemA : (a : ℝ) ∈ Ici 0 := by simpa using (NNReal.coe_nonneg a)
  have hmemB : (b : ℝ) ∈ Ici 0 := by simpa using (NNReal.coe_nonneg b)
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    exact lt_of_lt_of_le haR this
  have hsec := hconv.secant_mono (a := (0 : ℝ)) (x := (a : ℝ)) (y := (b : ℝ))
    hmem0 hmemA hmemB (ne_of_gt haR) (ne_of_gt hbR) hab
  rw [hcast a, hcast b, hcast0] at hsec
  rw [hzero] at hsec
  simpa using hsec

/-- Convexity, a vanishing origin and one positive value force the mechanism to
tend to plus infinity. -/
lemma mechanism_grows_of_convex (T : Mechanism.Parameters)
    (hconv : ConvexOn ℝ (Ici 0) (fun x : ℝ => Mechanism.psi T (Real.toNNReal x)))
    (hzero : Mechanism.psi T 0 = 0) {θ₀ : Time} (hθ₀ : 0 < θ₀)
    (hpos : 0 < Mechanism.psi T θ₀) :
    MechanismGrows T := by
  have hθ₀R : (0 : ℝ) < (θ₀ : ℝ) := by exact_mod_cast hθ₀
  have hgrow : ∀ θ : Time, θ₀ ≤ θ →
      (Mechanism.psi T θ₀ / (θ₀ : ℝ)) * (θ : ℝ) ≤ Mechanism.psi T θ := by
    intro θ hθ
    have hdiv := secant_slope_monotone T hconv hzero hθ₀ hθ
    have hθR : (0 : ℝ) < (θ : ℝ) := by
      have : (θ₀ : ℝ) ≤ (θ : ℝ) := by exact_mod_cast hθ
      exact lt_of_lt_of_le hθ₀R this
    have hmul := (le_div_iff₀ hθR).mp hdiv
    simpa using hmul
  have hslope : 0 ≤ Mechanism.psi T θ₀ / (θ₀ : ℝ) := le_of_lt (div_pos hpos hθ₀R)
  unfold MechanismGrows
  rw [Filter.tendsto_atTop_atTop]
  intro b
  let m : ℝ := max 1 (b / Mechanism.psi T θ₀)
  have hm1 : (1 : ℝ) ≤ m := le_max_left _ _
  have hmb : b / Mechanism.psi T θ₀ ≤ m := le_max_right _ _
  have hmpos : (0 : ℝ) ≤ m := by
    have h1 : (1 : ℝ) ≤ m := hm1
    linarith
  refine ⟨Real.toNNReal ((θ₀ : ℝ) * m), ?_⟩
  intro a ha
  have hvnonneg : 0 ≤ (θ₀ : ℝ) * m := mul_nonneg (le_of_lt hθ₀R) hmpos
  have ha' : (θ₀ : ℝ) * m ≤ (a : ℝ) := by
    have hle : (Real.toNNReal ((θ₀ : ℝ) * m) : ℝ) ≤ (a : ℝ) := NNReal.coe_le_coe.mpr ha
    rwa [Real.coe_toNNReal _ hvnonneg] at hle
  have hθ₀a : θ₀ ≤ a := by
    have h1 : (θ₀ : ℝ) ≤ (θ₀ : ℝ) * m := by
      calc (θ₀ : ℝ) = (θ₀ : ℝ) * 1 := by ring
        _ ≤ (θ₀ : ℝ) * m := mul_le_mul_of_nonneg_left hm1 (le_of_lt hθ₀R)
    have h2 : (θ₀ : ℝ) ≤ (a : ℝ) := le_trans h1 ha'
    exact_mod_cast h2
  have hstep := hgrow a hθ₀a
  have hmul1 : (Mechanism.psi T θ₀ / (θ₀ : ℝ)) * ((θ₀ : ℝ) * m)
      ≤ (Mechanism.psi T θ₀ / (θ₀ : ℝ)) * (a : ℝ) :=
    mul_le_mul_of_nonneg_left ha' hslope
  have hmul2 : Mechanism.psi T θ₀ * m
      ≤ (Mechanism.psi T θ₀ / (θ₀ : ℝ)) * ((θ₀ : ℝ) * m) := by
    have hcore : (Mechanism.psi T θ₀ / (θ₀ : ℝ)) * ((θ₀ : ℝ) * m)
        = (Mechanism.psi T θ₀ / (θ₀ : ℝ) * (θ₀ : ℝ)) * m := by ring
    rw [hcore]
    have hle : Mechanism.psi T θ₀ ≤ Mechanism.psi T θ₀ / (θ₀ : ℝ) * (θ₀ : ℝ) :=
      (div_le_iff₀ hθ₀R).mp (le_refl (Mechanism.psi T θ₀ / (θ₀ : ℝ)))
    exact mul_le_mul_of_nonneg_right hle hmpos
  have hfinal : b ≤ Mechanism.psi T θ₀ * m := by
    have : b ≤ m * Mechanism.psi T θ₀ := (div_le_iff₀ hpos).mp hmb
    simpa [mul_comm] using this
  have hkey : b ≤ (Mechanism.psi T θ₀ / (θ₀ : ℝ)) * (a : ℝ) := by
    exact le_trans hfinal (le_trans hmul2 hmul1)
  exact le_trans hkey hstep

/-- A nonnegative right slope rules out the supercritical case. -/
lemma not_supercritical_of_nonneg_right_slope (T : Mechanism.Parameters)
    (hslope : ∃ slope : EReal, HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) :
    ¬ SupercriticalMechanism (Mechanism.psi T) := by
  rintro ⟨s', hs', hs'neg⟩
  obtain ⟨s, hs, hsn⟩ := hslope
  have hne : (nhdsWithin (0 : Time) (Ioi 0)).NeBot :=
    nhdsWithin_Ioi_neBot (α := Time) le_rfl
  have heq : s = s' := tendsto_nhds_unique' (X := EReal) hne hs hs'
  rw [heq] at hsn
  exact absurd hs'neg (not_lt_of_ge hsn)

/-- The repaired Exercise 10.2(ii) trichotomy. -/
theorem exercise_10_2_ii_repaired_trichotomy :
    ∀ (T : Mechanism.Parameters),
      T.killing = 0 →
      (∃ slope : EReal,
        HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
      (∃ θ : Time, 0 < θ ∧ 0 < Mechanism.psi T θ) →
      ∀ θ : Time, 0 < θ → 0 < Mechanism.psi T θ := by
  intro T hk hslope hex θ hθ
  obtain ⟨θ₀, hθ₀, hpos⟩ := hex
  have hconv := (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.2
  have hzero := psi_zero_of_no_killing T hk
  have hgrows : MechanismGrows T :=
    mechanism_grows_of_convex T hconv hzero hθ₀ hpos
  have hnsup : ¬ SupercriticalMechanism (Mechanism.psi T) :=
    not_supercritical_of_nonneg_right_slope T hslope
  have hnoroot : ¬ (0 < Progeny.rightmostRoot (Mechanism.psi T)) := by
    intro h
    exact hnsup ((Kyprianou.Ch10.Grey.positive_root_iff_supercritical T hk hgrows).mp h)
  have hrr : Progeny.rightmostRoot (Mechanism.psi T) = 0 := by
    exact le_antisymm (not_lt.mp hnoroot) (bot_le)
  obtain ⟨r, hψr, hrr', htail⟩ := Kyprianou.Ch10.Grey.largest_mechanism_root_exists_and_tail_positive T hk hgrows
  have hr0 : r = 0 := by
    have : (r : Mass) = 0 := hrr'.symm.trans hrr
    exact ENNReal.coe_eq_zero.mp this
  exact htail θ (by simpa [hr0] using hθ)

end Kyprianou.Ch10.Round17

theorem solution :
    ∀ (T : Mechanism.Parameters),
      T.killing = 0 →
      (∃ slope : EReal,
        HasRightSlope (Mechanism.psi T) slope ∧ 0 ≤ slope) →
      (∃ θ : Time, 0 < θ ∧ 0 < Mechanism.psi T θ) →
      (∀ θ : Time, 0 < θ → 0 < Mechanism.psi T θ) ∧
      (∀ q : Time, 0 < q → (Progeny.rightInverse (Mechanism.psi T) q) ≠ ⊤) := by
  intro T hk hslope hex
  have hpos : ∀ θ : Time, 0 < θ → 0 < Mechanism.psi T θ := by
    exact Kyprianou.Ch10.Round17.exercise_10_2_ii_repaired_trichotomy T hk hslope hex
  obtain ⟨θ₀, hθ₀, hpos₀⟩ := hex
  have hconv := (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.2
  have hzero := Kyprianou.Ch10.Round17.psi_zero_of_no_killing T hk
  have hgrows : MechanismGrows T :=
    Kyprianou.Ch10.Round17.mechanism_grows_of_convex T hconv hzero hθ₀ hpos₀
  refine ⟨hpos, ?_⟩
  intro q hq
  have hne : q ≠ 0 := ne_of_gt hq
  rw [Progeny.rightInverse_positive (Mechanism.psi T) q hne]
  obtain ⟨i, hi⟩ := (Filter.tendsto_atTop_atTop.mp hgrows) (q : ℝ)
  have hmem : (i : Mass) ∈
      (fun theta : Time => (theta : Mass)) '' {theta : Time | (q : ℝ) ≤ Mechanism.psi T theta} := by
    exact ⟨i, hi i le_rfl, rfl⟩
  have hle : sInf ((fun theta : Time => (theta : Mass)) ''
      {theta : Time | (q : ℝ) ≤ Mechanism.psi T theta}) ≤ (i : Mass) := sInf_le hmem
  exact ne_of_lt (lt_of_le_of_lt hle ENNReal.coe_lt_top)
