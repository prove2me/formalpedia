-- Prove2me | solution 1 for StableMatchingBounds.finiteEntropy_uniformOfFintype_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:40:17.64899+00:00
-- url     : https://prove2.me/submissions/022dba91-00d5-4b10-8979-83e21fd1d360

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Set.Card
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Definitions.hex_49.hex_8b.Def_StableMatchingBounds_Preliminaries_FiniteEntropy
open scoped ENNReal
open StableMatchingBounds

theorem solution {α β : Type*}
    [Fintype α] [Nonempty α] (f : α → β)
    (hFinite : ((PMF.uniformOfFintype α).map f).support.Finite) :
    finiteEntropy ((PMF.uniformOfFintype α).map f) hFinite =
      Real.log (Fintype.card α : ℝ) -
        (∑ a, Real.log (({a' : α | f a' = f a} : Set α).ncard : ℝ)) /
          (Fintype.card α : ℝ) := by
  classical
  set N : ℝ := (Fintype.card α : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set c : β → ℕ := fun b => (Finset.univ.filter (fun a => f a = b)).card with hc
  have hpb : ∀ b, (((PMF.uniformOfFintype α).map f) b).toReal = (c b : ℝ) / N := by
    intro b
    rw [PMF.map_apply]
    simp only [PMF.uniformOfFintype_apply]
    rw [tsum_fintype]
    have : ∀ a : α, (if b = f a then ((Fintype.card α : ℝ≥0∞))⁻¹ else 0) = if f a = b then ((Fintype.card α : ℝ≥0∞))⁻¹ else 0 := by
      intro a; simp only [eq_comm]
    simp only [this]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
    simp [hc, hN, div_eq_mul_inv, mul_comm]
  have hncard : ∀ a, (({a' : α | f a' = f a} : Set α).ncard : ℝ) = (c (f a) : ℝ) := by
    intro a
    have : ({a' : α | f a' = f a} : Set α).ncard = c (f a) := by
      rw [hc]; simp only
      rw [← Set.ncard_coe_finset]; congr 1; ext; simp
    rw [this]
  -- entropy as sum over image
  have hsupp : hFinite.toFinset = Finset.univ.image f := by
    ext b
    simp [Set.Finite.mem_toFinset, PMF.mem_support_iff, PMF.map_apply, tsum_fintype]
  unfold finiteEntropy
  rw [hsupp]
  simp only [hpb]
  have hsumA : ∑ a, Real.log (c (f a) : ℝ) = ∑ b ∈ Finset.univ.image f, (c b : ℝ) * Real.log (c b : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ.image f) (fun a _ => Finset.mem_image_of_mem f (Finset.mem_univ a))]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsumC : ∑ b ∈ Finset.univ.image f, (c b : ℝ) = N := by
    have := Finset.card_eq_sum_card_image f (Finset.univ : Finset α)
    rw [hN, ← Finset.card_univ]; exact_mod_cast this.symm
  have hterm : ∀ b ∈ Finset.univ.image f, Real.negMulLog ((c b : ℝ) / N) =
      (c b : ℝ) / N * Real.log N - (c b : ℝ) * Real.log (c b : ℝ) / N := by
    intro b hb
    have hcpos : (0:ℝ) < c b := by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
      have : 0 < c (f a) := Finset.card_pos.mpr ⟨a, by simp⟩
      exact_mod_cast this
    rw [Real.negMulLog, Real.log_div hcpos.ne' hNpos.ne']
    ring
  simp only [hncard]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, ← Finset.sum_div, hsumC, hsumA]
  field_simp
