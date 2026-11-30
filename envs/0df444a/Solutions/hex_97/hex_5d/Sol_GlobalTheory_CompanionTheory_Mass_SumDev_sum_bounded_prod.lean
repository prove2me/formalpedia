-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Mass.SumDev.sum_bounded_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T13:08:27.2659+00:00
-- url     : https://prove2.me/submissions/684722d1-e8b7-45c0-aa50-557440f5773c

import Mathlib
import Definitions.hex_c5.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncSum
import Definitions.hex_61.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductConvergenceBound
import Theorems.hex_28.hex_f4.Thm_GlobalTheory_CompanionTheory_Mass_SumDev_sum_prod_le
import Theorems.hex_4b.hex_d2.Thm_GlobalTheory_CompanionTheory_Mass_SumDev_mem_asIdeal
import Theorems.hex_ae.hex_ff.Thm_GlobalTheory_CompanionTheory_Mass_SumDev_mem_prod_asIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.Mass.MeanV PositivityTheory.Rg.Mass NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped ENNReal NNReal Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Mass GlobalTheory.CompanionTheory.Mass.SumDev
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Mass.SumDev
theorem _root_.solution : CountBd → ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → ∀ θ : ℝ →+* Ainf F, Continuous θ → ∀ (K : Set (Ainf F)), IsCompact K → ∀ N : ℕ, 0 < N → ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (C : ℝ) (g : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ), 0 ≤ C → (∀ v, v ∉ S → (∀ s ∈ v.adicCompletionIntegers F, s ≠ 0 → |g v s - 1| ≤ C / (Ideal.absNorm v.asIdeal : ℝ)) ∧ ∀ s : Fv F v, Valued.v s = 1 → |g v s - 1| ≤ C / (Ideal.absNorm v.asIdeal : ℝ) ^ 2) → ∀ δ : ℝ, 0 < δ → ∀ D : Finset (HeightOneSpectrum (𝓞 F)), Disjoint D S → ∀ B : Finset F, (∀ x ∈ B, x ≠ 0 ∧ x ∈ IntOut S ∧ (∃ y : 𝓞 F, (y : F) = (N : F) * x) ∧ θ δ * algebraMap F (Ainf F) x ∈ K) → δ ^ Module.finrank ℚ F * ∑ x ∈ B, ∏ v ∈ D, |g v (algebraMap F (Fv F v) x) - 1| ≤ C' * ∏ v ∈ D, (2 * C / (Ideal.absNorm v.asIdeal : ℝ) ^ 2) := by
  intro hCB F _ _ hF θ hθ K hK N hN
  obtain ⟨C0, hC0⟩ := hCB F hF θ hθ K hK N hN
  refine ⟨max C0 0, le_max_right _ _, ?_⟩
  intro S C g hC hg δ hδ D hDS B hB
  have hnorm : ∀ v : HeightOneSpectrum (𝓞 F), (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := fun v =>
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h0))
  have hcnt : ∀ t ⊆ D, δ ^ Module.finrank ℚ F *
      ((B.filter fun x => ∀ v ∈ t, Valued.v (algebraMap F (Fv F v) x) ≠ 1).card : ℝ) ≤
        max C0 0 * ∏ v ∈ t, (1 / (Ideal.absNorm v.asIdeal : ℝ)) := by
    intro t ht
    have hI0 : (∏ v ∈ t, v.asIdeal) ≠ ⊥ := by
      rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
      intro v _
      rw [Ideal.zero_eq_bot]
      exact v.ne_bot
    obtain ⟨hfin, hle⟩ := hC0 δ hδ (∏ v ∈ t, v.asIdeal) hI0
    have hsub : (↑(B.filter fun x => ∀ v ∈ t, Valued.v (algebraMap F (Fv F v) x) ≠ 1) : Set F) ⊆
        {x | x ≠ 0 ∧ (∃ y ∈ ∏ v ∈ t, v.asIdeal, (y : F) = (N : F) * x) ∧
          θ δ * algebraMap F (Ainf F) x ∈ K} := by
      intro x hx
      rw [Finset.coe_filter] at hx
      obtain ⟨hxB, hxP⟩ := hx
      obtain ⟨hx0, hxS, ⟨y, hy⟩, hxK⟩ := hB x hxB
      refine ⟨hx0, ⟨y, mem_prod_asIdeal t fun v hv => ?_, hy⟩, hxK⟩
      have hvS : v ∉ S := Finset.disjoint_left.mp hDS (ht hv)
      exact mem_asIdeal v (hxS v hvS) (hxP v hv) hy
    have hcard : ((B.filter fun x => ∀ v ∈ t, Valued.v (algebraMap F (Fv F v) x) ≠ 1).card : ℝ) ≤
        ({x | x ≠ 0 ∧ (∃ y ∈ ∏ v ∈ t, v.asIdeal, (y : F) = (N : F) * x) ∧
          θ δ * algebraMap F (Ainf F) x ∈ K}.ncard : ℝ) := by
      rw [← Set.ncard_coe_finset]
      exact_mod_cast Set.ncard_le_ncard hsub hfin
    have hnormI : (Ideal.absNorm (∏ v ∈ t, v.asIdeal) : ℝ) = ∏ v ∈ t, (Ideal.absNorm v.asIdeal : ℝ) := by
      rw [map_prod, Nat.cast_prod]
    calc δ ^ Module.finrank ℚ F *
          ((B.filter fun x => ∀ v ∈ t, Valued.v (algebraMap F (Fv F v) x) ≠ 1).card : ℝ)
        ≤ δ ^ Module.finrank ℚ F * ({x | x ≠ 0 ∧ (∃ y ∈ ∏ v ∈ t, v.asIdeal, (y : F) = (N : F) * x) ∧
          θ δ * algebraMap F (Ainf F) x ∈ K}.ncard : ℝ) :=
          mul_le_mul_of_nonneg_left hcard (pow_nonneg hδ.le _)
      _ ≤ C0 / (Ideal.absNorm (∏ v ∈ t, v.asIdeal) : ℝ) := hle
      _ ≤ max C0 0 / (Ideal.absNorm (∏ v ∈ t, v.asIdeal) : ℝ) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
      _ = max C0 0 * ∏ v ∈ t, (1 / (Ideal.absNorm v.asIdeal : ℝ)) := by
          rw [hnormI, Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div]
  have key := sum_prod_le D B (fun v x => |g v (algebraMap F (Fv F v) x) - 1|)
    (fun v x => Valued.v (algebraMap F (Fv F v) x) ≠ 1)
    (fun v => C / (Ideal.absNorm v.asIdeal : ℝ) ^ 2) (fun v => C / (Ideal.absNorm v.asIdeal : ℝ))
    (fun v => 1 / (Ideal.absNorm v.asIdeal : ℝ)) (δ ^ Module.finrank ℚ F) (max C0 0)
    (pow_nonneg hδ.le _)
    (fun v _ => div_nonneg hC (pow_nonneg (hnorm v).le _))
    (fun v _ => div_nonneg hC (hnorm v).le)
    (fun v _ => by ring)
    (fun v _ x _ => abs_nonneg _)
    (fun v hv x hx => by
      have hvS : v ∉ S := Finset.disjoint_left.mp hDS hv
      obtain ⟨hx0, hxS, -, -⟩ := hB x hx
      have hint : algebraMap F (Fv F v) x ∈ v.adicCompletionIntegers F := hxS v hvS
      have h2 : 0 ≤ C / (Ideal.absNorm v.asIdeal : ℝ) ^ 2 := div_nonneg hC (pow_nonneg (hnorm v).le _)
      split_ifs with hP
      · have h1 := (hg v hvS).1 _ hint ((map_ne_zero _).mpr hx0)
        linarith
      · rw [add_zero]
        exact (hg v hvS).2 _ (not_not.mp hP))
    (fun t ht => by
      convert hcnt t ht)
  refine le_of_le_of_eq key ?_
  refine congrArg _ (Finset.prod_congr rfl fun v _ => ?_)
  exact (mul_div_assoc _ _ _).symm
end GlobalTheory.CompanionTheory.Mass.SumDev
