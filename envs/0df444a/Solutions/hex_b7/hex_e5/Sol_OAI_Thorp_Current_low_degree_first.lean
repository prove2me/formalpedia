-- Prove2me | solution 1 for OAI.Thorp.Current.low_degree_first
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-16T05:35:45.764249+00:00
-- url     : https://prove2.me/submissions/4eb130b6-3418-4848-b2b7-5e33c2f0ea19

-- Generated from openai/math@1581d4c lean/OAI/Probability/ThorpShuffle/FirstFourier.lean:L15-L41
-- (upload_full_project.md Phase 4): solution for node OAI.Thorp.Current.low_degree_first. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_37.hex_c0.Def_ThorpFirstReciprocal
import Definitions.hex_d3.hex_45.Def_OAI_Probability_ThorpShuffle_Model
import Definitions.hex_2c.hex_04.Def_OAI_Probability_ThorpShuffle_PairAveraging
import Definitions.hex_9b.hex_c9.Def_OAI_Probability_ThorpShuffle_Walsh
import Definitions.hex_5e.hex_d8.Def_OAI_Probability_ThorpShuffle_Support
import Definitions.hex_89.hex_d6.Def_OAI_Probability_ThorpShuffle_ConditionalFlow
import Definitions.hex_24.hex_e8.Def_OAI_Probability_ThorpShuffle_FiniteExpectation
import Definitions.hex_95.hex_82.Def_OAI_Probability_ThorpShuffle_WalshFlow
import Definitions.hex_5f.hex_14.Def_OAI_Probability_ThorpShuffle_FreshCoins
import Definitions.hex_9d.hex_a7.Def_OAI_Probability_ThorpShuffle_HalfHistories
import Definitions.hex_59.hex_ad.Def_OAI_Probability_ThorpShuffle_NoiseEnergy
import Definitions.hex_51.hex_29.Def_OAI_Probability_ThorpShuffle_EnergyDecay
import Definitions.hex_db.hex_b3.Def_OAI_Probability_ThorpShuffle_MarginalEnergy
import Definitions.hex_6d.hex_67.Def_OAI_Probability_ThorpShuffle_ConditionalLaw
import Definitions.hex_70.hex_af.Def_OAI_Probability_ThorpShuffle_TaggedCompletion
import Definitions.hex_14.hex_d1.Def_OAI_Probability_ThorpShuffle_Reachability
import Definitions.hex_e2.hex_4d.Def_OAI_Probability_ThorpShuffle_Cyclic
import Definitions.hex_ac.hex_0e.Def_OAI_Probability_ThorpShuffle_Tableaux
import Definitions.hex_92.hex_ed.Def_OAI_Probability_ThorpShuffle_Specht
import Definitions.hex_6a.hex_97.Def_OAI_Probability_ThorpShuffle_Polytabloids
import Definitions.hex_ff.hex_ed.Def_OAI_Probability_ThorpShuffle_Irreducibility
import Definitions.hex_cf.hex_e7.Def_OAI_Probability_ThorpShuffle_Classification
import Definitions.hex_d0.hex_a1.Def_OAI_Probability_ThorpShuffle_LinearExtensions
import Definitions.hex_9d.hex_c0.Def_OAI_Probability_ThorpShuffle_ExtensionBounds
import Definitions.hex_47.hex_72.Def_OAI_Probability_ThorpShuffle_PartitionBounds
import Definitions.hex_90.hex_80.Def_OAI_Probability_ThorpShuffle_DegreeBounds
import Definitions.hex_63.hex_14.Def_OAI_Probability_ThorpShuffle_FirstMoment
import Definitions.hex_8e.hex_90.Def_OAI_Probability_ThorpShuffle_Reynolds
import Definitions.hex_32.hex_ea.Def_OAI_Probability_ThorpShuffle_FourierFamilies
import Definitions.hex_9c.hex_8c.Def_OAI_Probability_ThorpShuffle_JointProjectors
import Definitions.hex_1a.hex_ae.Def_OAI_Probability_ThorpShuffle_ProductProjectors
import Definitions.hex_43.hex_4d.Def_OAI_Probability_ThorpShuffle_SymmetricFamilies
import Definitions.hex_d7.hex_54.Def_OAI_Probability_ThorpShuffle_BlockEmbedding

-- ---- from OAI.Probability.ThorpShuffle.FirstFourier ----
namespace OAI

universe uE

noncomputable section

namespace Thorp.Current
open scoped BigOperators Classical ComplexConjugate InnerProductSpace
open Thorp.Fourier

/-- The first inverse-degree moment yields a `D^(3/8)` orbit bound.
The filter is precisely `degree ≤ D^(1/8)`, written without a root. -/
lemma low_degree_first {H : Type} [Group H] [Fintype H]
    (F : Fourier.Family H) (D : ℕ) :
    (∑ b ∈ Finset.univ.filter (fun b => F.degree b ^ 8 ≤ D), (F.degree b : ℝ)^2) ≤
      (D : ℝ) ^ (3 / 8 : ℝ) * ∑ b, (F.degree b : ℝ)⁻¹ := by
  let s := Finset.univ.filter (fun b => F.degree b ^ 8 ≤ D)
  have hp (b : F.Index) : (0 : ℝ) < F.degree b := by exact_mod_cast F.positive b
  have hsmall : ∑ b ∈ s, (F.degree b : ℝ)⁻¹ ≤ ∑ b, (F.degree b : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun b _ _ => inv_nonneg.mpr (hp b).le)
  calc
    _ ≤ ∑ b ∈ s, (D : ℝ) ^ (3 / 8 : ℝ) * (F.degree b : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro b hb
      have hbD : (F.degree b : ℝ)^8 ≤ D := by
        exact_mod_cast (Finset.mem_filter.mp hb).2
      apply (le_mul_inv_iff₀ (hp b)).mpr
      calc
        (F.degree b : ℝ)^2 * F.degree b = (F.degree b : ℝ)^3 := by ring
        _ = ((F.degree b : ℝ)^8) ^ (3 / 8 : ℝ) := by
          rw [← Real.rpow_natCast_mul (hp b).le]
          norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hbD (by norm_num)
    _ = (D : ℝ) ^ (3 / 8 : ℝ) * ∑ b ∈ s, (F.degree b : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg (Nat.cast_nonneg D) _)

end Thorp.Current

end

end OAI

-- ---- platform node ----
open OAI OAI.Thorp OAI.Thorp.Current
open scoped BigOperators Classical ComplexConjugate InnerProductSpace
open Thorp.Fourier


theorem solution : type_of% @_root_.OAI.Thorp.Current.low_degree_first := @_root_.OAI.Thorp.Current.low_degree_first
