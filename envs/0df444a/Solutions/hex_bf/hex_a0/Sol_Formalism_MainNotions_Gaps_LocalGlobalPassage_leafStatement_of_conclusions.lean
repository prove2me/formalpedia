-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.leafStatement_of_conclusions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:43:42.620232+00:00
-- url     : https://prove2.me/submissions/5c41ffc2-338d-42f4-9cff-ba670bd3f62b

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_b5.hex_69.Thm_P2M_Formalism_MainNotions_Gaps_LocalGlobalPassage_lw_nonneg__56a71dd73455
import Theorems.hex_5a.hex_6a.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_l4
import Theorems.hex_79.hex_83.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_run_ok
import Theorems.hex_b3.hex_19.Thm_P2M_Formalism_DivisionValues_lw_nonneg__acf346c58d0a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.DivisionValues (vw conjPl)
open Formalism.EigenvalueLevelCeiling (lix cut sc IsLatIn plc)
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P' : Type} [Group P'] [Finite P'] {c : OnConst}
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution (O : OnObj S P' c) {D : D7} (B : WeightFamilies.Prov D) (P : ModuliIntegralCharts.Prov D) [Algebra B.KO K]
    (t : TheoremZeroData O B P) (h : ∀ k j, (t.run k j).Concl) : LatticeIndexBoundAtPairs O := by
  have hbud : ∀ k j, ∀ S' : Finset (HeightOneSpectrum (𝓞 K)),
      ∑ v ∈ S', Formalism.DivisionValues.lw v * rOf O k v j ≤ (O.nZ j : ℝ) * (O.f * O.m * O.b * O.de2) := by
    intro k j S'
    obtain ⟨r, h0, h1, h2, -, h4⟩ := run_ok O t k j (h k j)
    refine le_trans ?_ ((l4 r h0 h1 S').trans (h2.trans (t.budget k j)))
    refine Finset.sum_le_sum fun v _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (lw_nonneg' v)
    exact t.r_le k v j _ (mul_nonneg (Nat.cast_nonneg _) (h0 _)) (h4 v)
  have hloc : ∀ v, (∀ j, (O.Th1 v j).FG ∧ O.Th1 v j ≤ O.Th v j) → ∀ j, IsLatIn ⊤ (O.Th1 v j) ∧ O.Th1 v j ≤ O.Th v j ∧
      O.a v j ≠ 0 ∧ vw v (O.a v j) = (O.E v j : ℤ) ∧ ∀ W : Submodule K (Fin (O.nZ j) → K),
      (lix v (cut W (O.Ms j)) (cut W (O.Th1 v j)) : ℝ) ≤ (O.E v j : ℝ) * (finrank K W : ℝ) + O.r v j := by
    intro v hv j
    obtain ⟨r, h0, -, -, h3, h4⟩ := run_ok O t (used O v) j (h _ j)
    refine ⟨⟨(hv j).1, ?_⟩, (hv j).2, (t.a_ok v j).1, (t.a_ok v j).2, ?_⟩
    · rw [t.Th1_eq v j]; exact h3 v
    · refine t.r_ok v j ((v.asIdeal.ramificationIdx (𝓞 B.KO) : ℝ) * r (v.under (𝓞 B.KO)))
        (mul_nonneg (Nat.cast_nonneg _) (h0 _)) ?_
      rw [t.Th1_eq v j, t.E_used v j]
      exact h4 v
  refine ⟨fun w hw => ⟨hloc w (t.Th1_ok w hw).1, hloc _ (t.Th1_ok w hw).2⟩, t.weight_parameter_mem_unit_interval.1, t.weight_parameter_mem_unit_interval.2,
    fun v j => ⟨t.r_nonneg false v j, t.r_nonneg true v j⟩, fun j S' => ⟨hbud false j S', hbud true j S'⟩⟩
end Formalism.MainNotions.Gaps.LocalGlobalPassage
