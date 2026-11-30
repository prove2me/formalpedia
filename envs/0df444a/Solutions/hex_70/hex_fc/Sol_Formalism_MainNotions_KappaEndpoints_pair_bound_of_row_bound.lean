-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.pair_bound_of_row_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:03:05.459067+00:00
-- url     : https://prove2.me/submissions/ce6c0b6d-7eda-4bdc-b248-b77d57f4aad6

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_b4.hex_a4.Thm_Formalism_MainNotions_KappaEndpoints_prod_one_add_three_div_le_two
import Theorems.hex_c6.hex_9b.Thm_Formalism_MainNotions_KappaEndpoints_final_bound_closes
import Theorems.hex_66.hex_4d.Thm_Formalism_MainNotions_KappaEndpoints_summable_of_row_bound
import Theorems.hex_d4.hex_c6.Thm_Formalism_MainNotions_BridgeLemma_gaG_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} (X : TermTie D)
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 : ℝ} (hH : NonGenericAndKTwoTheorems.KTwoHypotheses D large₂ C' Cl Cg cb Cu cT CT C0)
    (u : D.what₂.Word) (Φ : Set (D.s.Term u u)) {M C : ℝ} (hC : 1 ≤ C)
    (hk : k2C0 C * (D.R.m : ℝ) ^ 6 * large₂.sc.L ≤ (D.R.k : ℝ) * Real.log D.R.k)
    (hM : gaG D * M * dimPi (hc := D.hcW) u = D.duS u)
    (hR : RowPairWeightBound X u (k2Q D u Φ) M (k2B D large₂ C)) : PairBoundOnFamily D u Φ := by
  obtain ⟨hs, hb⟩ := summable_of_row_bound X u Φ hM hR
  refine ⟨hs, ?_⟩
  have hfk : D.R.f ≤ D.R.k := hH.1.1.2.2.2.1
  have hP2 := prod_one_add_three_div_le_two D large₂ hfk (fun i => (hH.2.2.1 i).1)
  have hP0 : 0 ≤ (∏ i : Fin 2, (1 + 3 / (D.host.g i : ℝ))) ^ D.R.f :=
    pow_nonneg (Finset.prod_nonneg fun i _ => by positivity) _
  have hd : (0 : ℝ) ≤ D.duS u := Nat.cast_nonneg _
  have hB0 : 0 ≤ k2B D large₂ C := by unfold k2B; positivity
  have hre : (∑' p : pairsIn D.s Φ, D.s.pval p.1).re ≤
      ∑' p : pairsIn D.s Φ, ‖D.s.pval p.1‖ :=
    le_trans (Complex.re_le_norm _) (norm_tsum_le_tsum_norm hs)
  calc (∏ i : Fin 2, (1 + 3 / (D.host.g i : ℝ))) ^ D.R.f * gaG D *
        (∑' p : pairsIn D.s Φ, D.s.pval p.1).re
      = (∏ i : Fin 2, (1 + 3 / (D.host.g i : ℝ))) ^ D.R.f *
          (gaG D * (∑' p : pairsIn D.s Φ, D.s.pval p.1).re) := by ring
    _ ≤ (∏ i : Fin 2, (1 + 3 / (D.host.g i : ℝ))) ^ D.R.f * ((D.duS u : ℝ) * k2B D large₂ C) :=
        mul_le_mul_of_nonneg_left
          (le_trans (mul_le_mul_of_nonneg_left hre (gaG_nonneg D)) hb) hP0
    _ ≤ 2 * ((D.duS u : ℝ) * k2B D large₂ C) := mul_le_mul_of_nonneg_right hP2 (mul_nonneg hd hB0)
    _ = 2 * (D.duS u : ℝ) * k2B D large₂ C := by ring
    _ ≤ _ := final_bound_closes D large₂ C hC _ hd hk
end Formalism.MainNotions.KappaEndpoints
