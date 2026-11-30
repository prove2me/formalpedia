-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.summable_of_row_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:27:01.809522+00:00
-- url     : https://prove2.me/submissions/7692ebe5-60bd-45b5-a03a-88def74493d5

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
import Theorems.hex_d4.hex_c6.Thm_Formalism_MainNotions_BridgeLemma_gaG_nonneg
import Theorems.hex_e6.hex_7d.Thm_Formalism_MainNotions_BridgeLemma_norm_pval_le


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
theorem _root_.solution (u : D.what₂.Word) (Φ : Set (D.s.Term u u)) {M B : ℝ}
    (hM : gaG D * M * dimPi (hc := D.hcW) u = D.duS u) (hR : RowPairWeightBound X u (k2Q D u Φ) M B) :
    Summable (fun p : pairsIn D.s Φ => ‖D.s.pval p.1‖) ∧
      gaG D * ∑' p : pairsIn D.s Φ, ‖D.s.pval p.1‖ ≤ (D.duS u : ℝ) * B := by
  have hfin : ∀ s : Finset (pairsIn D.s Φ),
      ∑ p ∈ s, ‖D.s.pval p.1‖ ≤ M * dimPi (hc := D.hcW) u * B := by
    intro s
    have h := hR (s.map (Function.Embedding.subtype _)) (by
      intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.1 hp
      exact q.2)
    rw [Finset.sum_map] at h
    exact le_trans (Finset.sum_le_sum fun p _ => norm_pval_le X p.1) h
  have hs : Summable (fun p : pairsIn D.s Φ => ‖D.s.pval p.1‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfin
  refine ⟨hs, ?_⟩
  calc gaG D * ∑' p : pairsIn D.s Φ, ‖D.s.pval p.1‖
      ≤ gaG D * (M * dimPi (hc := D.hcW) u * B) :=
        mul_le_mul_of_nonneg_left (hs.tsum_le_of_sum_le hfin) (gaG_nonneg D)
    _ = (D.duS u : ℝ) * B := by rw [← hM]; ring
end Formalism.MainNotions.KappaEndpoints
