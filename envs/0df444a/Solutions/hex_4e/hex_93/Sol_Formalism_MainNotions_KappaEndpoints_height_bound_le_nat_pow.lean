-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.height_bound_le_nat_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:01:40.552105+00:00
-- url     : https://prove2.me/submissions/0adcc395-35ff-4d57-a53b-1af63759502f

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
import Theorems.hex_8f.hex_f2.Thm_Formalism_MainNotions_KappaEndpoints_two_le_scale_b
import Theorems.hex_95.hex_fd.Thm_Formalism_MainNotions_KappaEndpoints_two_rank_add_two_eq_m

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
variable {D : D7} (large₂ : SizeData₂ D) (X : TermTie D)
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution {C : ℝ} (N : ℕ) (hCN : C ≤ N) :
    Hb large₂.sc.b C D.R.m D.R.f ≤ large₂.sc.b ^ (N * (2 * D.R.rS + 2) ^ 2 * D.R.f) := by
  unfold Hb
  rw [two_rank_add_two_eq_m D, ← Real.rpow_natCast large₂.sc.b (N * D.R.m ^ 2 * D.R.f)]
  have hb1 : (1 : ℝ) ≤ large₂.sc.b := by linarith [two_le_scale_b D large₂]
  refine Real.rpow_le_rpow_of_exponent_le hb1 ?_
  push_cast
  have h0 : 0 ≤ (D.R.m : ℝ) ^ 2 * D.R.f := by positivity
  have := mul_le_mul_of_nonneg_right hCN h0
  calc C * (D.R.m : ℝ) ^ 2 * D.R.f = C * ((D.R.m : ℝ) ^ 2 * D.R.f) := by ring
    _ ≤ N * ((D.R.m : ℝ) ^ 2 * D.R.f) := this
    _ = _ := by ring
end Formalism.MainNotions.KappaEndpoints
