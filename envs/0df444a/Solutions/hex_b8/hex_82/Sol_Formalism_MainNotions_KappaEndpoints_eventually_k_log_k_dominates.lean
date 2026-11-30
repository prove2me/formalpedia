-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.eventually_k_log_k_dominates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:23:54.327127+00:00
-- url     : https://prove2.me/submissions/791f12cb-fe62-448e-b234-2e6ef5e3faca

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
import Theorems.hex_d0.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_eps_pos
import Theorems.hex_fa.hex_9b.Thm_Formalism_MainNotions_BridgeLemma_ev_rpow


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
variable {eps : ℝ} (Fm : FamP eps) (At : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (K : ℝ) : ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ i : Fm.Ix x,
    K * ((Fm.D x i).R.m : ℝ) ^ 6 * (Fm.L x i).sc.L ≤ ((Fm.D x i).R.k : ℝ) * Real.log (Fm.D x i).R.k := by
  have he := eps_pos Fm
  obtain ⟨x0, _, hx0⟩ := ev_rpow (show 0 < eps / 100 by positivity) K
  refine ⟨x0, fun x hx hx1 i => ?_⟩
  have hs := (Fm.sizes x hx1 i).2.2.2.1.2.2.2.2.2.2.1
  unfold szTh at hs
  rw [Fm.L_x x i hx1, Fm.L_eps] at hs
  refine le_trans ?_ hs
  have hL : 0 ≤ (Fm.L x i).sc.L := by
    unfold Scale.L; exact Real.rpow_nonneg (le_of_lt (lt_trans one_pos (Fm.L x i).sc.one_lt_alt)) _
  have := hx0 x hx
  gcongr
end Formalism.MainNotions.KappaEndpoints
