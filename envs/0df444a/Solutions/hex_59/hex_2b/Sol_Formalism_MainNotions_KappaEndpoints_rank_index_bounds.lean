-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.rank_index_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:11:50.34033+00:00
-- url     : https://prove2.me/submissions/882297db-e16d-4624-9cd5-eefe18044094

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
import Theorems.hex_06.hex_d6.Thm_Formalism_MainNotions_KappaEndpoints_nf_II
import Theorems.hex_9f.hex_63.Thm_Formalism_MainNotions_KappaEndpoints_nf_gen
import Theorems.hex_cd.hex_4c.Thm_Formalism_MainNotions_KappaEndpoints_nf_core
import Theorems.hex_72.hex_e4.Thm_Formalism_MainNotions_KappaEndpoints_nf_j_pos
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
variable {D : D7} (X : TermTie D)
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (hTg : ∀ u : D.what₂.Word, (D.mem u).A.T ≠ D.host.g 0 ∧ (D.mem u).A.T ≠ D.host.g 1)
    {u : D.what₂.Word} (t : D.s.Term u u) (h : LatticeIndexAndWeightTheory.IsInertiaCyclotomicGeneratorElement t) :
    1 ≤ LatticeIndexAndWeightTheory.jOf X t ∧ LatticeIndexAndWeightTheory.jOf X t ≤ D.R.rS ∧ Dl (X.fl t).fl (X.fl' t).fl (LatticeIndexAndWeightTheory.jOf X t) ≠ 0 := by
  obtain ⟨j, hj, c, hN⟩ := nf_core X t h.1 h.2.1
  have hfin := hN.1.2.1
  rw [nf_II] at hfin
  have hjo : LatticeIndexAndWeightTheory.jOf X t = j := by
    unfold LatticeIndexAndWeightTheory.jOf LatticeIndexAndWeightTheory.Iof
    rw [hfin]; omega
  rw [hjo]
  exact ⟨nf_j_pos X hTg t h.1 h.2.2 j hj c hN, hj, (nf_gen _ _ _ _ j hj c hN).2.2.2.1⟩
end Formalism.MainNotions.KappaEndpoints
