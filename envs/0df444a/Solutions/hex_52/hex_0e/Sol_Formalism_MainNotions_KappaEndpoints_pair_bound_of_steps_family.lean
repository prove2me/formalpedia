-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.pair_bound_of_steps_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:41:21.338581+00:00
-- url     : https://prove2.me/submissions/0c466cbf-9188-40ad-88cf-90b1f82bc6ea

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
import Theorems.hex_70.hex_fc.Thm_Formalism_MainNotions_KappaEndpoints_pair_bound_of_row_bound
import Theorems.hex_85.hex_33.Thm_Formalism_MainNotions_KappaEndpoints_row_bound_of_rank_bounds
import Theorems.hex_91.hex_02.Thm_Formalism_MainNotions_KappaEndpoints_one_le_height_bound
import Theorems.hex_d0.hex_ee.Thm_Formalism_MainNotions_KappaEndpoints_rank_pair_bound_of_steps
import Theorems.hex_7c.hex_54.Thm_Formalism_MainNotions_KappaEndpoints_rank_contribution_le
import Theorems.hex_9c.hex_3d.Thm_Formalism_MainNotions_KappaEndpoints_rank_index_pos
import Theorems.hex_ae.hex_eb.Thm_Formalism_MainNotions_KappaEndpoints_row_bound_mono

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
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 : ℝ} (hH : NonGenericAndKTwoTheorems.KTwoHypotheses D large₂ C' Cl Cg cb Cu cT CT C0)
    {om : ∀ u : D.what₂.Word, D.s.Term u u → ℝ} {CH Cs C Ch Cp Cc M : ℝ} (hC : 0 ≤ C) (hCh : 0 ≤ Ch)
    (hCc : 0 ≤ Cc) (hCs : Cp + 4 ≤ Cs) (hM : 0 ≤ M) (hom : ∀ u t, 0 < om u t) (u : D.what₂.Word) (Φ : Set (D.s.Term u u))
    (hk : k2C0 (k2Cf C Ch Cc) * (D.R.m : ℝ) ^ 6 * large₂.sc.L ≤ (D.R.k : ℝ) * Real.log D.R.k)
    (hMf : gaG D * M * dimPi (hc := D.hcW) u = D.duS u)
    (hNF : ∀ t : D.s.Term u u, LatticeIndexAndWeightTheory.IsInertiaCyclotomicGeneratorElement t → LatticeIndexAndWeightTheory.NF X t)
    (h1 : AmplitudeNormBound large₂ X om u CH Cs C)
    (hI : ∀ p ∈ pairsIn D.s Φ, (LatticeIndexAndWeightTheory.IsInertiaCyclotomicGeneratorElement (D.s.pfst p) ∧ LatticeIndexAndWeightTheory.IsInertiaCyclotomicGeneratorElement (D.s.psnd p)) ∨ wP X p = 0)
    (h2 : LatticeIndexAndWeightTheory.T2 D large₂ X om CH Cs C) (h3 : LatticeIndexAndWeightTheory.LatticeIndicesFiniteBound D X) (hT : LatticeIndexAndWeightTheory.TieOK X u)
    (hp : LabelledPairBound large₂ X om u M CH Ch Cp) (hc : MinorCosetSum large₂ X u CH Cc) : PairBoundOnFamily D u Φ := by
  have hCf : 1 ≤ k2Cf C Ch Cc := by unfold k2Cf; nlinarith [sq_nonneg C, sq_nonneg Ch, sq_nonneg Cc]
  refine pair_bound_of_row_bound X hH u Φ hCf hk hMf ?_
  have hr := row_bound_of_rank_bounds X u Φ (M := M) (k2A1 large₂ C Ch Cc) hI (fun t ht => rank_index_pos X t (hNF t ht))
    (fun j' h' j'' h'' => rank_pair_bound_of_steps large₂ X hC hCh hCc hCs hM hom h1 h2 h3 hT hp hc j' h' j'' h'')
  refine row_bound_mono X hM ?_ hr
  unfold k2B
  have h0 : 0 ≤ ∑ j ∈ Finset.Icc 1 D.R.rS, k2A1 large₂ C Ch Cc j := by
    refine Finset.sum_nonneg fun j _ => ?_
    unfold k2A1
    have a1 : 0 ≤ C / (D.R.k : ℝ) := by positivity
    have a2 : 0 ≤ Hb large₂.sc.b C D.R.m D.R.f := by linarith [one_le_height_bound large₂ hC (D := D)]
    have a3 : 0 ≤ Hb large₂.sc.b Ch D.R.m D.R.f := by linarith [one_le_height_bound large₂ hCh (D := D)]
    have a4 : 0 ≤ Hb large₂.sc.b Cc D.R.m D.R.f := by linarith [one_le_height_bound large₂ hCc (D := D)]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg a1 _) (Real.rpow_nonneg a2 _))
      (Real.rpow_nonneg a3 _)) (Real.rpow_nonneg a2 _)) (Real.rpow_nonneg a4 _)
  exact pow_le_pow_left₀ h0 (Finset.sum_le_sum fun j hj => rank_contribution_le large₂ hC j hj) 2
end Formalism.MainNotions.KappaEndpoints
