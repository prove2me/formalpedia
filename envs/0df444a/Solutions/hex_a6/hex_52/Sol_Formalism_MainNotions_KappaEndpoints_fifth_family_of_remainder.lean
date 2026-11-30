-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.fifth_family_of_remainder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:45:49.906929+00:00
-- url     : https://prove2.me/submissions/2c7900b4-aaa1-4794-8467-71b6ad9e7ef5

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
import Theorems.hex_65.hex_54.Thm_Formalism_MainNotions_KappaEndpoints_fifth_statement_of_remainder
import Theorems.hex_b8.hex_82.Thm_Formalism_MainNotions_KappaEndpoints_eventually_k_log_k_dominates
import Theorems.hex_cc.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_ownEv_intro
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ad.hex_82.Thm_Formalism_MainNotions_LatticeIndexAndWeightTheory_pairs_with_finite_group_of_parameters_bounds
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and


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
theorem _root_.solution
    (hLF : ∀ Cg cb Cu cT CT C0 C4 : ℝ, 0 < C4 → ∃ Cp : ℝ, ∀ CH ComplexParameterFamilyContinuity : ℝ, 0 < ComplexParameterFamilyContinuity → ∃ Ch Cc : ℝ, 0 ≤ Ch ∧ 0 ≤ Cc ∧
      OwnEv Fm fun C' Cl x i => ∀ hx : Fm.x1 < x, LatticeIndexAndWeightTheory.Hyp (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 →
        SingleTermRemainder (Fm.L x i) (At x hx i) C' Cl Cg cb Cu cT CT C0 CH (Cp + 4) ComplexParameterFamilyContinuity C4 Ch Cp Cc) :
    LatticeIndexAndWeightTheory.FamilyProportionality Fm At := by
  rintro ⟨a1, a3, a5, a11, a12⟩ hT p1 p23 p4
  refine ⟨fun Cg cb Cu cT CT C0 => ?_, fun Cg cb Cu cT CT C0 => ?_⟩
  · obtain ⟨C4, hC4, e4⟩ := p4 Cg cb Cu cT CT C0
    obtain ⟨Cp, hCp⟩ := hLF Cg cb Cu cT CT C0 C4 hC4
    obtain ⟨CH, ComplexParameterFamilyContinuity, hC23, e23⟩ := p23 Cg cb Cu cT CT C0 (Cp + 4)
    obtain ⟨Ch, Cc, hCh, hCc, eL⟩ := hCp CH ComplexParameterFamilyContinuity hC23
    obtain ⟨xk, hxk⟩ := eventually_k_log_k_dominates Fm (k2C0 (k2Cf ComplexParameterFamilyContinuity Ch Cc))
    obtain ⟨x0, H⟩ := (((((((a1 Cg cb Cu cT CT C0).and (a3 Cg cb Cu cT CT C0)).and (a11 Cg cb Cu cT CT C0)).and
      (a12 Cg cb Cu cT CT C0)).and (p1 Cg cb Cu cT CT C0)).and e23).and e4).and eL
    refine ownEv_intro Fm (max x0 xk) (fun x hx hx1 i => ?_)
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h3⟩, h11⟩, h12⟩, hp1⟩, hp23⟩, hp4⟩, hl⟩ := H x (le_trans (le_max_left _ _) hx) i
    exact (fifth_statement_of_remainder (Fm.L x i) (At x hx1 i) _ _ Cg cb Cu cT CT C0 CH (Cp + 4) ComplexParameterFamilyContinuity C4 Ch Cp Cc hC23.le hCh hCc le_rfl
      (hxk x (le_trans (le_max_right _ _) hx) hx1 i) (hl hx1) ⟨h1, h3, a5, h11, h12⟩ (fun u => hT x hx1 i u) (hp1 hx1) (hp23 hx1)
      hp4).1
  · obtain ⟨x0, H⟩ := (a11 Cg cb Cu cT CT C0).and (p1 Cg cb Cu cT CT C0)
    refine ownEv_intro Fm x0 (fun x hx hx1 i => ?_)
    exact LatticeIndexAndWeightTheory.pairs_with_finite_group_of_parameters_bounds (H x hx i).1 ((H x hx i).2 hx1)
end Formalism.MainNotions.KappaEndpoints
