-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.fifth_family_of_corank_remainder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:21:43.070137+00:00
-- url     : https://prove2.me/submissions/de16771b-c842-45e4-92d3-d5cec6374432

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
import Theorems.hex_1f.hex_9b.Thm_Formalism_MainNotions_KappaEndpoints_remainder_of_corank_remainder
import Theorems.hex_a6.hex_52.Thm_Formalism_MainNotions_KappaEndpoints_fifth_family_of_remainder
import Theorems.hex_d0.hex_06.Thm_Formalism_MainNotions_KappaEndpoints_eventually_k_dominates_m_sq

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
    (hLF : ∀ Cg cb Cu cT CT C0 C4 : ℝ, 0 < C4 → ∃ (Cp : ℝ) (Cn : ℕ), ∀ CH ComplexParameterFamilyContinuity : ℝ, 0 < ComplexParameterFamilyContinuity → ∃ Ch Cc : ℝ, 0 ≤ Ch ∧ 0 ≤ Cc ∧
      OwnEv Fm fun C' Cl x i => ∀ hx : Fm.x1 < x, LatticeIndexAndWeightTheory.Hyp (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 →
        CorankRemainder (Fm.L x i) (At x hx i) C' Cl Cg cb Cu cT CT C0 CH (Cp + 2 * Cn + 10 + 4) ComplexParameterFamilyContinuity C4 Ch Cp Cc Cn) :
    LatticeIndexAndWeightTheory.FamilyProportionality Fm At := by
  refine fifth_family_of_remainder Fm At (fun Cg cb Cu cT CT C0 C4 hC4 => ?_)
  obtain ⟨Cp, Cn, h⟩ := hLF Cg cb Cu cT CT C0 C4 hC4
  refine ⟨Cp + 2 * Cn + 10, fun CH ComplexParameterFamilyContinuity hC23 => ?_⟩
  obtain ⟨Ch, Cc, hCh, hCc, ⟨x0, H⟩⟩ := h CH ComplexParameterFamilyContinuity hC23
  set N : ℕ := 11 + 3 * Cn + ⌈ComplexParameterFamilyContinuity⌉₊ + ⌈CT⌉₊ with hN
  obtain ⟨xk, hxk⟩ := eventually_k_dominates_m_sq Fm (k2R0 N)
  refine ⟨Ch + 1, Cc, by linarith, hCc, max x0 xk, fun x hx i hx1 hH => ?_⟩
  have hC23N : ComplexParameterFamilyContinuity ≤ N := le_trans (Nat.le_ceil ComplexParameterFamilyContinuity) (by exact_mod_cast (by omega : ⌈ComplexParameterFamilyContinuity⌉₊ ≤ N))
  have hCTN : CT ≤ N := le_trans (Nat.le_ceil CT) (by exact_mod_cast (by omega : ⌈CT⌉₊ ≤ N))
  exact remainder_of_corank_remainder (Fm.L x i) (At x hx1 i) N hH hCh (by omega) (by omega) hC23N hCTN
    (hxk x (le_trans (le_max_right _ _) hx) i hH.1.1.2.2.1 hH.1.1.2.2.2.1) (H x (le_trans (le_max_left _ _) hx) i hx1 hH)
end Formalism.MainNotions.KappaEndpoints
