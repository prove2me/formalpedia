-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.prod_one_add_three_div_le_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:49:10.377121+00:00
-- url     : https://prove2.me/submissions/f8357ad0-5fab-4ec6-8e83-7e91f44c47c8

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
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
variable (D : D7) (large₂ : SizeData₂ D)
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (hfk : D.R.f ≤ D.R.k)
    (hg : ∀ i : Fin 2, ((D.R.k : ℝ) * large₂.sc.b) ^ 8 ≤ (D.host.g i : ℝ)) :
    (∏ i : Fin 2, (1 + 3 / (D.host.g i : ℝ))) ^ D.R.f ≤ 2 := by
  have hk5 : (5 : ℝ) ≤ D.R.k := by
    have := D.R.m_add_three_le_k; have := D.R.two_le_m
    exact_mod_cast (by omega : 5 ≤ D.R.k)
  have hb := two_le_scale_b D large₂
  have hkb : (D.R.k : ℝ) ≤ (D.R.k : ℝ) * large₂.sc.b := by nlinarith
  have hk0 : (0 : ℝ) < D.R.k := by linarith
  have h8 : (D.R.k : ℝ) * 12 ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 := by
    have h1 : (D.R.k : ℝ) ^ 8 ≤ ((D.R.k : ℝ) * large₂.sc.b) ^ 8 := pow_le_pow_left₀ hk0.le hkb 8
    have h2 : (D.R.k : ℝ) * 12 ≤ (D.R.k : ℝ) ^ 8 := by
      have h3 : (12 : ℝ) ≤ (D.R.k : ℝ) ^ 7 := by
        calc (12 : ℝ) ≤ 5 ^ 7 := by norm_num
          _ ≤ (D.R.k : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hk5 7
      calc (D.R.k : ℝ) * 12 ≤ (D.R.k : ℝ) * (D.R.k : ℝ) ^ 7 := mul_le_mul_of_nonneg_left h3 hk0.le
        _ = (D.R.k : ℝ) ^ 8 := by ring
    linarith
  have hone : ∀ i : Fin 2, 1 + 3 / (D.host.g i : ℝ) ≤ Real.exp (1 / (4 * (D.R.k : ℝ))) := by
    intro i
    have hgi : (D.R.k : ℝ) * 12 ≤ (D.host.g i : ℝ) := le_trans h8 (hg i)
    have hgp : (0 : ℝ) < (D.host.g i : ℝ) := by nlinarith
    have h1 : 3 / (D.host.g i : ℝ) ≤ 1 / (4 * (D.R.k : ℝ)) := by
      rw [div_le_div_iff₀ hgp (by positivity)]
      nlinarith
    have h2 := Real.add_one_le_exp (1 / (4 * (D.R.k : ℝ)))
    linarith
  have hpos : ∀ i : Fin 2, 0 ≤ 1 + 3 / (D.host.g i : ℝ) := fun i => by positivity
  have hprod : ∏ i : Fin 2, (1 + 3 / (D.host.g i : ℝ)) ≤ Real.exp (1 / (2 * (D.R.k : ℝ))) := by
    rw [Fin.prod_univ_two]
    calc (1 + 3 / (D.host.g 0 : ℝ)) * (1 + 3 / (D.host.g 1 : ℝ))
        ≤ Real.exp (1 / (4 * (D.R.k : ℝ))) * Real.exp (1 / (4 * (D.R.k : ℝ))) :=
          mul_le_mul (hone 0) (hone 1) (hpos 1) (Real.exp_pos _).le
      _ = Real.exp (1 / (2 * (D.R.k : ℝ))) := by
          rw [← Real.exp_add]; congr 1; field_simp; ring
  calc (∏ i : Fin 2, (1 + 3 / (D.host.g i : ℝ))) ^ D.R.f
      ≤ Real.exp (1 / (2 * (D.R.k : ℝ))) ^ D.R.f :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => hpos i) hprod _
    _ = Real.exp ((D.R.f : ℝ) * (1 / (2 * (D.R.k : ℝ)))) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (1 / 2) := by
        apply Real.exp_le_exp.2
        have hf : (D.R.f : ℝ) ≤ D.R.k := by exact_mod_cast hfk
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
    _ ≤ 2 := by
        have h := Real.exp_one_lt_d9
        have h2 : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
        have h3 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
end Formalism.MainNotions.KappaEndpoints
