-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.pbc_blockLatV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:02:39.645803+00:00
-- url     : https://prove2.me/submissions/c7ecd9ee-c8a0-4495-9908-7c8b78c0b87d

import Definitions.hex_af.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStmt
import Definitions.hex_b3.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstNormRealNonneg
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_e2.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsdFormConjRewrite
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_88.hex_0e.Def_Formalism_LatticeRigidity_HeightMinimum_SqrtAbsNormLeProd
import Definitions.hex_30.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCBlk
import Theorems.hex_37.hex_10.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_f_eq_deg
import Theorems.hex_41.hex_86.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_lat_facts
import Theorems.hex_17.hex_bc.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_dual_smul_mem
import Theorems.hex_60.hex_08.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_mfac_nonneg
import Theorems.hex_e2.hex_91.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_sum_le
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_f6.hex_85.Thm_Formalism_FourierDecayAlt_P_box_sum_lattice
import Theorems.hex_38.hex_9f.Thm_Formalism_FourierDecayAlt_P_degreeFacts_statement
import Theorems.hex_bb.hex_1f.Thm_Formalism_SA_P_smoothedSumBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset NumberField
namespace Formalism.FourierDecayAlt.P.PBC
theorem _root_.solution : PBC.BlockLatV := by
  obtain ⟨C0, hC0, hbox⟩ := Formalism.FourierDecayAlt.P.box_sum_lattice Formalism.SA.P.smoothedSumBound
  refine ⟨2 * 3 ^ C.Kst * C0, by
    have : (1 : ℝ) ≤ 3 ^ C.Kst := one_le_pow₀ (by norm_num)
    nlinarith, ?_⟩
  intro E _ _ _ Wp Wq _ _ _ _ S hg1 hg2 hU b s _hb _hs
  have hg : 0 < S.g := Nat.mul_pos hg1 hg2
  obtain ⟨i1, i2, hcov⟩ := GlobalTheory.lat_facts S hg hU b s
  refine ⟨i1, i2, hcov, GlobalTheory.dual_smul_mem _ _ (by exact_mod_cast hg.ne'), ?_⟩
  intro Λ hΛ hvol
  have hf : 1 ≤ S.f := by
    rw [GlobalTheory.f_eq_deg S]; exact (Formalism.FourierDecayAlt.P.degreeFacts_statement E).2.2
  have hbound : 1 + ((3 : ℝ) ^ C.Kst) ^ S.f * C0 ^ S.f ≤ (2 * 3 ^ C.Kst * C0) ^ S.f := by
    have h1 : (1 : ℝ) ≤ (3 ^ C.Kst * C0) ^ S.f := one_le_pow₀ (by
      have : (1 : ℝ) ≤ 3 ^ C.Kst := one_le_pow₀ (by norm_num)
      nlinarith)
    have h2 : (2 : ℝ) ≤ 2 ^ S.f := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ S.f := pow_le_pow_right₀ (by norm_num) hf
    rw [← mul_pow, mul_assoc, mul_pow 2]
    nlinarith
  have hsum := GlobalTheory.sum_le S hg hU b s C0 hC0 (hbox E) Λ hΛ hvol
  have hF0 : ∀ σ : crystallineComparison.dualSet (PBC.latV S (J.LaB E S.g S.G.r b s)),
      0 ≤ crystallineComparison.mL C.Kst Λ ((S.g : ℝ) • (σ : crystallineComparison.V S.f)) :=
    fun σ => Finset.prod_nonneg fun v _ => GlobalTheory.mfac_nonneg _ _ _ (hΛ v).1 (norm_nonneg _)
  have hS : Summable (fun σ : crystallineComparison.dualSet (PBC.latV S (J.LaB E S.g S.G.r b s)) =>
      crystallineComparison.mL C.Kst Λ ((S.g : ℝ) • (σ : crystallineComparison.V S.f))) :=
    summable_of_sum_le hF0 (fun T => (hsum T).trans hbound)
  exact ⟨hS, hS.tsum_le_of_sum_le fun T => (hsum T).trans hbound⟩
end Formalism.FourierDecayAlt.P.PBC
