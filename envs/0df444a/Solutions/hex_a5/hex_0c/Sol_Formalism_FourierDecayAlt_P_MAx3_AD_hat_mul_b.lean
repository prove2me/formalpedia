-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AD.hat_mul_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:13:42.327661+00:00
-- url     : https://prove2.me/submissions/f2fea5e5-4214-46f8-ae4b-62c35cc3de78

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_e8.hex_67.Thm_Formalism_FourierDecayAlt_P_MAx3_H_hyp_model
import Theorems.hex_04.hex_c0.Thm_Formalism_FourierDecayAlt_P_MAx3_K_hypV_model
import Theorems.hex_16.hex_34.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_mem_hatSet
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L
noncomputable section
variable (P : M.Par) (L : LevelData (A P (DQ P)) P.r)
variable {P L}
variable (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.AD
theorem _root_.solution {h b : A P (DQ P)} (hh : h ∈ hatSet P L) (hb : b ∈ Submonoid.closure (bddSet P L)) :
    h * b ∈ HB P L := by
  have hS := H.hyp_model hL hLaw
  have hV := K.hypV_model hL hLaw
  have gen : ∀ b' h', b' ∈ Submonoid.closure (bddSet P L) → h' ∈ hatSet P L → b' * h' ∈ HB P L :=
    fun b' h' h1 h2 => Submodule.subset_span ⟨b', h', h1, h2, rfl⟩
  have sumA : ∀ (ts : List (ℂ × A P (DQ P) × ℂ)), (∀ x ∈ ts, x.2.1 ∈ Submonoid.closure (bddSet P L)) →
      (ts.map fun x => x.1 • (x.2.1 * L.Ahat x.2.2)).sum ∈ HB P L := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons a ts ih =>
      rw [List.map_cons, List.sum_cons]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (gen _ _ (hts a (by simp))
        (mem_hatSet.2 (Or.inl ⟨_, rfl⟩)))) (ih fun x hx => hts x (by simp [hx]))
  have sumV : ∀ (ts : List (ℂ × A P (DQ P) × ℂ)), (∀ x ∈ ts, x.2.1 ∈ Submonoid.closure (bddSet P L)) →
      (ts.map fun x => x.1 • (x.2.1 * L.Ahatv x.2.2)).sum ∈ HB P L := by
    intro ts hts
    induction ts with
    | nil => simp
    | cons a ts ih =>
      rw [List.map_cons, List.sum_cons]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (gen _ _ (hts a (by simp))
        (mem_hatSet.2 (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))) (ih fun x hx => hts x (by simp [hx]))
  rcases mem_hatSet.1 hh with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨t, ht⟩ := hS.ahat b hb
    rw [ht]; exact gen _ _ hb (mem_hatSet.2 (Or.inl ⟨_, rfl⟩))
  · obtain ⟨t, ts, hts, e⟩ := hS.r0 b hb y
    rw [e]; exact Submodule.add_mem _ (gen _ _ hb (mem_hatSet.2 (Or.inr (Or.inl ⟨_, rfl⟩)))) (sumA ts hts)
  · obtain ⟨t, ht⟩ := hV.ahatv b hb
    rw [ht]; exact gen _ _ hb (mem_hatSet.2 (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))
  · obtain ⟨t, ts, hts, e⟩ := hV.r0v b hb y
    rw [e]; exact Submodule.add_mem _ (gen _ _ hb (mem_hatSet.2 (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))))) (sumV ts hts)
end Formalism.FourierDecayAlt.P.MAx3.AD
