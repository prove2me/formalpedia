-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.H.normal_form_two_raising
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:47:24.702075+00:00
-- url     : https://prove2.me/submissions/7402c5f2-8b5d-4d6e-8dac-8af8e3fdd698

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
import Theorems.hex_fb.hex_be.Thm_Formalism_FourierDecayAlt_P_MAx3_H_mem2
import Theorems.hex_ae.hex_84.Thm_Formalism_FourierDecayAlt_P_MAx3_H_cons_hats
import Theorems.hex_66.hex_ad.Thm_Formalism_FourierDecayAlt_P_MAx3_H_span_mul
import Theorems.hex_3e.hex_1a.Thm_Formalism_FourierDecayAlt_P_MAx3_H_bAPQ
import Theorems.hex_83.hex_01.Thm_Formalism_FourierDecayAlt_P_MAx3_H_bRPQ
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} {L : LevelData A r} {S : Submonoid A}
namespace Formalism.FourierDecayAlt.P.MAx3.H
theorem _root_.solution (hS : Hyp L S) (y : ℂ) {d ℓ : ℕ} {x : A} (hx : x ∈ NormalFormTwo L S d ℓ) :
    L.R0 y * x ∈ NormalFormTwo L S d (ℓ + 1) := by
  refine span_mul _ (fun x hx => ?_) hx
  obtain ⟨b, hb, i, i', H, h1, h2, h3, rfl⟩ := hx
  obtain ⟨t, ts, hts, e⟩ := hS.r0 b hb y
  obtain ⟨cs, hcs⟩ := bRPQ (L := L) b (y + t) i i' H
  have e2 : L.R0 y * tm L b i i' H = (b * L.R0 (y + t) * (L.Di ^ i * L.Dbi ^ i') * H.prod) +
      (ts.map fun x => x.1 • (x.2.1 * L.Ahat x.2.2 * (L.Di ^ i * L.Dbi ^ i') * H.prod)).sum := by
    unfold tm
    rw [← mul_assoc, ← mul_assoc, e, add_mul, add_mul, ← List.sum_map_mul_right, ← List.sum_map_mul_right]
    congr 1
    congr 1
    refine List.map_congr_left fun x _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc]
  have hlen : (L.R0 (y + t - i) :: H).length = ℓ + 1 := by simp [h2]
  rw [e2, hcs]
  refine Submodule.add_mem _ (Submodule.add_mem _ (mem2 hb h1 hlen (cons_hats (Or.inr ⟨_, rfl⟩) h3))
    (sum_mem_normal_form_two _ _ fun x _ => Submodule.smul_mem _ _ (mem2 (S.mul_mem hb hS.drb) h1 (by simp [h2])
      (cons_hats (Or.inl ⟨_, rfl⟩) h3)))) (sum_mem_normal_form_two _ _ fun x hx => ?_)
  rw [bAPQ]
  exact Submodule.smul_mem _ _ (mem2 (hts x hx) h1 (by simp [h2]) (cons_hats (Or.inl ⟨_, rfl⟩) h3))
where
  sum_mem_normal_form_two {ι : Type} (ts : List ι) (f : ι → A) (h : ∀ x ∈ ts, f x ∈ NormalFormTwo L S d (ℓ + 1)) :
      (ts.map f).sum ∈ NormalFormTwo L S d (ℓ + 1) := by
    induction ts with
    | nil => simp
    | cons a ts ih =>
      rw [List.map_cons, List.sum_cons]
      exact Submodule.add_mem _ (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
end Formalism.FourierDecayAlt.P.MAx3.H
