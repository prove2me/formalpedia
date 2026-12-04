-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.NF.BB_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:01:17.69889+00:00
-- url     : https://prove2.me/submissions/67e6d1fe-a7e6-4731-a900-8b02f3164f47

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
import Theorems.hex_24.hex_24.Thm_Formalism_FourierDecayAlt_P_MAx3_G_kappa_mem_base
import Theorems.hex_8f.hex_80.Thm_Formalism_FourierDecayAlt_P_MAx3_G_shift_matrix_mem_base
import Theorems.hex_41.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_kap_diag
import Theorems.hex_a6.hex_46.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_ev_coord_inv
import Theorems.hex_20.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_sc_bdd
import Theorems.hex_f4.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_vz
import Theorems.hex_01.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_vzb
import Theorems.hex_94.hex_90.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_diag
import Theorems.hex_f8.hex_03.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_sc_mul
import Theorems.hex_b4.hex_2a.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_diag
import Theorems.hex_56.hex_66.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_sc_mul
import Theorems.hex_73.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_mul
import Theorems.hex_3c.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_mul
import Theorems.hex_2b.hex_0c.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_mul
import Theorems.hex_1f.hex_f3.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_diag
import Theorems.hex_c5.hex_4b.Thm_Formalism_FourierDecayAlt_P_Mx5_sc_mul
import Theorems.hex_b3.hex_ef.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_diag
import Theorems.hex_eb.hex_66.Thm_Formalism_FourierDecayAlt_P_Mx6_sc_mul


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable (P : M.Par) (l : ℕ) (L : LevelData (A P (DQ P)) P.r)
variable {P L}
namespace Formalism.FourierDecayAlt.P.MAx3.NF
theorem _root_.solution (hTT : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) : BB P L ≤ bddA P := by
  have hL' := hL
  obtain ⟨-, -, -, -, -, -, hz, -, -, hzbi, -⟩ := hL'
  have hzbiB : L.ζbi ∈ bddA P := by
    rw [hzbi]
    refine sc_bdd P _ _ (Real.sqrt P.TT)⁻¹ (fun q => ?_) (by positivity)
    show ‖evQ P (Ring.inverse (coordQ (TT := P.TT) M.vzb)) q‖ ≤ _
    rw [ev_coord_inv P hTT.le, coordE_vzb, norm_inv, Complex.norm_conj]
    have h1 : P.TT < Complex.normSq q.1.2 := q.2.2
    rw [Complex.normSq_eq_norm_sq] at h1
    have h2 : Real.sqrt P.TT < ‖q.1.2‖ := by
      rw [show ‖q.1.2‖ = Real.sqrt (‖q.1.2‖ ^ 2) from (Real.sqrt_sq (norm_nonneg _)).symm]
      exact Real.sqrt_lt_sqrt hTT.le h1
    exact inv_anti₀ (Real.sqrt_pos.2 hTT) h2.le
  have hzzB : L.ζ * L.ζbi ∈ bddA P := by
    rw [hz, hzbi]
    show sc P (DQ P) (DAlg.fnP (DQ P) _ _) * sc P (DQ P) (DAlg.fnP (DQ P) _ _) ∈ bddA P
    rw [G.sc_mul, MAx1.multiplierPair_mul]
    refine sc_bdd P (coordQ (TT := P.TT) M.vz * Ring.inverse (coordQ (TT := P.TT) M.vzb)) _ 1 (fun q => ?_) zero_le_one
    show ‖evQ P (coordQ (TT := P.TT) M.vz) q * evQ P (Ring.inverse (coordQ (TT := P.TT) M.vzb)) q‖ ≤ 1
    rw [ev_coord_inv P hTT.le]
    show ‖coordE M.vz q.1 * (coordE M.vzb q.1)⁻¹‖ ≤ 1
    rw [coordE_vz, coordE_vzb, norm_mul, norm_inv, Complex.norm_conj]
    by_cases h : ‖q.1.2‖ = 0
    · rw [h]; simp
    · rw [mul_inv_cancel₀ h]
  have hkap : ∀ f : M.Ty P → ℂ, kap P (DQ P) f ∈ bddA P := fun f => by
    refine ⟨G.kappa_mem_base P f, ∑ π, ‖f π‖, fun π π' q => ?_⟩
    rw [kap_diag, Matrix.diagonal_apply]
    split_ifs with h
    · subst h
      rw [G.pfst_alg]
      show ‖evQ P (f π • (1 : SmQ P.r P.TT)) q‖ ≤ _
      rw [G.evQ_smul, show evQ P (1 : SmQ P.r P.TT) q = 1 from rfl, norm_mul, norm_one, mul_one]
      exact Finset.single_le_sum (f := fun π => ‖f π‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ π)
    · show ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hSS : ∀ i, SS P (DQ P) i ∈ bddA P := fun i => by
    refine ⟨G.shift_matrix_mem_base P i, ∑ π, ∑ π' : M.Ty P, |Real.sqrt (M.Nrm P i π)|, fun π π' q => ?_⟩
    simp only [SS, Matrix.of_apply]
    split_ifs
    · rw [G.pfst_alg]
      show ‖evQ P ((((Real.sqrt (M.Nrm P i π') : ℝ) : ℂ)) • (1 : SmQ P.r P.TT)) q‖ ≤ _
      rw [G.evQ_smul, show evQ P (1 : SmQ P.r P.TT) q = 1 from rfl, mul_one, Complex.norm_real, Real.norm_eq_abs]
      refine le_trans ?_ (Finset.single_le_sum (f := fun π => ∑ π' : M.Ty P, |Real.sqrt (M.Nrm P i π)|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ π'))
      exact le_trans (le_of_eq (by simp)) (Finset.single_le_sum (f := fun _ => |Real.sqrt (M.Nrm P i π')|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ π'))
    · show ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine Algebra.adjoin_le fun g hg => ?_
  rcases hg with (hg | ⟨f, rfl⟩) | ⟨i, hi, rfl⟩
  · rw [Set.mem_singleton_iff.1 hg]; exact hzbiB
  · exact hkap f
  · exact mul_mem hzzB (hSS i)
end Formalism.FourierDecayAlt.P.MAx3.NF
