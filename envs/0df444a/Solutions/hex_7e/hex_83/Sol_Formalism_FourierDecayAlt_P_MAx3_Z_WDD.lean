-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.Z.WDD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:13:58.8553+00:00
-- url     : https://prove2.me/submissions/21a9ed92-87e8-4d7f-bcc7-5e1bc74b349d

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
import Theorems.hex_d2.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx3_G_ev_Gpow
import Theorems.hex_b8.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_c_ne
import Theorems.hex_25.hex_cd.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_I4___ne_02fc5b2f0475
import Theorems.hex_fd.hex_67.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_isFn2_mul
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_isFn2_congr
import Theorems.hex_14.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_isFn2_eq
import Theorems.hex_39.hex_6a.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_isFn2_prod
import Theorems.hex_75.hex_a9.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_inverse_coordinate_function
import Theorems.hex_36.hex_84.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_inverse_conj_coordinate_function
import Theorems.hex_99.hex_ca.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_zeta_function_pair
import Theorems.hex_b1.hex_39.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_conj_zeta_function_pair
import Theorems.hex_57.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_inverse_zeta_function_pair
import Theorems.hex_4f.hex_6a.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_inverse_conj_zeta_function_pair
import Theorems.hex_09.hex_da.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_inverse_gamma_function_pair
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.Z
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.I4 Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par}
variable (hTT : 0 < P.TT) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTT hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.Z
theorem _root_.solution : L.ζ * L.ζb * L.GGi * (L.Di * L.Dbi) = G.Gs P (-1) := by
  have hW := isFn2_mul (isFn2_mul (zeta_function_pair hTT hL hLaw) (conj_zeta_function_pair hTT hL hLaw)) (inverse_gamma_function_pair hTT hL hLaw)
  have hDi := isFn2_mul (inverse_zeta_function_pair hTT hL hLaw) (isFn2_prod L.ci _ _ (inverse_coordinate_function hTT hL hLaw))
  have hDbi := isFn2_mul (inverse_conj_zeta_function_pair hTT hL hLaw) (isFn2_prod L.cbi _ _ (inverse_conj_coordinate_function hTT hL hLaw))
  have h := isFn2_mul hW (isFn2_mul hDi hDbi)
  have hG : IsFn2 (G.Gs P (-1)) (fun q => ((Gq P q ^ (-1 : ℝ) : ℝ) : ℂ)) (fun q => ((Gq P q ^ (-1 : ℝ) : ℝ) : ℂ)) :=
    ⟨_, _, rfl, fun q => G.ev_Gpow P (-1) q, fun q => G.ev_Gpow P (-1) q⟩
  have key : ∀ (a ab p pb n : ℂ), a ≠ 0 → ab ≠ 0 → p ≠ 0 → pb ≠ 0 → n ≠ 0 →
      a * ab * n⁻¹ * ((a⁻¹ * p⁻¹) * (ab⁻¹ * pb⁻¹)) = (p * pb * n)⁻¹ := by
    intro a ab p pb n ha hab hp hpb hn; field_simp
  have hGv : ∀ q : Qp P.r P.TT, ((Gq P q ^ (-1 : ℝ) : ℝ) : ℂ) =
      ((∏ l, q.1.1 l) * (∏ l, conj (q.1.1 l)) * ((Complex.normSq q.1.2 - P.TT : ℝ) : ℂ))⁻¹ := by
    intro q
    rw [Real.rpow_neg_one, Gq, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    congr 2
    exact Finset.prod_congr rfl fun l _ => (Complex.mul_conj (q.1.1 l)).symm
  have hne : ∀ q : Qp P.r P.TT, q.1.2 ≠ 0 ∧ conj q.1.2 ≠ 0 ∧ (∏ l, q.1.1 l) ≠ 0 ∧ (∏ l, conj (q.1.1 l)) ≠ 0 ∧
      ((Complex.normSq q.1.2 - P.TT : ℝ) : ℂ) ≠ 0 := by
    intro q
    have hz : q.1.2 ≠ 0 := I4.ζ_ne hTT.le q
    have hN : Complex.normSq q.1.2 - P.TT ≠ 0 := by
      have := Gq_pos P q; unfold Gq at this
      intro h0; rw [h0, mul_zero] at this; exact lt_irrefl _ this
    refine ⟨hz, (map_ne_zero _).2 hz, Finset.prod_ne_zero_iff.2 fun l _ => I4.c_ne q l,
      Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero _).2 (I4.c_ne q l), by exact_mod_cast hN⟩
  refine isFn2_eq (isFn2_congr h (fun q => ?_) (fun q => ?_)) hG
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hne q
    rw [hGv, Finset.prod_inv_distrib, Finset.prod_inv_distrib]
    exact key _ _ _ _ _ h1 h2 h3 h4 h5
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hne q
    rw [hGv, Finset.prod_inv_distrib, Finset.prod_inv_distrib, mul_comm (∏ l, q.1.1 l)]
    exact key _ _ _ _ _ h2 h1 h4 h3 h5
end Formalism.FourierDecayAlt.P.MAx3.Z
