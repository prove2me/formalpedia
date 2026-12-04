-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.Z.hsa_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:04:15.001894+00:00
-- url     : https://prove2.me/submissions/9fb7e265-b915-4576-b96f-a12a32d9efc8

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
import Theorems.hex_c4.hex_51.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_isFnP_pow
import Theorems.hex_0c.hex_0e.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_SB_comm_fnP
import Theorems.hex_ca.hex_c6.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_Ph_memZ
import Theorems.hex_5e.hex_a0.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_word_memZ
import Theorems.hex_01.hex_91.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_SB_memZ
import Theorems.hex_6c.hex_01.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_Ph_memZ_mul
import Theorems.hex_15.hex_2f.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_Gspow_memZ
import Theorems.hex_95.hex_8a.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_mid_id
import Theorems.hex_6a.hex_54.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_DWD_pow
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_6f.hex_88.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GGi
import Theorems.hex_af.hex_6b.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m___020c678e767a
import Theorems.hex_98.hex_ca.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__b_202003117e66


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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R MeasureTheory Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.AD Formalism.FourierDecayAlt.P.MAx3.L
open Formalism.FourierDecayAlt.P.RuleGD
open ComplexConjugate
open Formalism.FourierDecayAlt.P.MAx2.Jet (Phi)
open Formalism.FourierDecayAlt.P.MAx3.I4 (SB)
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.Z
theorem _root_.solution {N : ℕ} (f : M.Ty P → ℂ) {χ : ℝ → ℝ} (hχ : admitted χ) {x : A P (DQ P)} (hx : x ∈ NFD L N) :
    ∀ φ, admitted φ → Ph P φ * L.Di ^ N * ((L.ζ * L.ζb * L.GGi) ^ N * kap P (DQ P) f * x * Ph P χ) ∈ Z P L N := by
  intro φ hφ
  obtain ⟨hD, hDi, hDb, hDbi, -⟩ := fnP_D hL
  have hW : IsFnP (L.ζ * L.ζb * L.GGi) :=
    isFnP_mul (isFnP_mul (fns_fnP hL (m_ζ L)) (fns_fnP hL (m_ζb L))) (fns_fnP hL (m_GGi L))
  have hk : kap P (DQ P) f ∈ SB L := Submonoid.subset_closure (Or.inl (Or.inl (Or.inr ⟨f, rfl⟩)))
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b2, H2, hb2, hH2, hl2, rfl⟩ := hx
    have hβ : kap P (DQ P) f * b2 ∈ SB L := Submonoid.mul_mem _ hk hb2
    have hmid := mid_id (1 : A P (DQ P)) (kap P (DQ P) f) b2 (L.Di ^ N) ((L.ζ * L.ζb * L.GGi) ^ N) (L.Dbi ^ N)
      (by simp) (SB_comm_fnP hL hLaw hβ (isFnP_mul (isFnP_pow hDi N) (isFnP_pow hW N))).symm
    rw [DWD_pow hTTp hL hLaw, one_mul, mul_one] at hmid
    have e : Ph P φ * L.Di ^ N * ((L.ζ * L.ζb * L.GGi) ^ N * kap P (DQ P) f * (b2 * L.Dbi ^ N * H2.prod) * Ph P χ) =
        Ph P φ * ((kap P (DQ P) f * b2) * (G.Gs P (-1) ^ N * (H2.prod * Ph P χ))) := by
      calc Ph P φ * L.Di ^ N * ((L.ζ * L.ζb * L.GGi) ^ N * kap P (DQ P) f * (b2 * L.Dbi ^ N * H2.prod) * Ph P χ)
          = Ph P φ * (L.Di ^ N * ((L.ζ * L.ζb * L.GGi) ^ N * kap P (DQ P) f * (b2 * L.Dbi ^ N))) *
            (H2.prod * Ph P χ) := by simp only [mul_assoc]
        _ = _ := by rw [hmid]; simp only [mul_assoc]
    rw [e]
    have z1 : H2.prod * Ph P χ ∈ Z P L (0 + H2.length) :=
      word_memZ hTTp hL hLaw H2 (fun h hh => Or.inl (Or.inl (hH2 h hh))) (Ph_memZ hχ)
    rw [zero_add, hl2] at z1
    exact Ph_memZ_mul hTTp hL hLaw hφ (SB_memZ hTTp hL hLaw hβ (Gspow_memZ hTTp hL hLaw N z1))
  | zero => simp
  | add u v _ _ hu hv => rw [mul_add, add_mul, mul_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm]; exact Submodule.smul_mem _ c hu
end Formalism.FourierDecayAlt.P.MAx3.Z
