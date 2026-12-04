-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.PG.CP_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:26:10.426632+00:00
-- url     : https://prove2.me/submissions/b514c44f-7689-4a0e-94c6-4ea9ad6133c5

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
import Theorems.hex_19.hex_2f.Thm_Formalism_FourierDecayAlt_P_MAx3_G_polyIn_const_mul
import Theorems.hex_63.hex_9d.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDi
import Theorems.hex_b6.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memDbi
import Theorems.hex_e1.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDi
import Theorems.hex_0f.hex_94.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memDbi
import Theorems.hex_ba.hex_b7.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memPow
import Theorems.hex_fb.hex_be.Thm_Formalism_FourierDecayAlt_P_MAx3_H_mem2
import Theorems.hex_87.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_lagrange
import Theorems.hex_7d.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_lagrange
import Theorems.hex_2f.hex_26.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_Gs_comm_cl
import Theorems.hex_c0.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_Gs_comm_SB
import Theorems.hex_04.hex_54.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_conj_word
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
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
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.PG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.G
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r}
variable (hTT : 0 ≤ P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTT hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.PG
theorem _root_.solution {d ℓ : ℕ} {b : A P (DQ P)} (hb : b ∈ I4.SB L) {i i' : ℕ} {H : List (A P (DQ P))}
    (h1 : i + i' = d) (h2 : H.length = ℓ) (h3 : ∀ h ∈ H, h ∈ plusHats L) : CP L d ℓ (tm L b i i' H) := by
  obtain ⟨Hf, k1, k2, k3, k4⟩ := conj_word hTT hL hLaw H h3
  have hpoly := polyIn_const_mul (b * (L.Di ^ i * L.Dbi ^ i')) k4
  obtain ⟨a, ha⟩ := hpoly
  obtain ⟨lam, hlam⟩ := lagrange (fun t => b * (L.Di ^ i * L.Dbi ^ i') * (Hf t).prod) _ a ha
  have hF : ∀ t, b * (L.Di ^ i * L.Dbi ^ i') * (Hf t).prod ∈ NormalFormTwo L (I4.SB L) d ℓ := fun t =>
    mem2 hb h1 (by rw [k1, h2]) (k2 t)
  refine ⟨H.length * (P.r + 1), fun k => if k ∈ Finset.range (H.length * (P.r + 1) + 1) then a k else 0,
    fun k => ?_, fun s => ?_⟩
  · dsimp only
    split_ifs with hk
    · rw [hlam k hk]
      exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hF _)
    · exact Submodule.zero_mem _
  · have hD : Gs P (-s) * (b * (L.Di ^ i * L.Dbi ^ i')) = b * (L.Di ^ i * L.Dbi ^ i') * Gs P (-s) := by
      rw [← mul_assoc, Gs_comm_SB hTT hL hLaw (-s) hb, mul_assoc, mul_assoc,
        Gs_comm_cl hTT hL hLaw (-s) (Subring.mul_mem _ (memPow L (memDi L) i) (memPow L (memDbi L) i'))]
    have e1 : Gs P (-s) * tm L b i i' H * Gs P s = b * (L.Di ^ i * L.Dbi ^ i') * (Gs P (-s) * H.prod * Gs P s) := by
      unfold tm
      rw [← mul_assoc (Gs P (-s)), hD]; simp only [mul_assoc]
    rw [e1, k3 s]
    have hs := ha (s : ℂ)
    dsimp only at hs ⊢
    rw [hs]
    exact Finset.sum_congr rfl fun k hk => by rw [if_pos hk]
end Formalism.FourierDecayAlt.P.MAx3.PG
