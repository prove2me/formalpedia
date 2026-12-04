-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.core2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:47:39.527516+00:00
-- url     : https://prove2.me/submissions/5a3c55a2-5b10-4e9d-b813-71c635500ef7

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
import Theorems.hex_11.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx3_F_plusWord_letters_plus
import Theorems.hex_b5.hex_91.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_pow
import Theorems.hex_70.hex_82.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_smul
import Theorems.hex_ae.hex_fe.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_injective
import Theorems.hex_b3.hex_8b.Thm_Formalism_FourierDecayAlt_P_MAx3_F_matrix_two_map
import Theorems.hex_28.hex_95.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_wt
import Theorems.hex_e7.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx3_F_rel_ofWord
import Theorems.hex_25.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx3_F_lam_rel
import Theorems.hex_55.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx3_F_free_embM
import Theorems.hex_1d.hex_5a.Thm_Formalism_FourierDecayAlt_P_MAx3_F_embM_free
import Theorems.hex_44.hex_11.Thm_Formalism_FourierDecayAlt_P_MAx3_F_ins_inj_last
import Theorems.hex_74.hex_2e.Thm_Formalism_FourierDecayAlt_P_MAx3_F_free_of_last_map
import Theorems.hex_28.hex_11.Thm_Formalism_FourierDecayAlt_P_MAx3_F_free_of_last_diagonal
import Theorems.hex_ee.hex_c5.Thm_Formalism_FourierDecayAlt_P_MAx3_F_freeOf2_mul
import Theorems.hex_fd.hex_55.Thm_Formalism_FourierDecayAlt_P_MAx3_F_map_embM_mul
import Theorems.hex_10.hex_7a.Thm_Formalism_FourierDecayAlt_P_MAx3_F_map_embM_conjT
import Theorems.hex_af.hex_23.Thm_Formalism_FourierDecayAlt_P_MAx3_F_diffZero_natural
import Theorems.hex_bf.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx3_F_core1
import Theorems.hex_99.hex_c0.Thm_Formalism_FourierDecayAlt_P_MAx3_F_TT_free
import Theorems.hex_c8.hex_c9.Thm_Formalism_FourierDecayAlt_P_Fr10_freeOf2_mul
import Theorems.hex_2d.hex_13.Thm_Formalism_FourierDecayAlt_P_Fr4_freeOf2_mul
import Theorems.hex_af.hex_a6.Thm_Formalism_FourierDecayAlt_P_Fr6_core1
import Theorems.hex_4e.hex_a8.Thm_Formalism_FourierDecayAlt_P_Fr7_freeOf2_mul
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_28.hex_2c.Thm_Formalism_FourierDecayAlt_P_Wd10_freeOf2_mul
import Theorems.hex_50.hex_eb.Thm_Formalism_FourierDecayAlt_P_Wd11_freeOf2_mul
import Theorems.hex_17.hex_52.Thm_Formalism_FourierDecayAlt_P_Wd1_ins_mul
import Theorems.hex_6a.hex_72.Thm_Formalism_FourierDecayAlt_P_Wd1_ins_star
import Theorems.hex_ad.hex_d4.Thm_Formalism_FourierDecayAlt_P_Wd3_ins_mul
import Theorems.hex_de.hex_2c.Thm_Formalism_FourierDecayAlt_P_Wd4_freeOf2_mul
import Theorems.hex_46.hex_54.Thm_Formalism_FourierDecayAlt_P_Wd5_freeOf2_mul
import Theorems.hex_44.hex_4a.Thm_Formalism_FourierDecayAlt_P_Wd7_freeOf2_mul
import Theorems.hex_75.hex_26.Thm_Formalism_FourierDecayAlt_P_Wd7_ins_mul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_Wd7_ins_star
import Theorems.hex_6b.hex_e1.Thm_Formalism_FourierDecayAlt_P_Wd7_insert_diagScalar_mul_of_free
import Theorems.hex_f9.hex_bc.Thm_Formalism_FourierDecayAlt_P_Wd7_insert_mul_diagScalar
import Theorems.hex_42.hex_fa.Thm_Formalism_FourierDecayAlt_P_Wd9_freeOf2_mul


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
set_option maxHeartbeats 1000000
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution (hFC : ∀ (S : Type) [Fintype S] [DecidableEq S] (w : List (Letter ℂ S)), M.CutWord P l w →
      FrameConcl P (DQ P) l L w)
    (Y : ℝ) (w : List ℝ) (hcw : M.CutWord P l (wordP (Y :: w))) :
    (abelian₂ L (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ))ᴴ *
        DnM L (ofWord L (startM P (DQ P) l) (wordP w)) w.length ((Y : ℝ) : ℂ) *
        abelian₂ L (ofWord L (startM P (DQ P) l) (wordP w)) ((Y : ℝ) : ℂ) =
      d0 (wt L ^ w.length * (ofWord L (startM P (DQ P) l) (wordP w)).c * (ofWord L (startM P (DQ P) l) (wordP w)).F) *
        (TTw (startM P (DQ P) l).QQ ((wordP w).map liftL) ((Y : ℝ) : ℂ)).map resM *
        d0 (ofWord L (startM P (DQ P) l) (wordP w)).Fi := by
  set st := startM P (DQ P) l
  set f := ofWord L st (wordP w)
  set f' := ofWord L st ((wordP w).map liftL)
  have hR : Rel f f' := rel_ofWord L st (wordP w) (plusWord_letters_plus w)
  have hΛ : abelian₂ L f' ((Y : ℝ) : ℂ) = (abelian₂ L f ((Y : ℝ) : ℂ)).map embM := lam_rel L hR _
  have hDg : Dg f' ((Y : ℝ) : ℂ) = (Dg f ((Y : ℝ) : ℂ)).map embM := by
    unfold Dg; rw [matrix_two_map, hR.q, hR.xi, hR.x]; simp only [embM_zero, embM_smul]
  have hTT := TT_free (P := P) (l := l) L Y w
  set TT := TTw st.QQ ((wordP w).map liftL) ((Y : ℝ) : ℂ)
  have hc1 := core1 hFC Y w hcw
  rw [hΛ, hDg, hR.c, hR.F, hR.Fi] at hc1

  have hb1 : FreeOf (Fin.last w.length) (wt L ^ (w.length + 1) * embM f.c) := by
    rw [← embM_wt, ← embM_pow, ← embM_mul]; exact embM_free _
  have hb2 : FreeOf (Fin.last w.length) (wt L ^ w.length * embM f.c * embM f.F) := by
    rw [← embM_wt, ← embM_pow, ← embM_mul, ← embM_mul]; exact embM_free _
  have hL1 : star (ins (Fin.last w.length) ((abelian₂ L f ((Y : ℝ) : ℂ)).map embM)) *
      (wt L ^ (w.length + 1) * (embM f.c * ins (Fin.last w.length) ((Dg f ((Y : ℝ) : ℂ)).map embM))) *
      ins (Fin.last w.length) ((abelian₂ L f ((Y : ℝ) : ℂ)).map embM) =
      ins (Fin.last w.length) (((abelian₂ L f ((Y : ℝ) : ℂ)).map embM)ᴴ *
        (d0 (wt L ^ (w.length + 1) * embM f.c) * (Dg f ((Y : ℝ) : ℂ)).map embM) *
        (abelian₂ L f ((Y : ℝ) : ℂ)).map embM) := by
    rw [Formalism.FourierDecayAlt.P.Wd1.ins_star _ _ (free_of_last_map _), ← mul_assoc (wt L ^ (w.length + 1)),
      ← Formalism.FourierDecayAlt.P.Wd7.insert_diagScalar_mul_of_free _ _ _ hb1]
    rw [← Formalism.FourierDecayAlt.P.Wd1.ins_mul _ _ _ (by rw [← map_embM_conjT]; exact free_of_last_map _)]
    rw [← Formalism.FourierDecayAlt.P.Wd1.ins_mul _ _ _ (freeOf2_mul (by rw [← map_embM_conjT]; exact free_of_last_map _)
      (freeOf2_mul (free_of_last_diagonal hb1) (free_of_last_map _)))]
  have hR1 : (wt L ^ w.length * embM f.c) * embM f.F * ins (Fin.last w.length) TT * embM f.Fi =
      ins (Fin.last w.length) (d0 (wt L ^ w.length * embM f.c * embM f.F) * TT * d0 (embM f.Fi)) := by
    rw [Formalism.FourierDecayAlt.P.Wd7.insert_mul_diagScalar, Formalism.FourierDecayAlt.P.Wd7.insert_diagScalar_mul_of_free _ _ _ hb2]
  rw [hL1, hR1] at hc1
  have hinj := ins_inj_last (freeOf2_mul (freeOf2_mul (by rw [← map_embM_conjT]; exact free_of_last_map _)
      (freeOf2_mul (free_of_last_diagonal hb1) (free_of_last_map _))) (free_of_last_map _))
    (freeOf2_mul (freeOf2_mul (free_of_last_diagonal hb2) hTT) (free_of_last_diagonal (embM_free _))) hc1

  have hTTe : TT = (TT.map resM).map embM := Matrix.ext fun i j => free_embM (hTT i j)
  have hL2 : ((abelian₂ L f ((Y : ℝ) : ℂ)).map embM)ᴴ * (d0 (wt L ^ (w.length + 1) * embM f.c) * (Dg f ((Y : ℝ) : ℂ)).map embM) *
      (abelian₂ L f ((Y : ℝ) : ℂ)).map embM =
      ((abelian₂ L f ((Y : ℝ) : ℂ))ᴴ * DnM L f w.length ((Y : ℝ) : ℂ) * abelian₂ L f ((Y : ℝ) : ℂ)).map embM := by
    rw [map_embM_mul, map_embM_mul, map_embM_conjT]
    unfold DnM
    rw [map_embM_mul, diffZero_natural, embM_mul, embM_pow, embM_wt]
  have hR2 : d0 (wt L ^ w.length * embM f.c * embM f.F) * TT * d0 (embM f.Fi) =
      (d0 (wt L ^ w.length * f.c * f.F) * TT.map resM * d0 f.Fi).map embM := by
    rw [map_embM_mul, map_embM_mul, diffZero_natural, diffZero_natural, ← hTTe, embM_mul, embM_mul, embM_pow, embM_wt]
  rw [hL2, hR2] at hinj
  exact Matrix.ext fun i j => embM_injective (congrFun (congrFun hinj i) j)
end Formalism.FourierDecayAlt.P.MAx3.F
