-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.fm_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:42.967595+00:00
-- url     : https://prove2.me/submissions/4e4a3880-ee89-4b12-9efb-b9933e5eee4a

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_2b.hex_96.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_evD_cjD
import Theorems.hex_44.hex_18.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_fe_alg
import Theorems.hex_1f.hex_48.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_fm_diag
import Theorems.hex_0a.hex_24.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_fm_scalar
import Theorems.hex_b8.hex_63.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_fm_mul
import Theorems.hex_9c.hex_b5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_fm_star
import Theorems.hex_b9.hex_28.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_star_scalar_fnP
import Theorems.hex_94.hex_29.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_scalar_mul_fnP
import Theorems.hex_f4.hex_a7.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_rep_Dr
import Theorems.hex_b7.hex_08.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_rep_Drb
import Theorems.hex_87.hex_94.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_rep_Dri
import Theorems.hex_77.hex_22.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_rep_Drbi
import Theorems.hex_26.hex_54.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_zeta_eq_scalar_matrix
import Theorems.hex_90.hex_19.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_rep_zb
import Theorems.hex_7b.hex_ff.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_rep_zi
import Theorems.hex_bb.hex_2c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_rep_zbi
import Theorems.hex_d2.hex_82.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__D_2cc7bbe7e03d
import Theorems.hex_ba.hex_0a.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__R_d6fbb53f416f
import Theorems.hex_53.hex_1f.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__Db_63e749a3e5d0
import Theorems.hex_7e.hex_0a.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_norm__D_f6df5a3578f7
import Theorems.hex_99.hex_5b.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_norm__R_74c1475bf237
import Theorems.hex_e7.hex_bf.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD_izi
import Theorems.hex_30.hex_7b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD_izbi
import Theorems.hex_46.hex_24.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_norm_izi
import Theorems.hex_e8.hex_d3.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_norm_izbi
import Theorems.hex_6e.hex_fc.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_kap_eq
import Theorems.hex_16.hex_7e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_fm_SS
import Theorems.hex_7d.hex_ac.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_eq
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_6a.hex_41.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_eq
import Theorems.hex_79.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_eq
import Theorems.hex_1e.hex_78.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_kap_eq
import Theorems.hex_7e.hex_a7.Thm_Formalism_FourierDecayAlt_P_MAx1_kap_eq
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_63.hex_f6.Thm_Formalism_FourierDecayAlt_P_Mx4_kap_eq
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_04.hex_51.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_eq
import Theorems.hex_80.hex_3b.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_eq
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_5d.hex_d3.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_eq
import Theorems.hex_58.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_eq
import Theorems.hex_ae.hex_5b.Thm_Formalism_FourierDecayAlt_P_Wd10_kap_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
variable {P} {L : LevelData (A P (DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution (hTT : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) {x : A P (DQ P)} (hx : x ∈ bddSet P L) :
    FM P x ∧ star x ∈ bddSet P L := by
  obtain ⟨-, -, hc, hci, hcb, hcbi, hz, hzi, hzb, hzbi, -, -, -, -, -⟩ := hL
  have hT := hTT.le
  rcases hx with (((rfl | rfl | rfl | rfl) | ⟨g, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · refine ⟨?_, ?_⟩
    · rw [rep_zi hzi]
      exact fm_scalar P _ ⟨_, _, by rw [cjD_izi hT], norm_izi hTT⟩
    · have : star L.ζi = L.ζbi := by rw [rep_zi hzi, rep_zbi hzbi, star_scalar_fnP]
      rw [this]; exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
  · refine ⟨?_, ?_⟩
    · rw [rep_zbi hzbi]
      exact fm_scalar P _ ⟨_, _, by rw [cjD_izbi hT], norm_izbi hTT⟩
    · have : star L.ζbi = L.ζi := by rw [rep_zi hzi, rep_zbi hzbi, star_scalar_fnP]
      rw [this]; exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
  · have e1 : L.D * L.Dbi = Matrix.scalar (M.Ty P) ((DQ P).fnP (βD P) (βDb P)) := by
      rw [LevelData.D, LevelData.Dbi, rep_Dr hc, zeta_eq_scalar_matrix hz, rep_zbi hzbi, rep_Drbi hcbi, scalar_mul_fnP,
        scalar_mul_fnP, scalar_mul_fnP]; rfl
    have e2 : L.Db * L.Di = Matrix.scalar (M.Ty P) ((DQ P).fnP (βDb P) (βD P)) := by
      rw [LevelData.Db, LevelData.Di, rep_Drb hcb, rep_zb hzb, rep_zi hzi, rep_Dri hci, scalar_mul_fnP,
        scalar_mul_fnP, scalar_mul_fnP]; rfl
    refine ⟨?_, ?_⟩
    · rw [e1]; exact fm_scalar P _ ⟨_, _, by rw [cjD_βD hT], norm_βD hT⟩
    · have : star (L.D * L.Dbi) = L.Db * L.Di := by rw [e1, e2, star_scalar_fnP]
      rw [this]; exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
  · have e1 : L.D * L.Dbi = Matrix.scalar (M.Ty P) ((DQ P).fnP (βD P) (βDb P)) := by
      rw [LevelData.D, LevelData.Dbi, rep_Dr hc, zeta_eq_scalar_matrix hz, rep_zbi hzbi, rep_Drbi hcbi, scalar_mul_fnP,
        scalar_mul_fnP, scalar_mul_fnP]; rfl
    have e2 : L.Db * L.Di = Matrix.scalar (M.Ty P) ((DQ P).fnP (βDb P) (βD P)) := by
      rw [LevelData.Db, LevelData.Di, rep_Drb hcb, rep_zb hzb, rep_zi hzi, rep_Dri hci, scalar_mul_fnP,
        scalar_mul_fnP, scalar_mul_fnP]; rfl
    refine ⟨?_, ?_⟩
    · rw [e2]
      refine fm_scalar P _ ⟨_, 1, by rw [cjD_βDb hT], fun q => ?_⟩
      rw [← cjD_βD hT, evD_cjD, Complex.norm_conj]; exact norm_βD hT q
    · have : star (L.Db * L.Di) = L.D * L.Dbi := by rw [e1, e2, star_scalar_fnP]
      rw [this]; exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
  · refine ⟨?_, ?_⟩
    · rw [kap_eq]; exact fm_diag P _ fun π => fe_alg P _
    · have : star (kap P (DQ P) g) = kap P (DQ P) fun π => starRingEnd ℂ (g π) := by
        rw [kap_eq, kap_eq, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
        congr 1; funext π
        exact (algebraMap_star_comm (g π)).symm
      rw [this]; exact Or.inl (Or.inl (Or.inr ⟨_, rfl⟩))
  · have e3 : L.Drb * L.Dri = Matrix.scalar (M.Ty P) ((DQ P).fnP (βR P) (βRb P)) := by
      rw [rep_Drb hcb, rep_Dri hci, scalar_mul_fnP]; rfl
    refine ⟨?_, ?_⟩
    · rw [e3]
      exact fm_mul P (fm_scalar P _ ⟨_, _, by rw [cjD_βR hT], norm_βR hT⟩) (fm_SS i)
    · exact Or.inr ⟨i, hi, rfl⟩
  · have e3 : L.Drb * L.Dri = Matrix.scalar (M.Ty P) ((DQ P).fnP (βR P) (βRb P)) := by
      rw [rep_Drb hcb, rep_Dri hci, scalar_mul_fnP]; rfl
    refine ⟨?_, ?_⟩
    · rw [e3]
      exact fm_star P (fm_mul P (fm_scalar P _ ⟨_, _, by rw [cjD_βR hT], norm_βR hT⟩) (fm_SS i))
    · rw [star_star]; exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
