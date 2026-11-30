-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr4.minus_free
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:08:38.255042+00:00
-- url     : https://prove2.me/submissions/0691eea3-6349-43dd-bbda-ab74742e9aa6

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Theorems.hex_30.hex_85.Thm_Formalism_FourierDecayAlt_P_Fr4_free_one
import Theorems.hex_45.hex_37.Thm_Formalism_FourierDecayAlt_P_Fr4_free_zero
import Theorems.hex_ff.hex_38.Thm_Formalism_FourierDecayAlt_P_Fr4_free_mul
import Theorems.hex_63.hex_36.Thm_Formalism_FourierDecayAlt_P_Fr4_free_add
import Theorems.hex_1d.hex_b8.Thm_Formalism_FourierDecayAlt_P_Fr4_free_sub
import Theorems.hex_ca.hex_78.Thm_Formalism_FourierDecayAlt_P_Fr4_free_neg
import Theorems.hex_c9.hex_00.Thm_Formalism_FourierDecayAlt_P_Fr4_free_smul
import Theorems.hex_64.hex_76.Thm_Formalism_FourierDecayAlt_P_Fr4_free_io
import Theorems.hex_2d.hex_13.Thm_Formalism_FourierDecayAlt_P_Fr4_freeOf2_mul
import Theorems.hex_4c.hex_09.Thm_Formalism_FourierDecayAlt_P_Fr4_freeOf2_transpose
import Theorems.hex_93.hex_ee.Thm_Formalism_FourierDecayAlt_P_Fr4_freeOf2_matrix_entries
import Theorems.hex_01.hex_42.Thm_Formalism_FourierDecayAlt_P_Fr4_freeOf2_rmatrix_transpose
import Theorems.hex_61.hex_2a.Thm_Formalism_FourierDecayAlt_P_Fr4_free_m
import Theorems.hex_fc.hex_e2.Thm_Formalism_FourierDecayAlt_P_Fr4_free_DD
import Theorems.hex_e1.hex_32.Thm_Formalism_FourierDecayAlt_P_Fr4_free_tz
import Theorems.hex_ad.hex_ad.Thm_Formalism_FourierDecayAlt_P_Wd1_ins_free


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr4
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.Fr4
theorem _root_.solution (L : LevelData A r) {f : FrameData S A} {b c : S} (hc : c ≠ b) (h : f.Free c) (Yb : ℂ) :
    (f.minus L b Yb).Free c := by
  obtain ⟨hRR, hTT, hF, hFi, hx, hxi, hcc, hci, hee⟩ := id h
  have z := free_zero (A := A) c
  have o := free_one (A := A) c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact free_mul hRR (Wd1.ins_free hc _ (freeOf2_transpose (hTT Yb)))
  · exact fun Y => freeOf2_mul (freeOf2_rmatrix_transpose hc _) (hTT Y)
  · exact free_mul (Wd1.ins_free hc _ (freeOf2_mul (freeOf2_matrix_entries (free_io c _) z z (free_io c _))
      (freeOf2_matrix_entries o z (free_mul (free_io c _) (free_m L h Yb)) (free_io c _)))) hF
  · exact free_mul hFi (Wd1.ins_free hc _ (freeOf2_mul (freeOf2_matrix_entries o z (free_neg (free_m L h Yb)) (free_io c _))
      (freeOf2_matrix_entries (free_io c _) z z (free_io c _))))
  · exact fun Y => free_mul (hx Y) (Wd1.ins_free hc _ (freeOf2_matrix_entries (free_smul _ o) z z o))
  · exact fun Y => free_mul (hxi Y) (Wd1.ins_free hc _ (freeOf2_matrix_entries (free_smul _ o) z z o))
  · exact free_mul hcc (Wd1.ins_free hc _ (freeOf2_matrix_entries (free_smul _ (hxi _)) z z (hx _)))
  · exact free_mul hci (Wd1.ins_free hc _ (freeOf2_matrix_entries (free_smul _ (hx _)) z z (hxi _)))
  · exact fun Y => Wd1.ins_free hc _ (freeOf2_matrix_entries (hee Y) z (free_neg (free_smul _ (free_mul (hxi _) (hxi _))))
      (free_add (free_sub (free_mul (free_mul (hxi _) (hee Y)) (hx _)) (free_DD h Y Yb)) (free_tz L c)))
end Formalism.FourierDecayAlt.P.Fr4
