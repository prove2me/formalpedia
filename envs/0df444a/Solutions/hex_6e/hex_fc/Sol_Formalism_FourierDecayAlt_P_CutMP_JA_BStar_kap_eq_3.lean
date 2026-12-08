-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.kap_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:47:24.337372+00:00
-- url     : https://prove2.me/submissions/699d53f5-9a0b-481a-b656-c446138c3537

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_7d.hex_ac.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_eq
import Theorems.hex_6a.hex_41.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_eq
import Theorems.hex_79.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_eq
import Theorems.hex_1e.hex_78.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_kap_eq
import Theorems.hex_7e.hex_a7.Thm_Formalism_FourierDecayAlt_P_MAx1_kap_eq
import Theorems.hex_63.hex_f6.Thm_Formalism_FourierDecayAlt_P_Mx4_kap_eq
import Theorems.hex_04.hex_51.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_eq
import Theorems.hex_80.hex_3b.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_eq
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
theorem solution (g : M.Ty P → ℂ) : kap P (DQ P) g = Matrix.diagonal fun π => algebraMap ℂ (DQ P).Pr (g π) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold kap; try unfold Matrix.diagonal; try unfold algebraMap; first | rfl | ring | abel | norm_num | simp_all | grind)
