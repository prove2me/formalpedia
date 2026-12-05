-- Prove2me | solution 1 for GlobalTheory.TopDensityBound.wPt_bigPt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:30:19.973501+00:00
-- url     : https://prove2.me/submissions/bde63fef-2894-4989-ae3d-624827561fac

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_01.hex_55.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NeZeroOfIsLocPt
import Theorems.hex_e6.hex_7f.Thm_Formalism_FourierDecayAlt_P_PBJ_Dens_ptMatN_bigPt
import Theorems.hex_4b.hex_67.Thm_Formalism_FourierDecayAlt_P_PBM_hMat_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open GlobalTheory GlobalTheory.TopDensityBound
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {P : M.Par}
theorem solution (p : KB.Pl P Wp Wq) (c : Fin (P.r + 1) → ℂ) :
    Top.wPt (TBB.TTp p) P.r (TBB.bigPt P.r c) = ‖∏ l, c l‖ ^ 2 / TBB.Gp p (TBB.bigPt P.r c) := by
  unfold Top.wPt TBB.Gp
  have h : D.ptMatN (TBB.bigPt P.r c) (P.r + 1) = U.hMat 1 c := Formalism.FourierDecayAlt.P.PBJ.Dens.ptMatN_bigPt c
  rw [h, Formalism.FourierDecayAlt.P.PBM.hMat_one, Matrix.det_diagonal, Complex.normSq_eq_norm_sq]
