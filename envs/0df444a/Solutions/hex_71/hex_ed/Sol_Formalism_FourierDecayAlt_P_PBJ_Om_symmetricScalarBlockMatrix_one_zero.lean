-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Om.symmetricScalarBlockMatrix_one_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:18:02.430563+00:00
-- url     : https://prove2.me/submissions/fccebe89-8fda-47fe-8c00-afebf87e391e

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Om
namespace Formalism.FourierDecayAlt.P.PBJ.Om
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin 1) ℂ) (C : Matrix (Fin 1) (Fin n) ℂ)
    (D : Matrix (Fin 1) (Fin 1) ℂ) : U.blk2 A B C D = G.blk A (fun i => B i 0) (fun j => C 0 j) (D 0 0) := by
  unfold U.blk2 G.blk
  congr 1
  rw [Matrix.fromBlocks_inj]
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> ext i j
  · rw [Fin.fin_one_eq_zero j]; rfl
  · rw [Fin.fin_one_eq_zero i]; rfl
  · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]; rfl
end Formalism.FourierDecayAlt.P.PBJ.Om
