-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr4.free_m
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:00:11.900031+00:00
-- url     : https://prove2.me/submissions/43fbe7df-dfa9-4995-8494-74e7973adaeb

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Theorems.hex_ff.hex_38.Thm_Formalism_FourierDecayAlt_P_Fr4_free_mul
import Theorems.hex_9b.hex_bb.Thm_Formalism_FourierDecayAlt_P_Fr4_free_star
import Theorems.hex_bb.hex_4f.Thm_Formalism_FourierDecayAlt_P_Fr4_free_l
import Theorems.hex_06.hex_8f.Thm_Formalism_FourierDecayAlt_P_Fr4_free_d
import Theorems.hex_bc.hex_63.Thm_Formalism_FourierDecayAlt_P_Fr4_free_di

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
theorem _root_.solution (L : LevelData A r) {f : FrameData S A} {c : S} (h : f.Free c) (Y : ℂ) : FreeOf c (f.m L Y) :=
  free_mul (free_mul (free_di L h) (free_star (free_l L h _))) (free_d L h)
end Formalism.FourierDecayAlt.P.Fr4
