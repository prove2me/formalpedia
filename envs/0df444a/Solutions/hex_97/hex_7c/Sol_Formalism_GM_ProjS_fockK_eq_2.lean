-- Prove2me | solution 2 for Formalism.GM.ProjS.fockK_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:49:42.825185+00:00
-- url     : https://prove2.me/submissions/f795eb8a-fb30-4876-9953-d92d36ebd5b8

import Definitions.hex_08.hex_5e.Def_Formalism_MahlerMeasure_TieVars
import Definitions.hex_df.hex_bf.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_LevelAct
import Definitions.hex_1b.hex_6d.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_RemoveS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.ProjS
open MvPolynomial Finset
variable {k σ : Type} [Field k]
theorem solution (F G : MvPolynomial σ k) :
    M.fockK F G = ∑ m ∈ F.support, F.coeff m * G.coeff m * mfac m := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
