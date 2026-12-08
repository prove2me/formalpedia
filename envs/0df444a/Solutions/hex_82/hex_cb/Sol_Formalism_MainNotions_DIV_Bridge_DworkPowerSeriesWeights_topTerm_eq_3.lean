-- Prove2me | solution 3 for Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights.topTerm_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:29:47.812233+00:00
-- url     : https://prove2.me/submissions/8550fc6e-5d7f-4ccd-9a3d-6b9003998931

import Mathlib
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_dc.hex_08.Def_Formalism_GaussJetBounds_ThmAGauss
import Definitions.hex_f9.hex_e9.Def_Formalism_GaussJetBounds_OneLetterGauss
import Definitions.hex_3d.hex_af.Def_Formalism_GaussJetBounds_GaussJetProofs_WeightsAddOverOrbitFamily
import Definitions.hex_30.hex_52.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_DworkPowerSeriesWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds
variable (L : product_zeroth_first_parts.Loc)
theorem solution (s : ZMod L.d) :
    L.topTerm s = topTerm L.l L.d L.TT (fun s => (L.nu s).rowLen 0) (fun s => (L.nu s).rowLen 1) s := by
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
  | (try unfold L.topTerm; try unfold topTerm; try unfold L.l; first | rfl | ring | abel | norm_num | simp_all | grind)
