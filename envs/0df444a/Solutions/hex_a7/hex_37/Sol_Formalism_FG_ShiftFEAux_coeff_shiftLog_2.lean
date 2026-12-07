-- Prove2me | solution 2 for Formalism.FG.ShiftFEAux.coeff_shiftLog
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:35:44.957549+00:00
-- url     : https://prove2.me/submissions/67c90563-b634-43cf-bef1-d79eda6b3ce6

import Definitions.hex_cc.hex_c0.Def_Formalism_FormalGroupWitt_Statement
import Definitions.hex_32.hex_31.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_ShiftFE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open Formalism Formalism.FG
open Formalism.FG.ShiftFEAux
open MvPowerSeries
variable {K : Type*} [Field K] {l m : ℕ}
theorem solution (j : ZMod m) (n : ZMod m →₀ ℕ) :
    coeff n (shiftLog K l m j) = ∑ e ∈ Finset.range (n.degree + 1),
      if n = Finsupp.single (j - (e : ZMod m)) ((l ^ 2) ^ e) then ((l : K) ^ e)⁻¹ else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
