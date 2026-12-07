-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.cT_eq_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:23.891389+00:00
-- url     : https://prove2.me/submissions/ffc4cc9c-8540-47e8-97d5-22dfc90170ec

import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Matrix
theorem solution {m p : Type} (M : Matrix m p ℂ) : Formalism.UG.cT (starRingEnd ℂ) M = Mᴴ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
