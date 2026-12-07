-- Prove2me | solution 2 for PalomarSpectralStone.PVM.represents_ofRoot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:03:44.783522+00:00
-- url     : https://prove2.me/submissions/61ce0fe7-dcb9-403a-acf4-fe17195b5303

import Definitions.hex_36.hex_77.Def_Spectral_Spectral_Intrinsic
import Definitions.hex_48.hex_ba.Def_Spectral_Stone_Intrinsic
import Definitions.hex_6c.hex_8b.Def_SpectralStoneSolution
set_option autoImplicit false
open Function MeasureTheory
open PalomarSpectralStone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
theorem solution {p : _root_.PVM E} {A : E →ₗ.[ℂ] E} :
    (PVM.ofRoot p).Represents A ↔ p.Represents A := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
