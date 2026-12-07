-- Prove2me | solution 2 for PalomarSpectralStone.StrongContUnitary.generates_ofRoot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:10:26.868065+00:00
-- url     : https://prove2.me/submissions/93b3fcbb-cd5c-4aca-9426-2e5a94fef10d

import Definitions.hex_36.hex_77.Def_Spectral_Spectral_Intrinsic
import Definitions.hex_48.hex_ba.Def_Spectral_Stone_Intrinsic
import Definitions.hex_6c.hex_8b.Def_SpectralStoneSolution
set_option autoImplicit false
open Function MeasureTheory
open PalomarSpectralStone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
theorem solution
    {u : _root_.StrongContUnitary E} {A : E →ₗ.[ℂ] E} :
    (StrongContUnitary.ofRoot u).Generates A ↔ u.Generates A := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
