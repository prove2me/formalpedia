-- Prove2me | solution 3 for PalomarSpectralStone.PVM.represents_ofRoot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:25.288411+00:00
-- url     : https://prove2.me/submissions/4f8aac2a-d58b-4a84-bc2e-f464a281c363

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold PVM.ofRoot; try unfold Represents; try unfold p.Represents; first | tauto | simp_all | grind | aesop)
