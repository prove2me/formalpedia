-- Prove2me | solution 3 for PalomarSpectralStone.StrongContUnitary.generates_ofRoot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:13.49851+00:00
-- url     : https://prove2.me/submissions/4367726c-b64d-45e8-bdae-3f3c98efec18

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold StrongContUnitary.ofRoot; try unfold Generates; try unfold u.Generates; first | tauto | simp_all | grind | aesop)
