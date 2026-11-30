-- Prove2me | solution 1 for Nikodym.LowerBound.affineHilbertPoly_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:26:27.072271+00:00
-- url     : https://prove2.me/submissions/b909ea09-ded6-4be2-8635-15135ec22930

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_97.hex_f3.Thm_Nikodym_LowerBound_hilbert_map

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) :
    affineHilbertPoly (I.map ι) = affineHilbertPoly I := by
  have h : hilbert (I.map ι) = hilbert I := funext (hilbert_map I)
  unfold affineHilbertPoly
  rw [h]
end Nikodym.LowerBound
