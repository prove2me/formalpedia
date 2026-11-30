-- Prove2me | solution 1 for Nikodym.LowerBound.map_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:29:52.522967+00:00
-- url     : https://prove2.me/submissions/c1f313c8-e639-4516-86cc-380208ad25a6

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_b4.hex_4b.Thm_Nikodym_LowerBound_map_le_map_iff
import Theorems.hex_06.hex_ff.Thm_Nikodym_LowerBound_LineIn_le


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution :
    Function.Injective
      (Ideal.map ι : Ideal (MvPolynomial (Fin d) K) → Ideal (MvPolynomial (Fin d) K')) :=
  fun I J h ↦ le_antisymm ((map_le_map_iff I J).mp h.le) ((map_le_map_iff J I).mp h.ge)
end Nikodym.LowerBound
