-- Prove2me | solution 1 for Nikodym.LowerBound.mem_map_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:19:30.272371+00:00
-- url     : https://prove2.me/submissions/63a5d6cc-d8cb-414b-95c3-4fddbc252161

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_f1.hex_08.Thm_Nikodym_LowerBound_comap_map_eq_self

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) (f : MvPolynomial (Fin d) K) :
    ι f ∈ I.map ι ↔ f ∈ I := by
  rw [← Ideal.mem_comap, comap_map_eq_self]
end Nikodym.LowerBound
