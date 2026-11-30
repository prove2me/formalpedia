-- Prove2me | solution 1 for Nikodym.LowerBound.map_le_map_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:20:59.297649+00:00
-- url     : https://prove2.me/submissions/7019708f-072f-46fa-be26-8a53fab9b9d9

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
theorem _root_.solution (I J : Ideal (MvPolynomial (Fin d) K)) : I.map ι ≤ J.map ι ↔ I ≤ J := by
  refine ⟨fun h ↦ ?_, Ideal.map_mono⟩
  have h' := Ideal.comap_mono (f := ι) h
  rwa [comap_map_eq_self, comap_map_eq_self] at h'
end Nikodym.LowerBound
