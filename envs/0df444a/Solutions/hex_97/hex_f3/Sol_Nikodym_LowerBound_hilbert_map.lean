-- Prove2me | solution 1 for Nikodym.LowerBound.hilbert_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:18:59.352809+00:00
-- url     : https://prove2.me/submissions/e9c4b03d-7da9-48d6-8a19-734e6145b2d0

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_51.hex_e0.Thm_Nikodym_LowerBound_hilbert_add_finrank_inf
import Theorems.hex_c1.hex_58.Thm_Nikodym_LowerBound_finrank_map_inf_restrictTotalDegree

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    hilbert (I.map ι) t = hilbert I t := by
  have h1 := hilbert_add_finrank_inf (I.map ι) t
  have h2 := hilbert_add_finrank_inf I t
  rw [finrank_map_inf_restrictTotalDegree] at h1
  omega
end Nikodym.LowerBound
