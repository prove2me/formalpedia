-- Prove2me | solution 1 for Nikodym.LowerBound.quotDim_add_one_of_mem_minimalPrimes_sup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:58:36.508672+00:00
-- url     : https://prove2.me/submissions/0577c38b-fbbc-407f-af16-b397de195903

import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Theorems.hex_c4.hex_33.Thm_Nikodym_LowerBound_coe_quotDim
import Theorems.hex_0f.hex_22.Thm_Nikodym_LowerBound_ringKrullDim_quotient_add_one_of_mem_minimalPrimes_sup


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {I : Ideal (MvPolynomial (Fin d) K)} [I.IsPrime]
    {g : MvPolynomial (Fin d) K} (hg : g ∉ I) {J : Ideal (MvPolynomial (Fin d) K)}
    (hJ : J ∈ (I ⊔ Ideal.span {g}).minimalPrimes) : quotDim J + 1 = quotDim I := by
  have h := ringKrullDim_quotient_add_one_of_mem_minimalPrimes_sup K I hg hJ
  rw [← coe_quotDim J hJ.1.1.ne_top, ← coe_quotDim I Ideal.IsPrime.ne_top'] at h
  exact_mod_cast h
end Nikodym.LowerBound
