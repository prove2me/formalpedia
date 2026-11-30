-- Prove2me | solution 1 for Nikodym.LowerBound.quotDim_lt_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:13:12.381539+00:00
-- url     : https://prove2.me/submissions/ac4f8cb3-0898-4c10-b4c9-fbbbc3be27e3

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Theorems.hex_c4.hex_33.Thm_Nikodym_LowerBound_coe_quotDim
import Theorems.hex_06.hex_ff.Thm_Nikodym_LowerBound_LineIn_le


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {I J : Ideal (MvPolynomial (Fin d) K)} [I.IsPrime] [J.IsPrime]
    (hIJ : I < J) : quotDim J < quotDim I := by
  obtain ⟨r, hrJ, hrI⟩ := SetLike.exists_of_lt hIJ
  have hr : Ideal.Quotient.mk I r ∈ nonZeroDivisors (MvPolynomial (Fin d) K ⧸ I) :=
    mem_nonZeroDivisors_of_ne_zero (Ideal.Quotient.eq_zero_iff_mem.not.mpr hrI)
  have h := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hIJ.le)
    (Ideal.Quotient.factor_surjective hIJ.le) hr
    (by rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hrJ)
  rw [← coe_quotDim I Ideal.IsPrime.ne_top', ← coe_quotDim J Ideal.IsPrime.ne_top'] at h
  have h' : quotDim J + 1 ≤ quotDim I := by exact_mod_cast h
  omega
end Nikodym.LowerBound
