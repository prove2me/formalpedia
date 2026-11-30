-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.card_le_degree_of_quotDim_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:16:47.729065+00:00
-- url     : https://prove2.me/submissions/039bc72a-c2de-4a2a-a2ed-fcbf8b7412fa

import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_15.hex_6c.Def_Nikodym_LowerBound_Counting_Curves
import Theorems.hex_25.hex_82.Thm_Nikodym_LowerBound_PrivateFamily_card_le_one_of_quotDim_le_one
import Theorems.hex_f7.hex_e6.Thm_Nikodym_LowerBound_PrivateFamily_degree_eq_one_of_quotDim_le_one

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Nikodym.LowerBound.PrivateFamily
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] {E : Type*} [Fintype E] [Algebra F K] (P : PrivateFamily F d E)
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution {I : Ideal (MvPolynomial (Fin d) K)} [I.IsPrime]
    (hdim : quotDim I ≤ 1) (hI : ∀ e, I ≤ P.lineIdeal (K := K) e) :
    Fintype.card E ≤ degree I := by
  rcases isEmpty_or_nonempty E with hE | hE
  · rw [Fintype.card_eq_zero_iff.mpr hE]
    exact Nat.zero_le _
  · rw [P.degree_eq_one_of_quotDim_le_one hdim hI]
    exact P.card_le_one_of_quotDim_le_one hdim hI
end Nikodym.LowerBound.PrivateFamily
