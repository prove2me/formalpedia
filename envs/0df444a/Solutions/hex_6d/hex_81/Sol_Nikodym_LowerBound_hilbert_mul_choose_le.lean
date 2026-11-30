-- Prove2me | solution 1 for Nikodym.LowerBound.hilbert_mul_choose_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:18:38.119324+00:00
-- url     : https://prove2.me/submissions/d2ab9270-0400-4ce3-a638-f0b3700a0f81

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Theorems.hex_1f.hex_82.Thm_Nikodym_LowerBound_cum_mul_choose_le
import Theorems.hex_f2.hex_14.Thm_Nikodym_LowerBound_hilbert_eq_cum
import Theorems.hex_56.hex_19.Thm_Nikodym_LowerBound_standardSet_downClosed


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {I : Ideal (MvPolynomial (Fin d) K)} {t u : ℕ} (htu : t ≤ u) :
    hilbert I u * (t + d).choose d ≤ hilbert I t * (u + d).choose d := by
  rw [hilbert_eq_cum, hilbert_eq_cum]
  exact cum_mul_choose_le (standardSet I) (standardSet_downClosed I) htu
end Nikodym.LowerBound
