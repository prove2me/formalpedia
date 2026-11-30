-- Prove2me | solution 1 for Nikodym.LowerBound.height_eq_of_isMaximal_of_ringKrullDim_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:35:56.46815+00:00
-- url     : https://prove2.me/submissions/f549db01-7223-4568-a0f7-7f305d9de5d8

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Theorems.hex_fd.hex_ef.Thm_Nikodym_LowerBound_height_eq_ringKrullDim_of_isMaximal

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {A : Type*} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A]
include K
namespace Nikodym.LowerBound
theorem _root_.solution {n : ℕ} (hn : ringKrullDim A = n)
    (𝔪 : Ideal A) (h𝔪 : 𝔪.IsMaximal) : 𝔪.height = n := by
  have h := height_eq_ringKrullDim_of_isMaximal K 𝔪 h𝔪
  rw [hn, ← WithBot.coe_natCast] at h
  exact WithBot.coe_inj.mp h
end Nikodym.LowerBound
