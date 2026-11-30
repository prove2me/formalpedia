-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.sup_span_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:48:42.530164+00:00
-- url     : https://prove2.me/submissions/68a8fcb2-2fb3-40a3-9a01-6bd5d364b787

import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_f3.hex_2f.Def_Nikodym_LowerBound_Arithmetic_WeightedSelection
import Definitions.hex_6a.hex_c8.Def_Nikodym_LowerBound_Counting_Components
import Theorems.hex_f1.hex_0d.Thm_Nikodym_LowerBound_PrivateFamily_lineIdeal_ne_top
import Theorems.hex_ff.hex_1f.Thm_Nikodym_LowerBound_lineIdeal_ne_top


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
open Nikodym.LowerBound.PrivateFamily
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] {E : Type*} [Fintype E] [Algebra F K] (P : PrivateFamily F d E)
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution {I : Ideal (MvPolynomial (Fin d) K)} [Nonempty E]
    (hIP : ∀ e, I ≤ P.lineIdeal (K := K) e) {g : MvPolynomial (Fin d) K}
    (hg : ∀ e, g ∈ P.lineIdeal (K := K) e) : I ⊔ Ideal.span {g} ≠ ⊤ := by
  obtain ⟨e⟩ := ‹Nonempty E›
  exact ne_top_of_le_ne_top (P.lineIdeal_ne_top e)
    (sup_le (hIP e) ((Ideal.span_singleton_le_iff_mem _).mpr (hg e)))
end Nikodym.LowerBound.PrivateFamily
