-- Prove2me | solution 1 for Nikodym.LowerBound.exists_jets_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:49:37.532543+00:00
-- url     : https://prove2.me/submissions/c16403e2-dcc9-409a-8842-b977f99eb543

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Theorems.hex_c2.hex_2d.Thm_Nikodym_LowerBound_exists_pointIdeal_pow_eq
import Theorems.hex_ff.hex_d9.Thm_Nikodym_LowerBound_pointIdeal_pow_le_jetIdeal


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {ι : Type*} [Finite ι] {x : ι → Fin d → K}
variable (I : Ideal (MvPolynomial (Fin d) K))
namespace Nikodym.LowerBound
theorem _root_.solution (hx : Function.Injective x) (r : ℕ)
    (w : ∀ i, MvPolynomial (Fin d) K ⧸ jetIdeal I (x i) r) :
    ∃ f : MvPolynomial (Fin d) K, ∀ i, Ideal.Quotient.mk (jetIdeal I (x i) r) f = w i := by
  choose v hv using fun i ↦ Ideal.Quotient.mk_surjective (w i)
  obtain ⟨f, hf⟩ := exists_pointIdeal_pow_eq hx r fun i ↦ Ideal.Quotient.mk _ (v i)
  refine ⟨f, fun i ↦ ?_⟩
  rw [← hv i, Ideal.Quotient.eq]
  exact pointIdeal_pow_le_jetIdeal I (x i) r (Ideal.Quotient.eq.mp (hf i))
end Nikodym.LowerBound
