-- Prove2me | solution 1 for Nikodym.LowerBound.jets_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:21:09.123107+00:00
-- url     : https://prove2.me/submissions/86d4eb8f-a1b3-41ca-aaa0-a8adc3e41839

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Theorems.hex_7b.hex_ca.Thm_Nikodym_LowerBound_exists_jets_eq

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {ι : Type*} [Finite ι] {x : ι → Fin d → K}
variable (I : Ideal (MvPolynomial (Fin d) K))
namespace Nikodym.LowerBound
theorem _root_.solution (hx : Function.Injective x) (r : ℕ) :
    Function.Surjective (RingHom.pi fun i ↦ Ideal.Quotient.mk (jetIdeal I (x i) r)) := by
  intro w
  obtain ⟨f, hf⟩ := exists_jets_eq I hx r w
  exact ⟨f, funext hf⟩
end Nikodym.LowerBound
