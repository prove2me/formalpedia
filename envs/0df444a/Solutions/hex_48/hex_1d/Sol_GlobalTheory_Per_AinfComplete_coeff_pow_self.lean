-- Prove2me | solution 1 for GlobalTheory.Per.AinfComplete.coeff_pow_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:47:46.71316+00:00
-- url     : https://prove2.me/submissions/8cb2ca66-9b4c-4ae7-9d57-6f36d1ac26f0

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Per Ideal Finset
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.AinfComplete
variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
namespace GlobalTheory.Per.AinfComplete
theorem _root_.solution (x : Perfection R p) (n : ℕ) :
    Perfection.coeff R p n x ^ p ^ n = Perfection.coeff R p 0 x :=
  Perfection.coeffMonoidHom_pow_p_pow_self x n
end GlobalTheory.Per.AinfComplete
