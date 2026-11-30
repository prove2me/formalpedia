-- Prove2me | solution 1 for GlobalTheory.MinkowskiExact.card_dvd_sum_trace_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:38:14.190599+00:00
-- url     : https://prove2.me/submissions/25c500e5-68ea-4c33-b0e0-789ec0906568

import Mathlib
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_10.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardDvdSumTracePow
import Theorems.hex_27.hex_cb.Thm_GlobalTheory_MinkowskiExact_card_dvd_sum_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinkowskiExact
open Polynomial
namespace GlobalTheory.MinkowskiExact
theorem _root_.solution {H ι : Type} [Group H] [Fintype H] [Fintype ι] [DecidableEq ι]
    (ρ : H →* Matrix ι ι ℤ) (j : ℕ) : (Fintype.card H : ℤ) ∣ ∑ g, (ρ g).trace ^ j := by
  let τ : H →* Matrix (Fin j → ι) (Fin j → ι) ℤ :=
    { toFun := fun g => Matrix.of fun a b => ∏ i, ρ g (a i) (b i)
      map_one' := by
        ext a b
        simp only [map_one, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.prod_ite_zero]
        simp [funext_iff]
      map_mul' := fun g h => by
        ext a b
        simp only [map_mul, Matrix.of_apply, Matrix.mul_apply]
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
        exact Finset.sum_congr rfl fun c _ => Finset.prod_mul_distrib }
  have h := card_dvd_sum_trace τ
  convert h using 2 with g
  rw [Matrix.trace, Fintype.sum_pow]
  rfl
end GlobalTheory.MinkowskiExact
