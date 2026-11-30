-- Prove2me | solution 1 for UpperTheory.V.Fr.pr_bdim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:41:00.655132+00:00
-- url     : https://prove2.me/submissions/9cef94ec-0a62-4c86-9897-510c22bdb12d

import Definitions.hex_79.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PresDefs
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.Sym2.Order
import Definitions.hex_23.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrBdim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
namespace UpperTheory.V.Fr
theorem _root_.solution :
    ∀ (K : Type) [Field K] (n : ℕ) (g : GL (Fin n) K), 2 * Module.finrank K (bor g) = n * (n + 1) := by
  intro K _ n g
  rw [(borEquiv K n g).finrank_eq, Module.finrank_fintype_fun_eq_card,
    ← Fintype.card_congr (Sym2.sortEquiv (α := Fin n)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, Nat.mul_comm (n + 1) n]
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
end UpperTheory.V.Fr
