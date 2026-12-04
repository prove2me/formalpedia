-- Prove2me | solution 1 for GlobalTheory.TamePow.exists_pow_sub_one_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:57:16.434988+00:00
-- url     : https://prove2.me/submissions/e34eaa46-e438-4634-8c76-1be500af0e05

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_2b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowLocKMulInf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
noncomputable section
open GlobalTheory GlobalTheory.TamePow
open Formalism.L2.Host
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.TamePow
theorem _root_.solution (v : HeightOneSpectrum (𝓞 L)) :
    ∃ m : ℕ, 0 < m ∧ ∀ r : 𝓞 L, r ∉ v.asIdeal → r ^ m - 1 ∈ v.asIdeal := by
  have hfin : Finite (𝓞 L ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have hmax := v.isMaximal
  refine ⟨Nat.card (𝓞 L ⧸ v.asIdeal)ˣ, Nat.card_pos, fun r hr => ?_⟩
  let _ := Ideal.Quotient.field v.asIdeal
  have h0 : Ideal.Quotient.mk v.asIdeal r ≠ 0 := fun h => hr (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have h1 := congrArg Units.val (pow_card_eq_one' (x := Units.mk0 _ h0))
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, sub_eq_zero]
  rwa [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h1
end GlobalTheory.TamePow
