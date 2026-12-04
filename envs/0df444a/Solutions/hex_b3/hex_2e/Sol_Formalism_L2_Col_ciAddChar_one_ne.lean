-- Prove2me | solution 1 for Formalism.L2.Col.ciAddChar_one_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:56:49.149279+00:00
-- url     : https://prove2.me/submissions/ad692ea7-d6fe-4b3b-9466-77930e83284b

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution {A : Type} [CommRing A] [Finite A] {p : ℕ} (hp : p.Prime) (hA : Nat.card A = p) {M : Type} [CommMonoid M]
    (ψ : AddChar A M) (hψ : ψ ≠ 1) : ψ 1 ≠ 1 := by
  intro h1
  apply hψ
  have : Fintype A := Fintype.ofFinite A
  have : NeZero p := ⟨hp.ne_zero⟩
  let e : ZMod p ≃+* A := ZMod.ringEquivOfPrime A hp (by rw [← Nat.card_eq_fintype_card, hA])
  ext x
  obtain ⟨n, rfl⟩ := e.surjective x
  have h2 : e n = (n.val : ℕ) • (1 : A) := by rw [nsmul_one, ← map_natCast e, ZMod.natCast_zmod_val]
  rw [h2, AddChar.map_nsmul_eq_pow, h1, one_pow, AddChar.one_apply]
end Formalism.L2.Col
