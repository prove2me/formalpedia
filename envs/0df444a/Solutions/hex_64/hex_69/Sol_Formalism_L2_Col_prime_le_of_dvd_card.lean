-- Prove2me | solution 1 for Formalism.L2.Col.prime_le_of_dvd_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:59:36.275732+00:00
-- url     : https://prove2.me/submissions/dd2aa647-0e3c-4b40-a754-9a4716c7c79c

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Theorems.hex_6c.hex_ec.Thm_Formalism_L2_Col_primeOrder_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module
variable {O E V : Type} [CommRing O] [Field E] [NumberField E] [Algebra O E]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module O V] [IsScalarTower O E V]
namespace Formalism.L2.Col
theorem _root_.solution (Γ : Subgroup (V ≃ₗ[E] V)) [Finite Γ] {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Nat.card Γ) : p ≤ finrank ℚ E * finrank E V + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have h1 : (x : V ≃ₗ[E] V) ^ p = 1 := by
    have := pow_orderOf_eq_one x
    rw [hx] at this
    exact_mod_cast congrArg Subtype.val this
  have h2 : (x : V ≃ₗ[E] V) ≠ 1 := by
    intro h
    have : x = 1 := Subtype.ext h
    rw [this, orderOf_one] at hx
    exact hp.one_lt.ne hx
  exact primeOrder_le hp h1 h2
end Formalism.L2.Col
