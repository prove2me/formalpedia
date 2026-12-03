-- Prove2me | solution 1 for Formalism.L2.Col.stab0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:06:55.937161+00:00
-- url     : https://prove2.me/submissions/e3414b8c-7199-436e-9acd-579a0596e435

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Theorems.hex_14.hex_07.Thm_Formalism_L2_Col_UnipMod_exists_pow_eq_one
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
theorem _root_.solution [IsDomain O] [IsNoetherianRing O] [Module.IsTorsionFree O V]
    {w : Ideal O} (hw : w ≠ ⊤) {N : Submodule O V} (hN : N.FG)
    (hspan : Submodule.span E (N : Set V) = ⊤) {γ : V ≃ₗ[E] V}
    {g : ℕ} (hg : g.Prime) (hgw : (g : O) ∈ w) (hbig : finrank ℚ E * finrank E V + 1 < g)
    (h : UnipMod w N γ) (hfin : IsOfFinOrder γ) : γ = 1 := by
  obtain ⟨a, ha⟩ := h.exists_pow_eq_one hw hN hspan hg hgw hfin
  by_contra hne
  obtain ⟨k, hk⟩ := (Nat.dvd_prime_pow hg).mp (orderOf_dvd_of_pow_eq_one ha)
  obtain ⟨-, hk⟩ := hk
  cases k with
  | zero =>
    rw [pow_zero, orderOf_eq_one_iff] at hk
    exact hne hk
  | succ k =>
    have h1 : (γ ^ g ^ k) ^ g = 1 := by
      rw [← pow_mul, ← pow_succ, ← hk, pow_orderOf_eq_one]
    have h2 : γ ^ g ^ k ≠ 1 := by
      intro h3
      have := orderOf_dvd_of_pow_eq_one h3
      rw [hk] at this
      have := Nat.le_of_dvd (pow_pos hg.pos k) this
      exact absurd this (not_le.mpr (Nat.pow_lt_pow_right hg.one_lt (Nat.lt_succ_self k)))
    have := primeOrder_le hg h1 h2
    omega
end Formalism.L2.Col
