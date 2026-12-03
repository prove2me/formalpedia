-- Prove2me | solution 1 for Formalism.L2.Col.primeOrder_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:50:27.602154+00:00
-- url     : https://prove2.me/submissions/dccad8de-0718-4545-bdf6-ead22cafb9f7

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Theorems.hex_09.hex_d8.Thm_Formalism_HermitianLattices_RamifiedHeckeModels_prime_order_element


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
theorem _root_.solution {p : ℕ} (hp : p.Prime) {γ : V ≃ₗ[E] V} (hpow : γ ^ p = 1) (hne : γ ≠ 1) :
    p ≤ finrank ℚ E * finrank E V + 1 := by
  let _ : Module ℚ V := Module.compHom V (algebraMap ℚ E)
  have tower : IsScalarTower ℚ E V := ⟨fun q e v => by
    change (q • e) • v = (algebraMap ℚ E q) • (e • v)
    rw [Algebra.smul_def, mul_smul]⟩
  have fin : Module.Finite ℚ V := Module.Finite.trans E V
  rw [Module.finrank_mul_finrank ℚ E V]
  set B : Module.End ℚ V := (γ : V →ₗ[E] V).restrictScalars ℚ with hB
  have hBpow : ∀ k : ℕ, ∀ x, (B ^ k) x = (γ ^ k) x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ, Module.End.mul_apply, ih]
      rfl
  let b := Module.finBasis ℚ V
  refine Formalism.HermitianLattices.RamifiedHeckeModels.prime_order_element (finrank ℚ V) p hp (LinearMap.toMatrixAlgEquiv b B) ?_ ?_
  · rw [← map_pow]
    have : B ^ p = 1 := by
      ext x; rw [hBpow, hpow]; rfl
    rw [this, map_one]
  · intro h1
    apply hne
    have : B = 1 := (LinearMap.toMatrixAlgEquiv b).injective (by rw [h1, map_one])
    ext x
    have h2 : B x = x := by rw [this]; rfl
    exact h2
end Formalism.L2.Col
