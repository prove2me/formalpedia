-- Prove2me | solution 1 for Formalism.L2.Col.owedC_exists_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:25:10.081413+00:00
-- url     : https://prove2.me/submissions/9ee8a4db-4953-4e17-9f3e-39c1f858f122

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
theorem _root_.solution {K : Type} [Field K] (σ₀ : K →+* ℂ) {n : ℕ} (hn : n ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    ∃ ζ' : K, σ₀ ζ' = Complex.exp (2 * Real.pi * Complex.I / n) := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective σ₀.injective).eq_pow_of_pow_eq_one
    (Complex.isPrimitiveRoot_exp n hn).pow_eq_one
  exact ⟨ζ ^ i, by rw [map_pow, hi]⟩
end Formalism.L2.Col
