-- Prove2me | solution 1 for GlobalTheory.AlgFormsFin.exists_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:47:59.405175+00:00
-- url     : https://prove2.me/submissions/e1d67512-c6be-498f-84d8-ef5051b7bbba

import Mathlib
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Theorems.hex_7c.hex_d5.Thm_GlobalTheory_AlgFormsFin_ALint_le
import Theorems.hex_68.hex_6e.Thm_GlobalTheory_AlgFormsFin_le_ALint
import Theorems.hex_1f.hex_12.Thm_PIW_AdelClassFin_dual_dense


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2 Formalism.L2.NG Formalism.AUTREP
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AlgFormsFin
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
local notation3 "L⁺" => NumberField.maximalRealSubfield L
namespace GlobalTheory.AlgFormsFin
theorem _root_.solution {N : ℕ} (hN : 0 < N) {x : ReciprocityTheory.Aut.AL L} (hx : x ∈ ReciprocityTheory.Aut.ALint L) :
    ∃ a : 𝓞 L, ∃ r ∈ ReciprocityTheory.Aut.ALint L, x = ((a : L) ⊗ₜ[L⁺] (1 : ReciprocityTheory.Aut.AFplus L)) + (N : ReciprocityTheory.Aut.AL L) * r := by
  obtain ⟨a, r, hr, e⟩ := PIW.AdelClassFin.dual_dense (L⁺) L N hN x (ALint_le L hx)
  exact ⟨a, r, le_ALint L hr, e⟩
end GlobalTheory.AlgFormsFin
