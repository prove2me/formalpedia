-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.label_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:27:20.48152+00:00
-- url     : https://prove2.me/submissions/a7aa248c-ad56-4f40-b933-119305ba95ff

import Mathlib
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Definitions.hex_ec.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_ExistsTeichmullerMapAlgebraicClosureFiniteField
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Theorems.hex_0e.hex_f0.Thm_GlobalTheory_GoodCharsCompare_unit_pow
import Theorems.hex_b8.hex_c2.Thm_GlobalTheory_GoodCharsCompare_exists_log
import Theorems.hex_2e.hex_6d.Thm_GlobalTheory_GoodCharsCompare_labelChar_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GoodCharsCompare
theorem _root_.solution {ω : Fbar g →*₀ ℂ} {θ : (ZMod g)ˣ → ℂ} {a : (ZMod g)ˣ}
    (h : IsTameLabel ω θ a) : IsTameLabel ω (fun z => (θ z)⁻¹) a⁻¹ := by
  intro z
  obtain ⟨m, hm⟩ := exists_log ω one_pos (unit_pow z)
  show (θ z)⁻¹ = _
  rw [h z, labelChar_eq ω one_pos (unit_pow a) hm, labelChar_eq ω one_pos (unit_pow a⁻¹) hm,
    Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, inv_pow]
end GlobalTheory.GoodCharsCompare
