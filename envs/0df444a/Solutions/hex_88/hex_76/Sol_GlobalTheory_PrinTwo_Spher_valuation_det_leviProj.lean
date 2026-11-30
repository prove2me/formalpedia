-- Prove2me | solution 1 for GlobalTheory.PrinTwo.Spher.valuation_det_leviProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:46:03.119299+00:00
-- url     : https://prove2.me/submissions/4bd843d4-f23b-440e-b871-f403895da8d6

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBiequivariant
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_78.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesNonzeroAtOne
import Theorems.hex_61.hex_a2.Thm_GlobalTheory_PrinTwo_Spher_val_det_leviProj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Spher
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
local notation "E₂" => two (stdSum (rfl : 1 + 1 = 1 + 1))
namespace GlobalTheory.PrinTwo.Spher
theorem _root_.solution (p : parab k E₂) (hp : (p : GL (Fin (1 + 1)) k) ∈ KO k (Fin (1 + 1)))
    (b : Bool) : valuation k ((GeneralLinearGroup.det (leviProj k E₂ p b) : kˣ) : k) = 1 := by
  have hp' : ((p⁻¹ : parab k E₂) : GL (Fin (1 + 1)) k) ∈ KO k (Fin (1 + 1)) := by
    rw [Subgroup.coe_inv]; exact inv_mem hp
  obtain ⟨h1, -⟩ := (GlobalTheory.SplitFlip.mem_KO_iff _).1 hp
  obtain ⟨h2, -⟩ := (GlobalTheory.SplitFlip.mem_KO_iff _).1 hp'
  have a1 : valuation k ((GeneralLinearGroup.det (leviProj k E₂ p b) : kˣ) : k) ≤ 1 := by
    obtain ⟨i, hi⟩ := val_det_leviProj p b; rw [hi]; exact h1 _ _
  have a2 : valuation k ((GeneralLinearGroup.det (leviProj k E₂ p⁻¹ b) : kˣ) : k) ≤ 1 := by
    obtain ⟨i, hi⟩ := val_det_leviProj p⁻¹ b; rw [hi]; exact h2 _ _
  rw [map_inv, Pi.inv_apply, map_inv, Units.val_inv_eq_inv_val, map_inv₀] at a2
  exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (Units.ne_zero _)))).1 a2)
end GlobalTheory.PrinTwo.Spher
