-- Prove2me | solution 1 for GlobalTheory.ParahoricVec.exists_biequivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:04:07.399642+00:00
-- url     : https://prove2.me/submissions/ddb1fa39-9c0b-4c6f-b8ea-74e9af82e6a1

import Mathlib
import Definitions.hex_19.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsParahoricVec
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBiequivariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.StepData ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ParahoricVec
namespace GlobalTheory.ParahoricVec
theorem _root_.solution {G : Type} [Group G] (P J : Subgroup G) (c : P →* ℂˣ) (d : J →* ℂˣ)
    (h : ∀ (p : P) (j : J), (p : G) = j → c p = d j) :
    ∃ f : G → ℂ, f 1 = 1 ∧ (∀ (p : P) (x : G), f (p * x) = (c p : ℂ) * f x) ∧
      ∀ (x : G) (j : J), f (x * j) = f x * (d j : ℂ) := by
  classical
  let f : G → ℂ := fun x =>
    if hx : ∃ q : P × J, x = q.1 * q.2 then (c hx.choose.1 : ℂ) * (d hx.choose.2 : ℂ) else 0
  have key : ∀ (p : P) (j : J), f (p * j) = (c p : ℂ) * (d j : ℂ) := by
    intro p j
    have hx : ∃ q : P × J, ((p : G) * j) = q.1 * q.2 := ⟨(p, j), rfl⟩
    have hq := hx.choose_spec
    simp only [f, dif_pos hx]
    set q := hx.choose
    have e : ((q.1⁻¹ * p : P) : G) = ((q.2 * j⁻¹ : J) : G) := by
      push_cast
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hq]
      group
    have := h _ _ e
    rw [map_mul, map_mul, map_inv, map_inv, inv_mul_eq_iff_eq_mul] at this
    have h2 : c p * d j = c q.1 * d q.2 := by
      rw [this, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
    rw [← Units.val_mul, ← Units.val_mul, h2]
  have zero : ∀ x : G, (¬ ∃ q : P × J, x = q.1 * q.2) → f x = 0 := fun x hx => dif_neg hx
  refine ⟨f, ?_, fun p x => ?_, fun x j => ?_⟩
  · simpa using key 1 1
  · by_cases hx : ∃ q : P × J, x = q.1 * q.2
    · obtain ⟨⟨p', j⟩, rfl⟩ := hx
      have := key (p * p') j
      rw [Subgroup.coe_mul, mul_assoc] at this
      show f (p * (p' * j)) = _
      rw [this, key, map_mul, Units.val_mul, mul_assoc]
    · rw [zero x hx, mul_zero]
      refine zero _ fun ⟨q, hq⟩ => hx ⟨(p⁻¹ * q.1, q.2), ?_⟩
      simp [mul_assoc, ← hq]
  · by_cases hx : ∃ q : P × J, x = q.1 * q.2
    · obtain ⟨⟨p, j'⟩, rfl⟩ := hx
      have := key p (j' * j)
      rw [Subgroup.coe_mul, ← mul_assoc] at this
      show f (p * j' * j) = f (p * j') * _
      rw [this, key, map_mul, Units.val_mul, mul_assoc]
    · rw [zero x hx, zero_mul]
      refine zero _ fun ⟨q, hq⟩ => hx ⟨(q.1, q.2 * j⁻¹), ?_⟩
      simp [← mul_assoc, ← hq]
end GlobalTheory.ParahoricVec
