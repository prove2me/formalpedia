-- Prove2me | solution 1 for GlobalTheory.Sieg.Hol.tprod_cthFac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:01:30.991912+00:00
-- url     : https://prove2.me/submissions/847baaf8-f2f9-48f3-a0de-2ac7d2635bee

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelFunctionHolomorphic
import Theorems.hex_15.hex_d4.Thm_GlobalTheory_Sieg_Model_ee_pt_pow
import Theorems.hex_da.hex_79.Thm_GlobalTheory_Sieg_Model_hasProd_geom
import Theorems.hex_67.hex_7d.Thm_GlobalTheory_Sieg_Model_hasProd_inv
import Theorems.hex_27.hex_c3.Thm_GlobalTheory_Sieg_Model_hasProd_pow
import Theorems.hex_eb.hex_1d.Thm_GlobalTheory_Sieg_Model_ne_one_of_not_int
import Theorems.hex_5f.hex_51.Thm_GlobalTheory_Sieg_Model_norm_ee_lt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Hol
namespace GlobalTheory.Sieg.Hol
theorem _root_.solution {c : ℕ} {x : Fin 2 → ℚ} (h : admitted c x) (τ : ℍ) :
    geomProd (ee τ) (ee (pt x τ) ^ c) * geomProd (ee τ) (ee (pt x τ) ^ c)⁻¹ ≠ 0 ∧
    ∏' m : ℕ, cthFac c (ee τ) (ee (pt x τ)) (m + 1) =
      geomProd (ee τ) (ee (pt x τ)) ^ (c ^ 2) * geomProd (ee τ) (ee (pt x τ))⁻¹ ^ (c ^ 2) /
        (geomProd (ee τ) (ee (pt x τ) ^ c) * geomProd (ee τ) (ee (pt x τ) ^ c)⁻¹) := by
  obtain ⟨hc1, hc6, hnot⟩ := h
  have hq : ‖ee τ‖ < 1 := norm_ee_lt_one τ
  have hx : ¬ (x 0 ∈ Set.range ((↑) : ℤ → ℚ) ∧ x 1 ∈ Set.range ((↑) : ℤ → ℚ)) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact hnot ⟨⟨(c : ℤ) * a, by push_cast; rw [ha]⟩, ⟨(c : ℤ) * b, by push_cast; rw [hb]⟩⟩
  have hcx : ¬ ((c • x) 0 ∈ Set.range ((↑) : ℤ → ℚ) ∧ (c • x) 1 ∈ Set.range ((↑) : ℤ → ℚ)) := by
    simpa [nsmul_eq_mul] using hnot
  have htc : ee (pt x τ) ^ c = ee (pt (c • x) τ) := ee_pt_pow c x τ
  have n1 : ∀ m : ℕ, 1 - ee τ ^ (m + 1) * ee (pt x τ) ≠ 0 := fun m => (ne_one_of_not_int hx τ (m + 1)).1
  have n2 : ∀ m : ℕ, 1 - ee τ ^ (m + 1) * (ee (pt x τ))⁻¹ ≠ 0 := fun m => (ne_one_of_not_int hx τ (m + 1)).2
  have n3 : ∀ m : ℕ, 1 - ee τ ^ (m + 1) * ee (pt x τ) ^ c ≠ 0 := fun m => by
    rw [htc]; exact (ne_one_of_not_int hcx τ (m + 1)).1
  have n4 : ∀ m : ℕ, 1 - ee τ ^ (m + 1) * (ee (pt x τ) ^ c)⁻¹ ≠ 0 := fun m => by
    rw [htc]; exact (ne_one_of_not_int hcx τ (m + 1)).2
  obtain ⟨P1, -, h1⟩ := hasProd_geom hq _ n1
  obtain ⟨P2, -, h2⟩ := hasProd_geom hq _ n2
  obtain ⟨P3, hP3, h3⟩ := hasProd_geom hq _ n3
  obtain ⟨P4, hP4, h4⟩ := hasProd_geom hq _ n4
  have e1 : geomProd (ee τ) (ee (pt x τ)) = P1 := h1.tprod_eq
  have e2 : geomProd (ee τ) (ee (pt x τ))⁻¹ = P2 := h2.tprod_eq
  have e3 : geomProd (ee τ) (ee (pt x τ) ^ c) = P3 := h3.tprod_eq
  have e4 : geomProd (ee τ) (ee (pt x τ) ^ c)⁻¹ = P4 := h4.tprod_eq
  rw [e1, e2, e3, e4]
  refine ⟨mul_ne_zero hP3 hP4, ?_⟩
  have hall := ((hasProd_pow h1 (c ^ 2)).mul (hasProd_pow h2 (c ^ 2))).mul
    (hasProd_inv (h3.mul h4) (mul_ne_zero hP3 hP4))
  rw [div_eq_mul_inv, ← hall.tprod_eq]
  refine tprod_congr fun m => ?_
  unfold cthFac
  rw [div_eq_mul_inv]
end GlobalTheory.Sieg.Hol
