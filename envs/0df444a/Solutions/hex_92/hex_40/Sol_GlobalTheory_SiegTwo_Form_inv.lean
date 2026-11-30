-- Prove2me | solution 1 for GlobalTheory.SiegTwo.Form.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:20:38.531703+00:00
-- url     : https://prove2.me/submissions/06140164-9b48-48e1-ae9e-3f66beeceabf

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_43.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTower
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsupp
import Theorems.hex_5e.hex_20.Thm_GlobalTheory_SiegTwo_IsU_inv
import Theorems.hex_ac.hex_09.Thm_GlobalTheory_SiegQ_Good_inv
import Theorems.hex_7c.hex_a8.Thm_GlobalTheory_Sieg_DlogOne_LD_inv
import Theorems.hex_44.hex_fd.Thm_GlobalTheory_Sieg_DlogOne_LD_zpow_neg
import Theorems.hex_d0.hex_5e.Thm_GlobalTheory_Sieg_Gal_Rel_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ GlobalTheory.Sieg.DlogOne GlobalTheory.Sieg.Model Filter
open GlobalTheory GlobalTheory.SiegTwo
variable {M : ℕ} {A : ℤ} {v : ℂ}
namespace GlobalTheory.SiegTwo
namespace Form
theorem _root_.solution (hv : v ≠ 0) {f l : ℂ → ℂ} (h : Form M A v f l) : Form M A v (fun z => (f z)⁻¹) (fun z => -l z) := by
  obtain ⟨k, i, σ, U, L, h1, h2, h3, h4⟩ := h
  refine ⟨-k, -i, σ, _, _, h1, ?_, h3.inv hv, fun z a b => ?_⟩
  · have := h2.neg_right
    rwa [show -(k - A * i) = -k - A * -i by ring] at this
  · have : σ⁻¹ = σ := by rcases h1 with rfl | rfl <;> simp
    simp only [(h4 z a b).1, (h4 z a b).2, zpow_neg, mul_inv, this]
    push_cast
    exact ⟨trivial, by ring⟩
end Form
end GlobalTheory.SiegTwo
