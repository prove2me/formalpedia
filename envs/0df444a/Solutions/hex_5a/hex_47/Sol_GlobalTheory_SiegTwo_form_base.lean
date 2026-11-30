-- Prove2me | solution 1 for GlobalTheory.SiegTwo.form_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:45:19.939252+00:00
-- url     : https://prove2.me/submissions/4f5c1255-bb2d-4b6d-b23f-9605fb9fa9b9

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
import Theorems.hex_4b.hex_67.Thm_GlobalTheory_SiegTwo_IsU_mul
import Theorems.hex_fa.hex_cc.Thm_GlobalTheory_SiegTwo_IsU_lin
import Theorems.hex_fb.hex_50.Thm_GlobalTheory_SiegTwo_IsU_ep
import Theorems.hex_a4.hex_d0.Thm_GlobalTheory_SiegTwo_Form_congr
import Theorems.hex_20.hex_f6.Thm_GlobalTheory_SiegTwo_IsU_form
import Theorems.hex_02.hex_07.Thm_GlobalTheory_SiegTwo_Form_mul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_57.hex_ca.Thm_GlobalTheory_SiegQ_Good_lin
import Theorems.hex_b7.hex_36.Thm_GlobalTheory_Sieg_DlogOne_LD_mul
import Theorems.hex_44.hex_fd.Thm_GlobalTheory_Sieg_DlogOne_LD_zpow_neg
import Theorems.hex_17.hex_f3.Thm_GlobalTheory_Sieg_Gal_Cj_congr
import Theorems.hex_bf.hex_9d.Thm_GlobalTheory_Sieg_Gal_Cj_mul
import Theorems.hex_00.hex_fe.Thm_GlobalTheory_Sieg_Gal_Rel_congr
import Theorems.hex_46.hex_06.Thm_GlobalTheory_Sieg_Gal_Rel_mul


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
theorem _root_.solution (hM : 0 < M) (hv : ‖v‖ = 1) {j : ℤ} {B : ℕ} (h0 : 0 < B) (hB : B < M) (hd : (M : ℤ) ∣ B - A * j) :
    Form M A v (fun z => Th (z ^ M) (z ^ (B : ℤ) * v ^ j)) (fun z => j * E (z ^ M) (z ^ (B : ℤ) * v ^ j)) := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have h1 := IsU.lin (M := M) (A := A) hv h0 hd
  have h2 := IsU.ep (A := A) hM hv (j := j) (e := M + B) (by omega) (by
    have := dvd_add hd (dvd_refl (M : ℤ))
    rwa [show B - A * j + (M : ℤ) = ((M + B : ℕ) : ℤ) - A * j by push_cast; ring] at this)
  have h3 := IsU.ep (A := A) hM hv (j := -j) (e := M - B) (by omega) (by
    have := dvd_sub (dvd_refl (M : ℤ)) hd
    rwa [show (M : ℤ) - (B - A * j) = ((M - B : ℕ) : ℤ) - A * -j by push_cast [hB.le]; ring] at this)
  refine ((h1.mul hv0 h2).mul hv0 h3).form.congr fun z hz0 hz => ?_
  have e1 : ∀ m : ℕ, (z ^ M) ^ (m + 1) * (z ^ B * v ^ j) = v ^ j * z ^ (M + B + m * M) := fun m => by ring
  have e2 : ∀ m : ℕ, (z ^ M) ^ (m + 1) * (z ^ B * v ^ j)⁻¹ = v ^ (-j) * z ^ (M - B + m * M) := fun m => by
    have h : M * (m + 1) = M - B + m * M + B := by
      have : M - B + B = M := by omega
      nlinarith
    rw [← pow_mul, h, pow_add _ _ B, zpow_neg]
    field_simp
  simp only [zpow_natCast, Th, E, gP, gS, e1, e2, SiegQ.ep, lam]
  rw [mul_comm (z ^ B)]
  push_cast
  exact ⟨rfl, by ring⟩
end GlobalTheory.SiegTwo
