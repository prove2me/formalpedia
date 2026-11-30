-- Prove2me | solution 1 for GlobalTheory.SiegTwo.dm_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:16:56.328249+00:00
-- url     : https://prove2.me/submissions/7d8bbcc8-c9f9-4608-8232-f61e3865d41c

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
import Theorems.hex_3d.hex_cf.Thm_GlobalTheory_SiegTwo_gen_mem
import Theorems.hex_98.hex_e3.Thm_GlobalTheory_Glue_IsNTr_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_4c.hex_fc.Thm_GlobalTheory_QFam_HasQ_add
import Theorems.hex_17.hex_f3.Thm_GlobalTheory_Sieg_Gal_Cj_congr
import Theorems.hex_00.hex_fe.Thm_GlobalTheory_Sieg_Gal_Rel_congr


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
theorem _root_.solution (hv : v ≠ 0) {s t : ℤ} {x y : ℂ × ℂ} (hx : x ∈ jets M A v s) (hy : y ∈ jets M A v t) :
    dm x y ∈ jets M A v (s + t) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨l, hl, rfl⟩ := hy
      have h : (M : ℤ) ∣ s + t - A * (k + l) := by
        have := dvd_add hk hl
        rwa [show s - A * k + (t - A * l) = s + t - A * (k + l) by ring] at this
      convert gen_mem (v := v) h using 1
      simp only [dm, zpow_add₀ hv]
      push_cast
      congr 1
      ring
    | zero => simp only [dm, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_mul, add_zero]; exact zero_mem (jets M A v (s + t))
    | add y y' _ _ h1 h2 => convert add_mem h1 h2 using 1; simp only [dm, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add]; congr 1 <;> ring
    | neg y _ h1 => convert neg_mem h1 using 1; simp only [dm, Prod.neg_mk, Prod.fst_neg, Prod.snd_neg]; congr 1 <;> ring
  | zero => simp only [dm, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_mul, add_zero]; exact zero_mem (jets M A v (s + t))
  | add y y' _ _ h1 h2 => convert add_mem h1 h2 using 1; simp only [dm, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add]; congr 1 <;> ring
  | neg y _ h1 => convert neg_mem h1 using 1; simp only [dm, Prod.neg_mk, Prod.fst_neg, Prod.snd_neg]; congr 1 <;> ring
end GlobalTheory.SiegTwo
