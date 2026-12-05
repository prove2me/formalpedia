-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.LeviQ.lFq_bd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:34:05.553155+00:00
-- url     : https://prove2.me/submissions/750ec137-33eb-42ee-90e6-b7713881096e

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_5d.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionPreservesSupportDegree
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
import Definitions.hex_6f.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentation
import Definitions.hex_7b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketWedgeFormula
import Definitions.hex_ae.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketLeviModuleBoundaryPart
import Theorems.hex_fa.hex_23.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_annq_eq_zero
import Theorems.hex_a6.hex_11.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_annq_supp
import Theorems.hex_71.hex_93.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_bdq_eq
import Theorems.hex_b0.hex_6b.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_bracket_levi_cubicBoundaryPart
import Theorems.hex_4e.hex_4e.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_bracket_levi_moduleBoundaryPart
import Theorems.hex_15.hex_73.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_coef_zero
import Theorems.hex_2c.hex_b3.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_liftq_apply
import Theorems.hex_88.hex_0e.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_lin_q

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.LeviQ
open CompanionTheory.D.LK (Pos)
open CompanionTheory.RgExh.U (adC)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
open GlobalTheory.CompanionTheory.RealMult.TorC (br Dm br_mul br_add_left br_add_right br_smul_right br_sum_right br_anti dm_a dm_c bracket_wedge_formula
  br_lift_dm)
variable {E1 E2 : Fin n → Fin n → Module.End ℂ V}
theorem solution (hP : PairRel E1 E2) {lev : Fin n → ℕ} (hm : Monotone lev) {x : Cq n V} (hx : SuppQ (inUL lev) x)
    (s : Bool) {p q : Fin n} (hpq : lev p = lev q) :
    lFq E1 E2 s p q (bdq E1 E2 x) = bdq E1 E2 (lFq E1 E2 s p q x) := by
  have h1 : br (lFq E1 E2 s p q) (moduleBoundaryPart E1 E2) x = 0 := by
    rw [bracket_levi_moduleBoundaryPart, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : inUL lev l
    · rw [lin_q hP hm hpq s hl]
      refine funext fun A => ?_
      simp [liftq_apply]
    · rw [Module.End.mul_apply, annq_eq_zero hx hl, map_zero]
  have h2 : br (lFq E1 E2 s p q) (cubicBoundaryPart n V) x = 0 := by
    rw [bracket_levi_cubicBoundaryPart]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
    by_cases ha : inUL lev a
    · by_cases hb : inUL lev b
      · rw [coef_zero hm hpq ha hb, zero_smul]
      · simp only [Module.End.mul_apply]
        rw [annq_eq_zero (annq_supp hx a) hb, map_zero, smul_zero]
    · simp only [Module.End.mul_apply]
      rw [annq_eq_zero hx ha, map_zero, map_zero, smul_zero]
  rw [bdq_eq]
  simp only [br, LinearMap.sub_apply, Module.End.mul_apply] at h1 h2
  simp only [LinearMap.add_apply, map_add]
  rw [sub_eq_zero.1 h1, sub_eq_zero.1 h2]
