-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.LeviQ.lFq_rel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:51:09.710341+00:00
-- url     : https://prove2.me/submissions/10824f57-253a-47d7-9bac-7e510986a7d3

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_5d.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionPreservesSupportDegree
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
import Definitions.hex_6f.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentation
import Definitions.hex_7b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketWedgeFormula
import Definitions.hex_ae.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketLeviModuleBoundaryPart
import Theorems.hex_e5.hex_ec.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_br_L_lift
import Theorems.hex_09.hex_60.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_br_lift_annq
import Theorems.hex_56.hex_a0.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_br_lift_creq
import Theorems.hex_d4.hex_e0.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_dm_comm_apply
import Theorems.hex_f1.hex_02.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_lFq_eq
import Theorems.hex_2c.hex_b3.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_liftq_apply
import Theorems.hex_d2.hex_44.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_ts_rel
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_add_left
import Theorems.hex_df.hex_43.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_add_right
import Theorems.hex_11.hex_ef.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_lift_dm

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
    (s t : Bool) {p q r v : Fin n} (hpq : lev p = lev q) (hrv : lev r = lev v) :
    lFq E1 E2 s p q (lFq E1 E2 t r v x) - lFq E1 E2 t r v (lFq E1 E2 s p q x) =
      (if q = r then lFq E1 E2 (s == t) p v x else 0) - (if v = p then lFq E1 E2 (s == t) r q x else 0) := by
  have hb : br (lFq E1 E2 s p q) (lFq E1 E2 t r v) =
      liftq n (br (Ts E1 E2 s p q) (Ts E1 E2 t r v)) + br (Dm annq creq (Mt s p q)) (Dm annq creq (Mt t r v)) := by
    rw [lFq_eq E1 E2 t r v, br_add_right, br_L_lift, lFq_eq E1 E2 s p q, br_add_left,
      br_lift_dm (fun i => br_lift_annq _ i) (fun i => br_lift_creq _ i), zero_add]
  have h := LinearMap.congr_fun hb x
  rw [LinearMap.add_apply, dm_comm_apply hm hx hpq hrv, ts_rel hP] at h
  have hsub : ∀ S T : Module.End ℂ V, (liftq n (S - T) : Module.End ℂ (Cq n V)) x = liftq n S x - liftq n T x :=
    fun S T => by
      funext A
      simp [liftq_apply]
  rw [hsub] at h
  simp only [br, LinearMap.sub_apply, Module.End.mul_apply] at h
  rw [h]
  simp only [lFq_eq, LinearMap.add_apply]
  have h0 : (liftq n (0 : Module.End ℂ V) : Module.End ℂ (Cq n V)) x = 0 := by
    funext A
    simp [liftq_apply]
  split_ifs <;> (try simp only [h0]) <;> abel
