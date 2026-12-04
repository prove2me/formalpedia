-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.LeviQ.br_dm_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:47:43.511169+00:00
-- url     : https://prove2.me/submissions/e4dcaac2-7fd2-47cb-8e7e-2605ed65dbcf

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_5d.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionPreservesSupportDegree
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
import Definitions.hex_6f.hex_7c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionIsGlRepresentation
import Definitions.hex_7b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketWedgeFormula
import Definitions.hex_ae.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketLeviModuleBoundaryPart
import Theorems.hex_09.hex_60.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_br_lift_annq
import Theorems.hex_56.hex_a0.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_br_lift_creq
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_add_left
import Theorems.hex_df.hex_43.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_add_right
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_anti
import Theorems.hex_11.hex_ef.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_lift_dm
import Theorems.hex_6b.hex_f6.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_mul
import Theorems.hex_ee.hex_d6.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_smul_right
import Theorems.hex_89.hex_8f.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_br_sum_right
import Theorems.hex_42.hex_d0.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_bracket_wedge_formula
import Theorems.hex_41.hex_49.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_dm_a
import Theorems.hex_8e.hex_1d.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_dm_c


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
variable (E1 E2 : Fin n → Fin n → Module.End ℂ V)
namespace GlobalTheory.CompanionTheory.PairMult.LeviQ
theorem _root_.solution (A : Lt n → Lt n → ℂ) (T : Module.End ℂ V) :
    br (Dm annq creq A) (liftq n T : Module.End ℂ (Cq n V)) = 0 := by
  rw [br_anti, br_lift_dm (fun i => br_lift_annq T i) (fun i => br_lift_creq T i), neg_zero]
end GlobalTheory.CompanionTheory.PairMult.LeviQ
