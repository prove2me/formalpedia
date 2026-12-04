-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.CapProdProof.capProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:36:21.039497+00:00
-- url     : https://prove2.me/submissions/fee450f2-09e6-437a-9a0e-5cf8bbdea0ef

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_39.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardBlocksLevelSum
import Definitions.hex_55.hex_07.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CenterActionCommutesLeviDifference
import Definitions.hex_ed.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteLeviBoundaryAndLift
import Theorems.hex_f4.hex_4a.Thm_GlobalTheory_CompanionTheory_PairMult_CapProdProof_evalPair_injLeft_eq_eval
import Theorems.hex_18.hex_42.Thm_GlobalTheory_CompanionTheory_PairMult_CapProdProof_isSubL_inUL
import Theorems.hex_08.hex_e0.Thm_GlobalTheory_CompanionTheory_PairMult_CapProdProof_commute_levi_boundary_and_lift
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ca.hex_08.Thm_GlobalTheory_CompanionTheory_RgCOBlock_ev_fa
import Theorems.hex_86.hex_06.Thm_GlobalTheory_CompanionTheory_RgCOBlock_stdBlocks_clusters
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.CapProdProof
open Formalism.REAL (GlRel qdet)
open CompanionTheory.D.LK (Pos)
open GlobalTheory.CompanionTheory.RgCOBlock (fa fb sz)
variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.PairMult.CapProdProof
theorem _root_.solution : GenCOU2 → CapProd := by
  intro hG n M lev h hm hM V _ _ E1 E2 hP s Y r hq j x hS hD hc
  have hlev := (GlobalTheory.CompanionTheory.RgCOBlock.stdBlocks_clusters n M lev h hm hM).1
  obtain ⟨w, w1, w2, w3⟩ := hG n lev (inUL lev) (injL s (fa n Y)) (injL s (fb (sz lev M) h Y)) hm (isSubL_inUL lev)
    (fun V _ _ E1 E2 hP => commute_levi_boundary_and_lift n M lev h hm hlev s Y V E1 E2 hP) V E1 E2 hP j x hS hD hc
  refine ⟨w, w1, w2, ?_⟩
  rw [← w3, evalPair_injLeft_eq_eval, GlobalTheory.CompanionTheory.RgCOBlock.ev_fa, hq]
  congr 1
end GlobalTheory.CompanionTheory.PairMult.CapProdProof
