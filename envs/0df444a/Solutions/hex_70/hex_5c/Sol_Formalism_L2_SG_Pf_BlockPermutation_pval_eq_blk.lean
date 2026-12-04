-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BlockPermutation.pval_eq_blk
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T20:09:46.593584+00:00
-- url     : https://prove2.me/submissions/2778d788-3f4e-4043-84b5-089050e0b3b6

import Mathlib
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_1d.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LtOfBlkOfLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BlockPermutation
open Formalism.MainNotions.S Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
variable {K : Type*} [Field K]
variable {N : ℕ} (p : Point K N)
theorem solution (a b : Fin N) (hb : blkOf p.1 a.val = blkOf p.1 b.val) : pval p.1 a.val = pval p.1 b.val := by
  suffices H : ∀ (bs : List (K × ℕ)) (i j : ℕ), blkOf bs i = blkOf bs j → pval bs i = pval bs j from
    H _ _ _ hb
  intro bs
  induction bs with
  | nil => intros; simp [pval]
  | cons x bs ih =>
    obtain ⟨t, s⟩ := x
    intro i j h
    simp only [blkOf, pval] at h ⊢
    split_ifs at h ⊢ <;> first | rfl | omega | exact ih _ _ (by omega)
