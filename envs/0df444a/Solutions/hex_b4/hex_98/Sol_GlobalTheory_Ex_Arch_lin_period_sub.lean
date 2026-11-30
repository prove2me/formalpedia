-- Prove2me | solution 1 for GlobalTheory.Ex.Arch.lin_period_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:45:21.689959+00:00
-- url     : https://prove2.me/submissions/5d6286f7-3ba7-4a32-91f5-aa18e044b520

import Mathlib
import Definitions.hex_8e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ReframeSt
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_62.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSumAppellHumbert
import Theorems.hex_3e.hex_e0.Thm_GlobalTheory_Ex_Arch_hermForm_sub_swap
import Theorems.hex_81.hex_49.Thm_GlobalTheory_Ex_Arch_lin_period
import Theorems.hex_52.hex_78.Thm_GlobalTheory_AnArc_EF_apply
import Theorems.hex_1f.hex_c2.Thm_GlobalTheory_AnArc_H_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm eTwoPi)
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Arch
variable {O : Type} [CommRing O] [StarRing O] (B : AnArc O)
namespace GlobalTheory.Ex.Arch
theorem _root_.solution (w : ℂ) (a c : B.La) :
    lin B a (B.Pw w c) - lin B c (B.Pw w a) = -(2 * Real.pi * Complex.I) * B.EF a c := by
  have h := hermForm_sub_swap B.Hm_herm a.l c.l
  rw [← B.Ef_eq, ← B.H_def, ← B.H_def] at h
  rw [lin_period, lin_period, B.T_symm c.y, B.be_symm c.y, AnArc.EF_apply]
  push_cast at h ⊢
  linear_combination (-Real.pi : ℂ) * h
end GlobalTheory.Ex.Arch
