-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GelLevi.gelN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:52:51.653537+00:00
-- url     : https://prove2.me/submissions/89f44cfd-bd5b-45c2-9d4c-b9775f7c878c

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_56.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
import Theorems.hex_60.hex_26.Thm_GlobalTheory_CompanionTheory_GelLevi_trace_Pw_mem
import Theorems.hex_e3.hex_f9.Thm_GlobalTheory_CompanionTheory_GelLevi_nil_mem_GLs
import Theorems.hex_e6.hex_8d.Thm_GlobalTheory_CompanionTheory_GelLevi_Tc_stab
import Theorems.hex_6e.hex_89.Thm_GlobalTheory_CompanionTheory_GelLevi_Tc_pos
import Theorems.hex_54.hex_f1.Thm_GlobalTheory_CompanionTheory_GelLevi_Tc_lev
import Theorems.hex_07.hex_69.Thm_GlobalTheory_CompanionTheory_RCalc_DA_bracket
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_CompanionTheory_RCalc_Tc_bracket
import Theorems.hex_91.hex_cc.Thm_GlobalTheory_CompanionTheory_RCalc_gel_eq
import Theorems.hex_20.hex_f4.Thm_GlobalTheory_CompanionTheory_RCalc_mul_mem_GLs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelLevi
open GlobalTheory.CompanionTheory.RCalc (Pw)
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.GelLevi
theorem _root_.solution : GelN := by
  intro n V _ _ blk f hf hinv hvan s m g hg hb
  have hF : RCalc.res hf ∈ nilF V blk := by
    intro u hu y hy
    rw [RCalc.res_apply hf (RCalc.mul_mem_GLs (nil_mem_GLs blk hu) hy), RCalc.res_apply hf hy]
    exact hinv u hu y hy
  have hZ : RCalc.res hf ∈ levZ V blk := by
    intro y hy hyb
    rw [RCalc.res_apply hf hy]
    exact hvan y hy hyb
  have key := trace_Pw_mem (RCalc.Tc (RCalc.DA n V) s) blk (nilF V blk) (levZ V blk)
    (RCalc.Tc_bracket RCalc.DA_bracket s) (Tc_stab blk s) (fun a b h => Tc_pos blk s a b h)
    (fun a b h => Tc_lev blk s a b h) hF hZ m
  rw [RCalc.gel_eq s m hf hg]
  exact key g hg hb
end GlobalTheory.CompanionTheory.GelLevi
