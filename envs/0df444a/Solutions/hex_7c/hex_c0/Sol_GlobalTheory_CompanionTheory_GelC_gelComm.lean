-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GelC.gelComm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:53:19.880127+00:00
-- url     : https://prove2.me/submissions/2d8e379e-1c34-4095-98fe-b2835a656639

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_0d.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommute
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_CompanionTheory_GelC_trace_intertw
import Theorems.hex_c0.hex_41.Thm_GlobalTheory_CompanionTheory_GelC_rd_val
import Theorems.hex_6b.hex_52.Thm_GlobalTheory_CompanionTheory_GelC_gel_val
import Theorems.hex_4e.hex_c3.Thm_GlobalTheory_CompanionTheory_GelC_rtr_val
import Theorems.hex_44.hex_bf.Thm_GlobalTheory_CompanionTheory_GelC_ltr_val
import Theorems.hex_d7.hex_0d.Thm_GlobalTheory_CompanionTheory_GelC_cmap_val
import Theorems.hex_8c.hex_89.Thm_GlobalTheory_CompanionTheory_GelC_rd_ltr
import Theorems.hex_96.hex_a6.Thm_GlobalTheory_CompanionTheory_GelC_rd_cmap
import Theorems.hex_2e.hex_b3.Thm_GlobalTheory_CompanionTheory_GelC_T_intertw
import Theorems.hex_5d.hex_b0.Thm_GlobalTheory_CompanionTheory_GelC_tr_rd
import Theorems.hex_d5.hex_4e.Thm_GlobalTheory_CompanionTheory_GelC_tr_rtr
import Theorems.hex_57.hex_d7.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_congr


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
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelC
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.RCalc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.GelC
theorem _root_.solution : PositivityTheory.RgBcC.GelComm := by
  intro n V V' _ _ _ _ s m f hf
  set x : Sm n V := cut f hf with hx
  have hxf : Set.EqOn f x.1 (GLs n) := fun g hg => (cut_apply hf hg).symm
  have hgel := gel_val s x hxf m
  refine ⟨(Sm.sm (tr V n s m x)).congr hgel, fun g hg => ⟨fun X => ?_, fun h hh => ⟨?_, ?_⟩, fun A => ?_⟩⟩
  · have h1 : Set.EqOn (Rd X f) (rd X x).1 (GLs n) := fun g' hg' => by
      rw [rd_val _ _ hg']
      exact Rd_congr X hxf hg'
    rw [gel_val s (rd X x) h1 m hg, ← tr_rd, rd_val _ _ hg]
    exact (Rd_congr X hgel hg).symm
  · have h1 : Set.EqOn (fun y => f (h * y)) (ltr h hh x).1 (GLs n) := fun g' hg' => by
      rw [ltr_val _ _ _ hg']
      exact hxf (mul_mem hh hg')
    have h2 : ∀ a b (y : Sm n V), ltr h hh (eM V n s a b y) = eM V n s a b (ltr h hh y) := fun a b y =>
      T_intertw (ltr h hh) (fun X z => rd_ltr X h hh z) s _ y
    rw [gel_val s _ h1 m hg, hgel (mul_mem hh hg)]
    have h3 := trace_intertw (eM V n s) (eM V n s) (ltr h hh) h2 m x
    show (tr V n s m (ltr h hh x)).1 g = _
    rw [show tr V n s m (ltr h hh x) = ltr h hh (tr V n s m x) from h3.symm, ltr_val _ _ _ hg]
  · have h1 : Set.EqOn (fun y => f (y * h)) (rtr h hh x).1 (GLs n) := fun g' hg' => by
      rw [rtr_val _ _ _ hg']
      exact hxf (mul_mem hg' hh)
    rw [gel_val s _ h1 m hg, hgel (mul_mem hg hh), ← tr_rtr, rtr_val _ _ _ hg]
  · have h1 : Set.EqOn (fun y => A (f y)) (cmap A x).1 (GLs n) := fun g' hg' => by
      rw [cmap_val _ _ hg']
      exact congrArg A (hxf hg')
    have h2 : ∀ a b (y : Sm n V), cmap A (eM V n s a b y) = eM V' n s a b (cmap A y) := fun a b y =>
      T_intertw (cmap A) (fun X z => rd_cmap X A z) s _ y
    rw [gel_val s _ h1 m hg, hgel hg]
    have h3 := trace_intertw (eM V n s) (eM V' n s) (cmap A) h2 m x
    show (tr V' n s m (cmap A x)).1 g = _
    rw [show tr V' n s m (cmap A x) = cmap A (tr V n s m x) from h3.symm, cmap_val _ _ hg]
end GlobalTheory.CompanionTheory.GelC
