-- Prove2me | solution 1 for PositivityTheory.RgBcC.eigLocal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T15:35:16.549954+00:00
-- url     : https://prove2.me/submissions/907d4720-48cf-4f2a-9aaf-cdf4ad753c9d

import Definitions.hex_ce.hex_57.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_EigLocal
import Definitions.hex_7b.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_AdjugateDifferentiability_EpowCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgBcC
open Cxf

theorem solution : EigLocal := by
--EXTRA--
  intro n χ V _ _ f f' hff' hf
  have hGo : IsOpen (GLs n) := by
    have hc : Continuous (fun x : PositivityTheory.RgTw.Mat n => x.det) := by fun_prop
    exact isOpen_ne_fun hc continuous_const
  have hcongr : ∀ (s : Bool) (a b : Fin n) (u v : PositivityTheory.RgTw.Mat n → V) (y : PositivityTheory.RgTw.Mat n), u =ᶠ[nhds y] v →
      Eu s a b u y = Eu s a b v y := by
    intro s a b u v y h
    unfold Eu Rd
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [h.fderiv_eq]
  have hE : ∀ (s : Bool) (m : ℕ) (a b : Fin n), Set.EqOn (Epow s m a b f) (Epow s m a b f') (GLs n) := by
    intro s m
    induction m with
    | zero =>
      intro a b y hy
      simp only [Epow]
      split_ifs
      · exact hff' y hy
      · rfl
    | succ m ih =>
      intro a b y hy
      simp only [Epow, Finset.sum_apply]
      refine Finset.sum_congr rfl fun c _ => hcongr s a c _ _ y ?_
      filter_upwards [hGo.mem_nhds hy] with z hz
      exact ih c b hz
  intro s m g hg
  have h1 : gel s m f' g = gel s m f g := by
    unfold gel
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => (hE s m a a hg).symm
  rw [h1, hf s m g hg, hff' g hg]

