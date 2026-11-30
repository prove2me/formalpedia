-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq.errWindows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:43:55.662551+00:00
-- url     : https://prove2.me/submissions/31dbfaba-a6f3-4a8a-99c6-ac964072b963

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
open Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
variable {U0 : Type} [Fintype U0] {W : U0 → Type} [∀ u0, Fintype (W u0)] [∀ u0, Nonempty (W u0)] {Top Top' : Type}
  [Fintype Top] [Fintype Top'] {m f f' : ℕ} {A : Data U0 W Top m f} {B : Data U0 W Top' m f'} {eT : Top ≃ Top'}
  {eF : Fin f ≃ Fin f'}
variable (h : FieldEq A B eT eF)
include h
namespace Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
theorem _root_.solution (C : Consts) (Xpp eK K : ℝ) (hA : ErrWindows A C Xpp eK K) : ErrWindows B C Xpp eK K := by
  obtain ⟨⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22,
    w23, w24, w25, w26, w27, wC⟩, wEta⟩ := hA
  rw [h.x] at w1 w5 w7 w8 w11 w14 w16
  rw [h.ε] at w2 w3 w7 w14 w16
  rw [h.b] at w4 w5
  rw [h.a] at w5 w12 w18 w20
  rw [h.nT] at w6
  rw [h.k] at w8 w10 w11 w12 w18 w24
  rw [h.L] at w13 w14
  rw [h.La] at w15 w16
  rw [h.b'] at w17 w18
  rw [h.B0] at w22
  rw [h.Nc] at w23
  rw [h.delBar] at w25
  rw [h.etaBar] at w26
  rw [h.eBar] at w27
  rw [h.etaBar, h.eBar, h.x, h.b, h.ε, h.nT, h.a] at wEta
  refine ⟨⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, fun t => ?_, w22,
    w23, w24, w25, w26, w27, wC⟩, wEta⟩
  have := w21 (eT.symm t)
  rwa [h.aT, Equiv.apply_symm_apply, h.a] at this
end Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
