-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq.losses5
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:02:07.155882+00:00
-- url     : https://prove2.me/submissions/a57cc15f-f8f7-4d74-b38a-0234abfb133d

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
theorem _root_.solution (C : Consts) (hA : LossBounds A C) : LossBounds B C  := by
  intro u0
  have h1 := hA u0
  have e : B.LoP C = A.LoP C := by
    unfold Formalism.RankGapBounds.WeightedMeanData.Data.LoP
    rw [← h.nT, ← h.b, ← h.x, ← h.ε]
  rw [e, ← h.ASK u0, ← h.Ga u0, ← h.IO u0]
  exact h1

