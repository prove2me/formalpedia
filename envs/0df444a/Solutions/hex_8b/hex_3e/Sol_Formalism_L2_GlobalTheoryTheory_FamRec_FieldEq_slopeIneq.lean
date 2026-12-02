-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq.slopeIneq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:45:43.054277+00:00
-- url     : https://prove2.me/submissions/68b116b2-3728-4f00-bc79-0b4842f33fbf

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_27.hex_66.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fmuMinCC
import Theorems.hex_5b.hex_a0.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fHH
import Theorems.hex_17.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fdel
import Theorems.hex_6b.hex_58.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_f__e02d07fb57ed
import Theorems.hex_de.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fe
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_e3.hex_65.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_uF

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
theorem _root_.solution (hA : A.SlopeIneq) : B.SlopeIneq := by
  intro u0
  have h1 := hA u0
  rw [h.fdel, h.fη, h.fe, h.s, h.fmuMinCC, h.fHH, h.uF, h.fmuCC] at h1
  exact h1
end Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
