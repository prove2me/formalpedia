-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq.losses5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:45:33.219154+00:00
-- url     : https://prove2.me/submissions/ed0bdf3f-efe5-4692-ba37-a7b51f79d929

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_ad.hex_ed.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fGa
import Theorems.hex_1a.hex_85.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fASK
import Theorems.hex_38.hex_de.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_fIO
import Theorems.hex_67.hex_ad.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_LoP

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
theorem _root_.solution (C : Consts) (hA : LossBounds A C) : LossBounds B C := by
  intro u0
  have h1 := hA u0
  rw [h.fASK, h.fGa, h.LoP, h.fIO] at h1
  exact h1
end Formalism.L2.GlobalTheoryTheory.FamRec.FieldEq
