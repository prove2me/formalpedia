-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters.IsFdegPar.pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:47:28.022293+00:00
-- url     : https://prove2.me/submissions/1a9fa897-96f1-4164-bcce-ecd589c61cb5

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters
namespace GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters
namespace IsFdegPar
theorem _root_.solution {n : ℕ} {P : SignedPar n} {d : ℝ} (h : IsFdegPar P d) : 0 < d := by
  obtain ⟨⟨H, _, _, σ, hσ⟩, h2⟩ := h
  obtain ⟨_, μ, _, hd⟩ := h2 H σ hσ
  exact hd.1
end IsFdegPar
end GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters
