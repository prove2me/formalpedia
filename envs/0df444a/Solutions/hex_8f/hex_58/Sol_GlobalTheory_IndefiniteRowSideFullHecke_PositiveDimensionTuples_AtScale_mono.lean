-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.PositiveDimensionTuples.AtScale.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:18.899135+00:00
-- url     : https://prove2.me/submissions/3c55f694-2088-4003-a6db-54ffc9956349

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PositiveRowsTuple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField IsDedekindDomain Polynomial
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PositiveDimensionTuples
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.PositiveDimensionTuples.factPrime
namespace GlobalTheory.IndefiniteRowSideFullHecke.PositiveDimensionTuples
namespace AtScale
theorem _root_.solution {eps x0 x1 : ℝ} {D : D7} (h : AtScale eps x1 D) (hx : x0 ≤ x1) : AtScale eps x0 D :=
  let ⟨L, h1, h2, h3⟩ := h
  ⟨L, h1, hx.trans h2, h3⟩
end AtScale
end GlobalTheory.IndefiniteRowSideFullHecke.PositiveDimensionTuples
