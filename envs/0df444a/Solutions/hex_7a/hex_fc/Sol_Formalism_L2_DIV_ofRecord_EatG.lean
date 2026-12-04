-- Prove2me | solution 1 for Formalism.L2.DIV.ofRecord_EatG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:52:51.346233+00:00
-- url     : https://prove2.me/submissions/4299008a-9836-478f-9267-084552d8b6c0

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_48.hex_a2.Thm_Formalism_L2_DIV_ofRecord_FTypeG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
open Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
variable {p : ℕ} (hh : Formalism.MainNotions.G.hP D p = (ofRecord D L Del h0).hP p)
omit hh
namespace Formalism.L2.DIV
theorem _root_.solution (hK : DV.KapDef D) (hEta : L.etaSz = (D.R.m : ℝ) * (h0 : ℝ)) (X : ErrX D) (c : ErrC) (i : Fin 2)
    (u : D.what₂.Word) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (w : D.what₂.places.Pl) (bar : Bool)
    (hv : vNN X i u j w = if bar then (((ofRecord D L Del h0).Dpi (letterOf D L Del h0 u) j : ℚ) : ℝ) else 0) :
    (ofRecord D L Del h0).EatG c.g (letterOf D L Del h0 u) j bar = EatG L X c i u j w := by
  have hE : (ofRecord D L Del h0).eta = L.etaSz := hEta.symm
  unfold NumDatum.EatG EatG
  rw [ofRecord_FTypeG D L Del h0 hK h1 h2, hv, hE]
  rfl
end Formalism.L2.DIV
