-- Prove2me | solution 1 for Formalism.L2.Pj.datInt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:42:58.793098+00:00
-- url     : https://prove2.me/submissions/ac96ca67-df7c-4e5a-afa0-1c631f0b5f90

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Theorems.hex_d0.hex_1e.Thm_Formalism_L2_Pj_hT_lat_mem
import Theorems.hex_08.hex_bc.Thm_Formalism_L2_Pj_trace_int_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions FractionalIdeal
open scoped Pointwise
attribute [local instance] Formalism.L2.Pj.instStarHermitianHost
namespace Formalism.L2.Pj
theorem _root_.solution (hP : Formalism.BasicNotions.FactPrincipalDatum) (D : D7) (j : ℕ) : DatInt D j := by
  intro x y
  exact trace_int_of_mem hP D (hT_lat_mem D j x.2 y.2)
end Formalism.L2.Pj
