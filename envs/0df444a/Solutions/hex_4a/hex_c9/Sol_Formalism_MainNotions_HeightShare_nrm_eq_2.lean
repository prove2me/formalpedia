-- Prove2me | solution 2 for Formalism.MainNotions.HeightShare.nrm_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:23:03.905723+00:00
-- url     : https://prove2.me/submissions/c800c14d-8a39-41e3-a4df-25006d38701d

import Mathlib
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_7e.hex_dc.Def_Formalism_SharpRestriction_Divisibility_HeightShare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.HeightShare
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.BasicNotions
variable {F : Type} [Field F] [NumberField F] [StarRing F]
theorem solution (A : HLat F) (v : InfinitePlace F) (x : A.V) :
    nrm A v x = Real.sqrt (nsq A v (coordC A v x)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
