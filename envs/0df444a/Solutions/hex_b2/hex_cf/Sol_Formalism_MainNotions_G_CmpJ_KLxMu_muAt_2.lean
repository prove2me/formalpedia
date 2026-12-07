-- Prove2me | solution 2 for Formalism.MainNotions.G.CmpJ.KLxMu_muAt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:59:35.120407+00:00
-- url     : https://prove2.me/submissions/985aa7cf-3410-4e89-981f-9112794f10a2

import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp
variable {D : D7} (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup)
variable {Tw u μ}
theorem solution (w : D.what₂.places.Pl) (j : ℕ) : KLxMu Tw u (D.what₂.muAt w) j = KLx Tw u w j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
