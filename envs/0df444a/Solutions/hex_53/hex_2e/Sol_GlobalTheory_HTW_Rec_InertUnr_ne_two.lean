-- Prove2me | solution 1 for GlobalTheory.HTW.Rec.InertUnr.ne_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:46:41.175303+00:00
-- url     : https://prove2.me/submissions/15e8ba0a-72b5-4f5a-a5c1-7007a41e7196

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Theorems.hex_db.hex_74.Thm_GlobalTheory_HTW_Rec_inertUnr_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N
namespace GlobalTheory.HTW.Rec
namespace InertUnr
theorem _root_.solution {D : D7} {p : ℕ} (h : InertUnr D p) : p ≠ 2 := ((inertUnr_iff D p).1 h).1
end InertUnr
end GlobalTheory.HTW.Rec
