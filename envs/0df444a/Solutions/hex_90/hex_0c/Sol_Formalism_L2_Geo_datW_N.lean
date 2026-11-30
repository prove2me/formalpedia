-- Prove2me | solution 1 for Formalism.L2.Geo.datW_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:35:43.96822+00:00
-- url     : https://prove2.me/submissions/2d4bc7b1-5206-48c5-b168-85003c1fba0a

import Mathlib
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions MvPolynomial NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Geo
namespace Formalism.L2.Geo
theorem _root_.solution (D : D7) {Lev : Type} (κ : Lev) (j : ℕ) : (datW D κ j).N = D.R.r := by
  letI := D.host.cmStar
  exact D.sp.W_rank _ (one_le_jcl D j) (jcl_le D j)
end Formalism.L2.Geo
