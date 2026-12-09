-- Prove2me | solution 1 for GlobalTheory.RankHostFacts.two_le_r_and_fdeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T20:41:40.034794+00:00
-- url     : https://prove2.me/submissions/ad38777c-39b3-4192-9c1a-962259779ba9

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_69.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLeHermitianRankAndHostDegreeEq
import Theorems.hex_9d.hex_1e.Thm_Formalism_L2_Pj_hostSize_finrank
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
open GlobalTheory GlobalTheory.RankHostFacts
namespace GlobalTheory.RankHostFacts
theorem _root_.solution (D : D7) : 2 ≤ D.R.r ∧ ReciprocityTheory.ChartRestriction.G.FD.fdeg D.host.E = D.R.f := by
  refine ⟨Formalism.L2.Geo.two_le_r D, ?_⟩
  unfold ReciprocityTheory.ChartRestriction.G.FD.fdeg
  rw [Formalism.L2.Pj.hostSize_finrank D]
  omega
end GlobalTheory.RankHostFacts
