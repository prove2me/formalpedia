-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.one_nmem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:18:13.294091+00:00
-- url     : https://prove2.me/submissions/38e3859f-7324-439a-a8b3-ae5a09384c99

import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUAllOfParts
import Definitions.hex_bb.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnkLkLocP
import Definitions.hex_54.hex_66.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_DUPt0FOfVals
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
theorem _root_.solution (T : Forms0 D u) {v : (D.mem u).A.vT} : (1 : 𝓞 D.host.E) ∉ T.atT.Pv v := fun h => (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).2 h)
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
