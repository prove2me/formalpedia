-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.WA.wac_dS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:47:21.280869+00:00
-- url     : https://prove2.me/submissions/6b9fc634-d3cc-4789-87a9-c586e03fbb73

import Mathlib
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
import Theorems.hex_84.hex_60.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_incl_base
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_41.Thm_Formalism_UG_P_levelaf_int_mem_v


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.MainNotions.Gaps.CC.WA
theorem _root_.solution (r : 𝓞 F) :
    inclE (F := F) (E := E) (v.adicCompletion F) (algebraMap F E (r : F)) ∈
      tensInt (F := F) (v.adicCompletion F) (intOE E) (v.adicCompletionIntegers F).toSubring := by
  rw [wac_incl_base]
  refine Subring.subset_closure (Or.inr ⟨⟨_, ?_⟩, rfl⟩)
  have := levelaf_int_mem_v v r
  rwa [IsScalarTower.algebraMap_apply (𝓞 F) F (v.adicCompletion F)] at this
end Formalism.MainNotions.Gaps.CC.WA
