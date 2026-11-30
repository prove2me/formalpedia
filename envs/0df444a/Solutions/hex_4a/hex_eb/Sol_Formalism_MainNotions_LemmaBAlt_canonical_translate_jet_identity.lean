-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.canonical_translate_jet_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:16:31.107571+00:00
-- url     : https://prove2.me/submissions/f8f740bd-5bb5-4cb3-9711-d311221dcf38

import Definitions.hex_94.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_WedgeSplitTan
import Definitions.hex_15.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnMultidegree
import Definitions.hex_15.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LatticeCountingFormula
import Definitions.hex_5b.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_CanonicalTranslateJetIdentity
import Theorems.hex_b2.hex_df.Thm_Formalism_MainNotions_LemmaBAlt_SgVanish_of
import Theorems.hex_9f.hex_62.Thm_Formalism_MainNotions_LemmaBAlt_colOK_of_path
import Theorems.hex_4d.hex_a1.Thm_Formalism_MainNotions_LemmaBAlt_column_kernel_components_integral
import Theorems.hex_cf.hex_99.Thm_Formalism_MainNotions_LemmaBAlt_column_order_le_two_power
import Theorems.hex_d3.hex_8a.Thm_Formalism_MainNotions_LemmaBAlt_frobCong
import Theorems.hex_2e.hex_ff.Thm_Formalism_MainNotions_LemmaBAlt_lifted_column_congruence
import Theorems.hex_85.hex_64.Thm_Formalism_MainNotions_LemmaBAlt_lifted_column_multidegree
import Theorems.hex_ee.hex_bf.Thm_Formalism_MainNotions_LemmaBAlt_lifted_column_order
import Theorems.hex_83.hex_bf.Thm_Formalism_MainNotions_LemmaBAlt_plTanCol_eq_SgW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) : CanonicalTranslateJetIdentity D := by
  intro p f _ O _ _ _ _ S hp5 hf hsq N r K _ _ _ LL B z hK hmono hz P g hg c hpos J
  have H : ColOK LL P.mu c := colOK_of_path LL B hK P c
  refine ⟨column_kernel_components_integral p f LL g hg z P.mu c J, fun m hm i hi => lifted_column_multidegree p f LL g z P.mu c hmono hz J m hm i hi,
    fun g' hg' => lifted_column_order p f (frobCong p f hf) S hsq LL g g' hg hg' z P.mu c H hmono hz hpos J, ?_,
    column_order_le_two_power p (by omega) LL.pos z hmono hz P.mu c hpos⟩
  exact lifted_column_congruence p f S LL g hg z P.mu c hmono hz hpos (SgVanish_of LL P.mu c H)
    (fun J => plTanCol_eq_SgW O LL P.mu c H P.dom J) J
end Formalism.MainNotions.LemmaBAlt
