-- Prove2me | solution 1 for GlobalTheory.Published.hermitianLocalGlobal_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:36:24.523257+00:00
-- url     : https://prove2.me/submissions/ae3504d4-49d2-487c-809f-fd3377dd2b80

import Mathlib
import Definitions.hex_7f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsCongrIffTraceFormsIsometricCm
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_de.hex_9f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_UnimodUnramUnique
import Definitions.hex_34.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsOrthonormalOfUnimodular
import Theorems.hex_59.hex_73.Thm_GlobalTheory_HermLocal_congr_iff_of_five
import Theorems.hex_30.hex_9d.Thm_GlobalTheory_HermLocal_isotropic_five_of_localField
import Theorems.hex_e7.hex_ce.Thm_GlobalTheory_HermLocal_congr_of_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix TensorProduct ComplexConjugate WithZero
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LocalQuad GlobalTheory.LocalQuad.HermClass
open GlobalTheory GlobalTheory.Published
open GlobalTheory.HermLocal
namespace GlobalTheory.Published
theorem _root_.solution : HermitianLocalGlobal :=
  ⟨fun K _ _ _ _ h2 _ _ _ _ σ hσ _ _ _ hG hG' hd hd' =>
      congr_iff_of_five h2 (isotropic_five_of_localField K h2) σ hσ hG hG' hd hd',
    fun _ _ _ _ _ _ _ hG hG' hd hd' hf hs => congr_of_local hG hG' hd hd' hf hs⟩
end GlobalTheory.Published
