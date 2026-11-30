-- Prove2me | solution 1 for Formalism.L2.Pj.probability_measure_eq_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:47:44.45474+00:00
-- url     : https://prove2.me/submissions/197b4758-7b5a-4281-acb3-61b05d1c8831

import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Theorems.hex_7e.hex_05.Thm_Formalism_L2_Pj_normalized_quotient_measure_eq
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory Formalism.L2.Theta
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.L2 Formalism.L2.Pj
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution (h : VolTieG D) (V : HSp D) (hs : V.SigOK) :
    muQ1 V = (ENNReal.ofReal (D.vol V))⁻¹ • (((volPair V).1.restrict (volPair V).2).map (autMk V)) := by
  rw [normalized_quotient_measure_eq h V hs]
  rfl
end Formalism.L2.Pj
