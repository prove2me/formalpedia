-- Prove2me | solution 1 for Formalism.L2.Pj.invC_of_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:57:14.723598+00:00
-- url     : https://prove2.me/submissions/177b4f35-117e-4f07-a9da-c80a119a4c13

import Definitions.hex_2f.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_InvProofs
import Definitions.hex_97.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatumOfRecordSignature
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Theorems.hex_f4.hex_16.Thm_Formalism_L2_Pj_parTrC_of
import Theorems.hex_1e.hex_04.Thm_Formalism_L2_Pj_invC_of
import Theorems.hex_a0.hex_21.Thm_Formalism_L2_Pj_cxIndep_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution (hm : ModTr D) (hR : RdUIndep D) (hL : L2Independence D) : INVC D :=
  invC_of (parTrC_of hm) (cxIndep_of hR hL)
end Formalism.L2.Pj
