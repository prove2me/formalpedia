-- Prove2me | solution 1 for Formalism.L2.Pj.muQ_univ_eq_vol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:56:19.01669+00:00
-- url     : https://prove2.me/submissions/23b1fd0a-ee73-4c9c-951f-f1e278cbe3ff

import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Theorems.hex_02.hex_4b.Thm_Formalism_L2_Pj_volPair_isVolPair
import Theorems.hex_c1.hex_a6.Thm_Formalism_L2_Pj_isVolPair_of_volTie
import Theorems.hex_24.hex_97.Thm_Formalism_L2_Pj_mass_eq_of_isVolPair
import Theorems.hex_c5.hex_fd.Thm_Formalism_L2_Pj_muQ_univ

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
    muQ V Set.univ = ENNReal.ofReal (D.vol V) := by
  rw [muQ_univ]
  exact mass_eq_of_isVolPair h V hs (volPair_isVolPair V (isVolPair_of_volTie h V hs))
end Formalism.L2.Pj
