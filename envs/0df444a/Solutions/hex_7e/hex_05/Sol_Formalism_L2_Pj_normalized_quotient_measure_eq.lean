-- Prove2me | solution 1 for Formalism.L2.Pj.normalized_quotient_measure_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:19:35.032897+00:00
-- url     : https://prove2.me/submissions/ccdf1301-6ef1-4141-8583-83bea2d29fda

import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Theorems.hex_9f.hex_07.Thm_Formalism_L2_Pj_muQ_univ_eq_vol
import Theorems.hex_c7.hex_fe.Thm_Formalism_L2_Pj_finVol_of_volTie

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
    muQ1 V = (ENNReal.ofReal (D.vol V))⁻¹ • muQ V := by
  have hf : muQ V Set.univ ≠ 0 ∧ muQ V Set.univ ≠ ⊤ := finVol_of_volTie h V hs
  unfold muQ1
  rw [if_pos hf, muQ_univ_eq_vol h V hs]
end Formalism.L2.Pj
