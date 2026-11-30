-- Prove2me | solution 1 for Formalism.MainNotions.Ext.phDualW_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:19:31.975712+00:00
-- url     : https://prove2.me/submissions/06021b2d-0ea5-4de9-a571-4233ad38548c

import Definitions.hex_5c.hex_d2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CoefWfPhAt
import Definitions.hex_9b.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TestVectorMemSchwartzBruhat
import Definitions.hex_b2.hex_09.Def_Formalism_SharpRestriction_GlobalSchurBounds_StatementTranslationInvariantSeventh
import Definitions.hex_ec.hex_96.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CoefWfZero
import Theorems.hex_f0.hex_7b.Thm_Formalism_MainNotions_Ext_coefWf_sum
import Theorems.hex_5f.hex_ce.Thm_Formalism_MainNotions_Ext_coefWf_be
import Theorems.hex_05.hex_86.Thm_Formalism_MainNotions_Ext_coefWf_phAt
import Theorems.hex_08.hex_e5.Thm_Formalism_MainNotions_Ext_ptW_X
import Theorems.hex_8d.hex_bd.Thm_Formalism_MainNotions_Ext_simeqW_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3r7
namespace Formalism.MainNotions.Ext
theorem _root_.solution (HA : AddPtW) (HL : LinPtW) (D : D7) : StatementPhaseDualWitt D := by
  intro hph _ ha he hd p _ cc δ g hA h5 hI hW κ ι _ _ b b' hb hb' hdu
  have hOk := hA.2.2.2.2
  have hP : CoefWf g.ph := hph p cc δ g hA h5 hI hW
  have hF := (ha p cc δ g hA).2 hW
  have hmem : ∀ (e : ι ⊕ ι) (k : κ), Sum.elim b b' e k ∈ OKp D g.lam := by
    rintro (e | e) k
    · exact hb e k
    · exact hb' e k
  have h1 : CoefWf (g.PhOn (Sum.elim b b')) :=
    coefWf_sum _ _ fun k _ => coefWf_phAt g hP
      (HL p g hOk hF _ _ (fun e => he p cc δ g hA h5 hI hW _ (hmem e k)) _ _ fun e => ptW_X e)
  have h2 : CoefWf (g.beSum ι) :=
    coefWf_sum _ _ fun e _ => coefWf_be HA g hOk hF hP (ptW_X _) (ptW_X _)
  exact ⟨h1, simeqW_of h1 h2 (hd p cc δ g hA (by omega) κ ι b b' hb hb' hdu)⟩
end Formalism.MainNotions.Ext
