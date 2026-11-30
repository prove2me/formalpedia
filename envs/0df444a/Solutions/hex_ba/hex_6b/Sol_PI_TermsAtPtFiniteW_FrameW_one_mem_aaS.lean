-- Prove2me | solution 1 for PI.TermsAtPtFiniteW.FrameW.one_mem_aaS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:38:51.07677+00:00
-- url     : https://prove2.me/submissions/21737e4d-3330-44c5-ae6b-fb01476c6076

import Mathlib
import Definitions.hex_11.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FrameL
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_94.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FrameOp
import Theorems.hex_f2.hex_e0.Thm_PI_TermsAtPtFiniteW_FrameW_aaS_eq
import Theorems.hex_0e.hex_d0.Thm_PI_SRW_ddS_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW PI.TermsAtPtFiniteW.FrameW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.TermsAtPtFiniteW.HeisW
  PI.TermsAtPtFiniteW.LeviW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.TermsAtPtFiniteW.FrameW
theorem _root_.solution (D : D7) (a : Fin D.R.rS) : (1 : D.host.E) ∈ Formalism.L2.SG.Saturated.aaS D a := by
  rw [aaS_eq, FractionalIdeal.mem_inv_iff (pow_ne_zero _ (PI.SRW.ddS_ne D))]
  intro y hy
  rw [one_mul]
  have : ddS D ^ (D.R.rS - a.1) ≤ 1 := by
    unfold ddS
    rw [← FractionalIdeal.coeIdeal_pow]
    exact FractionalIdeal.coeIdeal_le_one
  exact this hy
end PI.TermsAtPtFiniteW.FrameW
