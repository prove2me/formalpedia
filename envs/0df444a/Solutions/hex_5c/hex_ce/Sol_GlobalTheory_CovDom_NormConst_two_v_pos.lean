-- Prove2me | solution 1 for GlobalTheory.CovDom.NormConst.two_v_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:08:45.915115+00:00
-- url     : https://prove2.me/submissions/52011003-eb94-4c5f-a2d4-a19e523129ce

import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_cf.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FundamentalDomainNormalisingConstants
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovDom GlobalTheory.CovDom.NormConst
namespace GlobalTheory.CovDom.NormConst
theorem _root_.solution (D : D7) : 0 < 2 * D.host.v := by
  show 0 < 2 * (D.host.rdE / 2)
  unfold Formalism.BasicNotions.Host.rdE
  have h0 : (0:ℝ) < |(NumberField.discr D.host.E : ℝ)| :=
    abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero D.host.E)
  have := Real.rpow_pos_of_pos h0 (1 / (Module.finrank ℚ D.host.E : ℝ))
  linarith
end GlobalTheory.CovDom.NormConst
