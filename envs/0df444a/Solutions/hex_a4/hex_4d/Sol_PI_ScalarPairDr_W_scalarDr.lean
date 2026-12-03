-- Prove2me | solution 1 for PI.ScalarPairDr.W.scalarDr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:29:42.40921+00:00
-- url     : https://prove2.me/submissions/adb3b18a-820c-4ab1-8127-eecdea4e6c42

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_MemThPairs
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_b8.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_ExistsNeZeroMem
import Theorems.hex_90.hex_d6.Thm_PI_ScalarPairDr_W_X_le_spanE_XS
import Theorems.hex_53.hex_6e.Thm_PI_ScalarPairDr_W_Tu_ne_zero
import Theorems.hex_ef.hex_88.Thm_PI_ScalarPairDr_W_core
import Theorems.hex_92.hex_77.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_finrank_hS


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
open PI PI.ScalarPairDr PI.ScalarPairDr.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.ScalarPairDr.W
theorem _root_.solution (D : D7) (u u' : D.what₂.Word) : PI.ScalarPairDr.ScalarDr D u u' := by
  intro F0 what₂ hrows Λ hΛ x y hGx hGy β _hpair hs hsc
  have hrow := hrows.1 Λ hΛ
  have hXF : Xsp (lf D F0) ≤ spanE (VS D) (XLam Λ (lf D F0)) := by
    rw [hrow.2.2]
    exact X_le_spanE_XS D F0
  have hXx : Xsp x.1 ≤ spanE (VS D) (XLam Λ x.1) := by
    rw [x.2.2.2.2]
    exact X_le_spanE_XS D x.1.fl
  have hXy : Xsp y.1 ≤ spanE (VS D) (XLam Λ y.1) := by
    rw [y.2.2.2.2]
    exact X_le_spanE_XS D y.1.fl
  exact core Λ D.R.k (lf D F0) x.1 y.1 β rfl x.2.1.2 y.2.1.2 hXF hXx hXy
    (PI.UnitaryGroupMassFormula.BetaLUniq.finrank_hS D) (Tu_ne_zero D u) hGx hGy hs hsc
end PI.ScalarPairDr.W
