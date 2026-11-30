-- Prove2me | solution 1 for amplifier_relation_at_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:04:24.414824+00:00
-- url     : https://prove2.me/submissions/3c0ee43b-0954-4d67-8b9b-401c4fc7b819

import Definitions.hex_11.hex_fd.Def_Formalism_PeriodIntegrals_AmpRoot
import Definitions.hex_a4.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_NegOnePowMulSelf
import Definitions.hex_23.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRelAtPt
import Theorems.hex_4f.hex_8f.Thm_PI_AmpRelAtPt_ell_eq
import Theorems.hex_ff.hex_8f.Thm_P2M_PI_AmpRootCommon_pt__invol_817c08619e32
import Theorems.hex_bc.hex_72.Thm_P2M_PI_AmpRootCommon_pt__ne_1da47916dca9
import Theorems.hex_66.hex_9c.Thm_PI_AmpRootCommon_flagMat_diag
import Theorems.hex_ba.hex_93.Thm_PI_AmpRootCommon_flagMat_upper
import Theorems.hex_5c.hex_32.Thm_PI_AmpRootCommon_flag_rel
import Theorems.hex_c9.hex_ca.Thm_PI_AmpRootCommon_pt_adj
import Theorems.hex_f2.hex_6a.Thm_PI_AmpRootCommon_sum_super
import Theorems.hex_7f.hex_2d.Thm_PI_AmpRootCommon_zhat_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRelAtPt
theorem _root_.solution : PI.AmpRoot.RelAtPt := by
  intro k r L p g₀ hc hP hG a ha
  have key := sum_super (ptσ_invol p) (zhat_pt hP.2) (ptζ_ne p) (pt_adj p)
    (flagMat_upper ha.1) (flagMat_diag ha.1) (flagMat_upper ha.2) (flagMat_diag ha.2)
    (flag_rel L.hz.1 L.hz'.1 hP.1 ha)
  have hre : ∀ X : ℂ, (L.c * star X).re = (L.c * X).re := by
    intro X
    calc (L.c * star X).re = (star L.c * star X).re := by rw [hc]
      _ = (star (L.c * X)).re := by rw [star_mul']
      _ = (L.c * X).re := by rw [Complex.star_def, Complex.conj_re]
  unfold psi
  rw [ell_eq L.z a, ell_eq L.z' (g₀⁻¹ * a * g₀), key, hre]
