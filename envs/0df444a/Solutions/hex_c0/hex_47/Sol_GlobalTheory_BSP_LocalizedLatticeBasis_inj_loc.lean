-- Prove2me | solution 1 for GlobalTheory.BSP.LocalizedLatticeBasis.inj_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:26:32.564+00:00
-- url     : https://prove2.me/submissions/dc6c31bb-74e2-45dc-942c-129f0d333e80

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_4d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPrincipalIdealRingWittPowerSeriesAwayPrimeStatement
import Definitions.hex_2f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinEisensteinLatticeBasis
import Theorems.hex_90.hex_aa.Thm_GlobalTheory_BSP_LocalizedLatticeBasis_l_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.LocalizedLatticeBasis
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} (bk : BK K)
namespace GlobalTheory.BSP.LocalizedLatticeBasis
theorem _root_.solution : Function.Injective (algebraMap bk.S (Localization.Away (l : bk.S))) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (l_ne_zero bk))
end GlobalTheory.BSP.LocalizedLatticeBasis
