-- Prove2me | solution 2 for GlobalTheory.BSP.FlatDisc.natCast_l_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:58:34.282142+00:00
-- url     : https://prove2.me/submissions/d88fe862-2899-4467-b6f7-5b6a9c3b032c

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFlatRadiusIdealFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.FlatDisc
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}
namespace GlobalTheory.BSP.FlatDisc
theorem _root_.solution : ((l : ℕ) : Per.OC l) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
end GlobalTheory.BSP.FlatDisc
