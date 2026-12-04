-- Prove2me | solution 1 for GlobalTheory.Cyc.InvBasis.norm_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:52:30.099919+00:00
-- url     : https://prove2.me/submissions/83a28aaa-7c33-49c7-b457-225379f865df

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.InvBasis
namespace GlobalTheory.Cyc.InvBasis
theorem _root_.solution (l : ℕ) [Fact l.Prime] (LL : FinExt l) (x : ℤ_[l]) :
    ‖algebraMap ℤ_[l] ↥LL.1 x‖ = ‖x‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] ↥LL.1]
  exact PadicAlgCl.norm_extends l (x : ℚ_[l])
end GlobalTheory.Cyc.InvBasis
