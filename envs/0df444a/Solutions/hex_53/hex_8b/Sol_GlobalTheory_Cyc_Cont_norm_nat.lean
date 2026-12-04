-- Prove2me | solution 1 for GlobalTheory.Cyc.Cont.norm_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:07:31.119106+00:00
-- url     : https://prove2.me/submissions/f959b89d-87bb-4f19-b5a5-a63927f34576

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
import Theorems.hex_79.hex_1b.Thm_GlobalTheory_Cyc_InvBasis_norm_algebraMap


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
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Cont
variable (l : ℕ) [hl : Fact l.Prime]
variable (LL : FinExt l)
namespace GlobalTheory.Cyc.Cont
theorem _root_.solution (k : ℕ) : ‖(k : ↥LL.1)‖ = ‖(k : ℤ_[l])‖ := by
  rw [← InvBasis.norm_algebraMap l LL, map_natCast]
end GlobalTheory.Cyc.Cont
