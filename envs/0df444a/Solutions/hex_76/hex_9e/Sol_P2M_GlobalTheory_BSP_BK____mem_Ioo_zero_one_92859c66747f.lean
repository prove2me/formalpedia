-- Prove2me | solution 1 for P2M_GlobalTheory_BSP_BK____mem_Ioo_zero_one_92859c66747f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:04:25.85948+00:00
-- url     : https://prove2.me/submissions/cd548af5-1ae8-4824-bd9b-932193459b6f

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisinStatement
import Definitions.hex_11.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscCoefficientsTopologicallyFreeStatement
import Definitions.hex_1e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMemSpanCoeffPeriodPowStatement
import Definitions.hex_2c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineDiscPeriodModuleIsClosedLAdic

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
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.BSP
namespace GlobalTheory.BSP
namespace BK
theorem _root_.solution {l : ℕ} [hl : Fact l.Prime] {K : FinExt l} (bk : BK K) : 0 < bk.ρ₀ ∧ bk.ρ₀ < 1 := by
  refine ⟨NNReal.rpow_pos (by exact_mod_cast hl.out.pos), ?_⟩
  apply NNReal.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast hl.out.one_lt
  · have : (0 : ℝ) < bk.Ep.natDegree := by exact_mod_cast bk.deg_pos
    rw [neg_lt_zero]; positivity
end BK
end GlobalTheory.BSP
