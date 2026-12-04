-- Prove2me | solution 1 for GlobalTheory.BSP.HeightSInt.reduction_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:02:47.824582+00:00
-- url     : https://prove2.me/submissions/63bb0768-2dfc-42bd-b425-3902298432f6

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFlatRadiusIdealFacts
import Definitions.hex_bb.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralWittElementOfEvaluation
import Theorems.hex_5b.hex_b4.Thm_GlobalTheory_BSP_HeightSInt_dec
import Theorems.hex_b3.hex_8b.Thm_GlobalTheory_BSP_HeightSInt_reduction_X_eq_flat
import Theorems.hex_2b.hex_2b.Thm_GlobalTheory_BSP_HeightSInt_reduction_l_mul_eq_zero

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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.HeightSInt
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}
variable (bk : BK K)
namespace GlobalTheory.BSP.HeightSInt
theorem _root_.solution (s : bk.S) : (∃ s', s = (l : bk.S) * s') ∨ ∃ (j : ℕ) (t : bk.S), IsUnit (e0 bk t) ∧
    ∃ s' : bk.S, s = X ^ j * t + (l : bk.S) * s' ∧ e0 bk s = bk.flat ^ j * e0 bk t := by
  rcases dec s with h | ⟨j, t, s', ht, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨j, t, ht.map _, s', h, ?_⟩
    rw [h, map_add, reduction_l_mul_eq_zero, add_zero, map_mul, map_pow, reduction_X_eq_flat]
end GlobalTheory.BSP.HeightSInt
