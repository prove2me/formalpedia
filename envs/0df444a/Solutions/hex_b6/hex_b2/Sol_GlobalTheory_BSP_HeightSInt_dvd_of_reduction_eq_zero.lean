-- Prove2me | solution 1 for GlobalTheory.BSP.HeightSInt.dvd_of_reduction_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:40.693193+00:00
-- url     : https://prove2.me/submissions/8025c42a-0a46-48c2-a485-0f7007237973

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFlatRadiusIdealFacts
import Definitions.hex_bb.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralWittElementOfEvaluation
import Theorems.hex_9f.hex_ff.Thm_GlobalTheory_BSP_HeightSInt_reduction_decomposition
import Theorems.hex_4d.hex_2a.Thm_GlobalTheory_BKReal_PiSys_flat_ne_zero
import Theorems.hex_94.hex_b5.Thm_GlobalTheory_BSP_FlatDisc_flat_ne_zero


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
theorem _root_.solution {s : bk.S} (h : e0 bk s = 0) : ∃ s', s = (l : bk.S) * s' := by
  rcases reduction_decomposition bk s with h' | ⟨j, t, ht, s', -, he⟩
  · exact h'
  · rw [he] at h
    exact absurd h (mul_ne_zero (pow_ne_zero _ (FlatDisc.flat_ne_zero bk)) ht.ne_zero)
end GlobalTheory.BSP.HeightSInt
