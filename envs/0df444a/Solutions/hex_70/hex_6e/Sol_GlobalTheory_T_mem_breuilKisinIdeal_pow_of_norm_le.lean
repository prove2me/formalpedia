-- Prove2me | solution 1 for GlobalTheory.T.mem_breuilKisinIdeal_pow_of_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:42:23.426182+00:00
-- url     : https://prove2.me/submissions/65a5c21f-d3f6-461c-a257-32adaed72fc3

import Mathlib
import Definitions.hex_d5.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBreuilKisinIdealPowOfNormLe
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBreuilKisinIdealPowOfNormLeStatement
import Theorems.hex_4e.hex_c3.Thm_GlobalTheory_BSP_mem_J_pow_of_norm_le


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (A : Type) [CommRing A] (s : bk.S →+* A), (∀ x : A, (l : A) * x = 0 → x = 0) → (∀ (m : ℕ) (x y : A), (l : A) * x = s X ^ m * y → s X ^ m ∣ x) → ∀ (ρ : ℝ≥0), 0 < ρ → ρ < 1 → ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ x : A, ‖toDisc l (s X) ρ x‖ ≤ r → x ∈ (bk.J ^ n).map s := by
  first | exact @GlobalTheory.BSP.mem_J_pow_of_norm_le | exact GlobalTheory.BSP.mem_J_pow_of_norm_le | (intros; apply GlobalTheory.BSP.mem_J_pow_of_norm_le <;> assumption)
end _root_.GlobalTheory.T
