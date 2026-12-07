-- Prove2me | solution 1 for GlobalTheory.T.coeff_coeff_pow_eq_of_coeff_coeff_eq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:30:01.341458+00:00
-- url     : https://prove2.me/submissions/9384d8e3-cbc1-4808-95c3-847d4b3d05ff

import Mathlib
import Definitions.hex_6b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffCoeffPowEqOfBox
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_c6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffCoeffPowEqOfBoxStatement
import Theorems.hex_3c.hex_1f.Thm_GlobalTheory_coeff_coeff_pow_eq_of_box


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (m i n : ℕ) (G H : R⟦X⟧⟦X⟧), (∀ i' ≤ i, ∀ n' ≤ n, coeff n' (coeff i' G) = coeff n' (coeff i' H)) → coeff n (coeff i (G ^ m)) = coeff n (coeff i (H ^ m)) := by
  first | exact @GlobalTheory.coeff_coeff_pow_eq_of_box | exact GlobalTheory.coeff_coeff_pow_eq_of_box | (intros; apply GlobalTheory.coeff_coeff_pow_eq_of_box <;> assumption)
end _root_.GlobalTheory.T
