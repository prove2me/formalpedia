-- Prove2me | solution 1 for GlobalTheory.T.existsUnique_powerSeries_of_compatible_system
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T01:39:25.867497+00:00
-- url     : https://prove2.me/submissions/f08190c0-e991-4e51-8237-2e3df9cf15dc

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePowerSeriesOfCompatibleSystem
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_d7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePowerSeriesOfCompatibleSystemStatement
import Theorems.hex_79.hex_82.Thm_GlobalTheory_Katz_existsUnique_evA_eq_of_presents
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [CommRing k] (σ : Type) [Finite σ] (B : ℕ → Type) [∀ n, CommRing (B n)] [∀ n, Algebra k (B n)] (y : ∀ n, σ → B n) (hy : ∀ n i, IsNilpotent (y n i)) (r : ∀ n, B (n + 1) →ₐ[k] B n), (∀ n i, r n (y (n + 1) i) = y n i) → Presents k y hy → ∀ b : ∀ n, B n, (∀ n, r n (b (n + 1)) = b n) → ∃! f : MvPowerSeries σ k, ∀ n, evA k (y n) (hy n) f = b n := by
  first | exact @GlobalTheory.Katz.existsUnique_evA_eq_of_presents | exact GlobalTheory.Katz.existsUnique_evA_eq_of_presents | (intros; apply GlobalTheory.Katz.existsUnique_evA_eq_of_presents <;> assumption)
end _root_.GlobalTheory.T
