-- Prove2me | solution 1 for GlobalTheory.T.exists_rigidifiedExtension_of_series_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T03:01:18.562432+00:00
-- url     : https://prove2.me/submissions/b74b4ccf-4644-49b3-8a2c-409f4a8015ac

import Mathlib
import Definitions.hex_b8.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedExtensionOfSeriesPair
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_0c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedExtensionOfSeriesPairStatement
import Theorems.hex_e5.hex_97.Thm_GlobalTheory_Katz_exists_rigMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
theorem _root_.solution : ∀ (p : ℕ) (k : Type) [Field k] (d : ℕ) (G : PDivGroup p k) (c : Chart G d), ∃ ρ : MvPowerSeries (Fin d ⊕ Fin d) k × (Fin d → k) →ₗ[k] G.RigExt, (∀ s w (z : G.cocycles) (u : G.omega), (∀ n, z.1 n = c.ev₂ n s) → (∀ n, u.1 n = ∑ i, w i • dUnit k (c.x n i)) → ρ (s, w) = G.rigMk (z, u)) := by
  first | exact @GlobalTheory.Katz.exists_rigMap | exact GlobalTheory.Katz.exists_rigMap | (intros; apply GlobalTheory.Katz.exists_rigMap <;> assumption)
end _root_.GlobalTheory.T
