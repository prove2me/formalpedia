-- Prove2me | solution 1 for GlobalTheory.T.isSymmetricFormalGroupCocycle_iff_mem_cocycles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T03:33:57.695563+00:00
-- url     : https://prove2.me/submissions/21fa19bd-f984-48c4-8268-24a188bf036a

import Mathlib
import Definitions.hex_96.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricFormalGroupCocycleIffMemCocycles
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_75.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricFormalGroupCocycleIffMemCocyclesStatement
import Theorems.hex_07.hex_22.Thm_GlobalTheory_Katz_isCoc_iff_mem_cocycles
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
theorem _root_.solution : ∀ (p : ℕ) (k : Type) [CommRing k] (d : ℕ) (G : PDivGroup p k) (c : Chart G d), ∀ (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k), c.IsLawOf μ → ∀ s, IsCoc μ s ↔ (fun n => c.ev₂ n s) ∈ G.cocycles := by
  first | exact @GlobalTheory.Katz.isCoc_iff_mem_cocycles | exact GlobalTheory.Katz.isCoc_iff_mem_cocycles | (intros; apply GlobalTheory.Katz.isCoc_iff_mem_cocycles <;> assumption)
end _root_.GlobalTheory.T
