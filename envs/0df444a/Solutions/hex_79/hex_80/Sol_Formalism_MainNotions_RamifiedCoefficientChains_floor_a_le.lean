-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.floor_a_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:11:19.1492+00:00
-- url     : https://prove2.me/submissions/3938c8c3-b4dd-4127-8b18-fb92b42db0a8

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Theorems.hex_db.hex_a5.Thm_Formalism_MainNotions_RamifiedCoefficientChains_aR_nonneg
import Theorems.hex_5f.hex_f8.Thm_Formalism_KernelCokernelLengths_RowDegreeJointLemmas_aR_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.RamifiedCoefficientChains
theorem _root_.solution (l H η bi : ℕ) (hl : 2 ≤ l) (h : 2 * aR l H + (η : ℝ) + 1 ≤ (bi : ℝ)) :
    2 * ⌊aR l H⌋₊ + η + 1 ≤ bi := by
  have h1 : ((⌊aR l H⌋₊ : ℕ) : ℝ) ≤ aR l H := Nat.floor_le (aR_nonneg l H hl)
  have h2 : ((2 * ⌊aR l H⌋₊ + η + 1 : ℕ) : ℝ) ≤ (bi : ℝ) := by push_cast; linarith
  exact_mod_cast h2
end Formalism.MainNotions.RamifiedCoefficientChains
