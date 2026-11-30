-- Prove2me | solution 1 for Formalism.L2.Th1.F2.koszul_homology_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:32:28.818663+00:00
-- url     : https://prove2.me/submissions/bfc0be37-0a42-479e-8180-f010e734395a

import Definitions.hex_2b.hex_b8.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_ExistsTwoTorsionOffKernels
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Theorems.hex_54.hex_62.Thm_Formalism_L2_Th1_F2_area_eq_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
namespace Formalism.L2.Th1.F2
theorem _root_.solution (L : PeriodPair) (z w : ℂ) : H1 L.lattice.toAddSubgroup z w = F.herm L z w := by
  unfold H1 F.herm
  rw [area_eq_holds L]
end Formalism.L2.Th1.F2
