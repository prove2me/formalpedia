-- Prove2me | solution 1 for Formalism.L2.Th1.F2.theta_zero_exists_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:54:39.649504+00:00
-- url     : https://prove2.me/submissions/54456aaf-e4da-4f0f-96f6-15602eef9f5c

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_e6.hex_38.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_Th0TranslateProduct
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_25.hex_2a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_TwoTorsionOffKernelsExists
import Theorems.hex_48.hex_0f.Thm_Formalism_L2_Th1_F2_two_torsion_off_kernels_exists
import Theorems.hex_5e.hex_34.Thm_Formalism_L2_Th1_F2_theta_zero_witness_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace Formalism.L2.Th1.F2
theorem _root_.solution : ThetaZeroExistence := by
  rintro d Λ hd ⟨L, rfl⟩ hst
  obtain ⟨ω₀, h0, hθ, hθ'⟩ := two_torsion_off_kernels_exists d L
  exact ⟨_, theta_zero_witness_holds d L ω₀ hd hst h0 hθ hθ'⟩
end Formalism.L2.Th1.F2
