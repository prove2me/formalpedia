-- Prove2me | solution 1 for Formalism.L2.KerInert.MMConj.extC_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:29:30.137855+00:00
-- url     : https://prove2.me/submissions/30de1ab8-9c90-4901-bb13-2c8e208caea4

import Definitions.hex_8c.hex_17.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMIsom
import Definitions.hex_ff.hex_b8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMConj
import Theorems.hex_a7.hex_d7.Thm_Formalism_L2_KerInert_MMConj_extC_coe
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
open Formalism.L2.KerInert.MMConj
namespace Formalism.L2.KerInert.MMConj
theorem _root_.solution {p : ℕ} [Fact p.Prime] (τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (y : ℂ_[p]) :
    ‖extC τ y‖ = ‖y‖ := by
  refine UniformSpace.Completion.induction_on y ?_ ?_
  · exact isClosed_eq (continuous_norm.comp UniformSpace.Completion.continuous_map) continuous_norm
  · intro a
    rw [extC_coe, PadicComplex.norm_extends, PadicComplex.norm_extends, aut_norm]
end Formalism.L2.KerInert.MMConj
