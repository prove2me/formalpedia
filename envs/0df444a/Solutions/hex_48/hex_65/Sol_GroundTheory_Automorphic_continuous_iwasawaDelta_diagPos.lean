-- Prove2me | solution 1 for GroundTheory.Automorphic.continuous_iwasawaDelta_diagPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:39:52.272858+00:00
-- url     : https://prove2.me/submissions/b4469af2-76ab-4f9e-93ee-55836bb72748

import Mathlib
import Definitions.hex_43.hex_55.Def_GroundTheory_AutomorphicForms_RealGroups
import Definitions.hex_56.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StrictlyUpperRank
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Theorems.hex_ac.hex_5d.Thm_GroundTheory_Automorphic_iwasawaDelta_diagPosOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set
open scoped ComplexOrder NNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
namespace GroundTheory.Automorphic
theorem _root_.solution :
    Continuous (fun a : diagPosSubgroup n 𝕜 => iwasawaDelta (a : GL n 𝕜)) := by
  have e : (fun a : diagPosSubgroup n 𝕜 => iwasawaDelta (a : GL n 𝕜)) =
      (fun a : PosDiag n => iwasawaDelta (diagPosOf a : GL n 𝕜)) ∘ diagPosHomeomorph.symm := by
    funext a
    conv_lhs => rw [← diagPosHomeomorph.apply_symm_apply a]
    rfl
  rw [e]
  refine Continuous.comp ?_ diagPosHomeomorph.symm.continuous
  refine continuous_induced_rng.2 ?_
  show Continuous fun a : PosDiag n => (iwasawaDelta (diagPosOf a : GL n 𝕜) : ℝ)
  simp_rw [iwasawaDelta_diagPosOf]
  refine continuous_finset_prod _ fun p _ => (Continuous.div ?_ ?_ fun a => (a.2 _).ne').pow _
  · exact (continuous_apply _).comp continuous_subtype_val
  · exact (continuous_apply _).comp continuous_subtype_val
end GroundTheory.Automorphic
