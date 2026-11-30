-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittakerC.continuous_kC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:40:13.25344+00:00
-- url     : https://prove2.me/submissions/745ae6ac-fa94-40bb-9e13-bf1a0d4463cd

import Mathlib
import Definitions.hex_a2.hex_9e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker
import Definitions.hex_b5.hex_da.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawa
import Definitions.hex_ec.hex_09.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_ExpEqOfHasDerivAt
import Theorems.hex_66.hex_cb.Thm_GroundTheory_Automorphic_ArchWhittakerC_coe_kC_inv
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open Matrix NormedSpace Complex MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace GroundTheory.Automorphic.ArchWhittakerC
theorem _root_.solution : Continuous kC := by
  have hval : Continuous fun k : U2 => ((kC k : GL (Fin 2) ℂ)) := by
    refine Units.continuous_iff.2 ⟨continuous_subtype_val, ?_⟩
    have e : (fun k : U2 => ((((kC k : GL2C) : GL (Fin 2) ℂ)⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) =
        fun k : U2 => star (k : Matrix (Fin 2) (Fin 2) ℂ) := by
      funext k; exact coe_kC_inv k
    rw [e]
    exact continuous_star.comp continuous_subtype_val
  exact continuous_induced_rng.2 hval
end GroundTheory.Automorphic.ArchWhittakerC
