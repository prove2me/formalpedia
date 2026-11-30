-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_sup_add_rank_inf_8b63ce31379a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:05:50.158556+00:00
-- url     : https://prove2.me/submissions/b54927a3-3c77-4727-8e23-c100ec660480

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.CanonicalFiltration
variable {K : Type} [Field K] [NumberField K] (E : HermitianBundle.{0} K)
namespace GroundTheory.Heights₂.Heights.CanonicalFiltration
theorem _root_.solution (A B : Submodule (𝓞 K) E.carrier) :
    E.rank (A ⊔ B) + E.rank (A ⊓ B) = E.rank A + E.rank B := by
  have h := Submodule.rank_sup_add_rank_inf_eq A B
  unfold HermitianBundle.rank
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank,
    ← Module.finrank_eq_rank] at h
  exact_mod_cast h
end GroundTheory.Heights₂.Heights.CanonicalFiltration
