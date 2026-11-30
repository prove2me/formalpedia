-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.isWhit_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:33:19.948492+00:00
-- url     : https://prove2.me/submissions/6fe2609b-3ac0-4df3-a8ff-bc9a8ce416be

import Mathlib
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Definitions.hex_ca.hex_38.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Uniqueness
import Theorems.hex_d4.hex_11.Thm_GroundTheory_Automorphic_ArchWhittaker_isSm_map
import Theorems.hex_d0.hex_57.Thm_GroundTheory_Automorphic_ArchWhittaker_lT_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {ψ : ℝ → ℂ} {l : hGL2.SmoothFrechet (πσ σ) →L[ℂ] ℂ}
    (hl : l ∈ whitSpace σ ψ) : IsWhit σ ψ (toLin l) := by
  intro x w hw
  rw [lT_of hw, lT_of (isSm_map σ hw _)]
  exact hl x ⟨w, hw⟩
end GroundTheory.Automorphic.ArchWhittaker
