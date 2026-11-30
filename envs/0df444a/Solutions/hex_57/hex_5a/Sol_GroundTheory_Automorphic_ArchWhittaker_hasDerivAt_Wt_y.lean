-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.hasDerivAt_Wt_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:21.098351+00:00
-- url     : https://prove2.me/submissions/cc2d1f34-8d14-4dd4-9713-e704d5c524e1

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Theorems.hex_98.hex_4a.Thm_GroundTheory_Automorphic_ArchWhittaker_hasDerivAt_Wt
import Theorems.hex_c6.hex_c6.Thm_GroundTheory_Automorphic_ArchWhittaker_hasDerivAt_comp_log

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
variable {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
  (hl : hGL2.IsSmoothContinuous (πσ σ) l) {ψ : ℝ → ℂ} {θ : ℝ} (hψ : HasDerivAt ψ (I * θ) 0)
  (hW : ∀ (x : ℝ) (w : H), IsSm σ w → lT σ l (σ (nMat x) w) = ψ x * lT σ l w)
include hl hψ hW
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {v : H} (hv : IsSm σ v) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => Wt σ l v (Real.log y / 2))
      (Wt σ l (dπ σ lH v) (Real.log y / 2) / (2 * y)) y :=
  hasDerivAt_comp_log hy (hasDerivAt_Wt hl hv (Real.log y / 2)) rfl
end GroundTheory.Automorphic.ArchWhittaker
