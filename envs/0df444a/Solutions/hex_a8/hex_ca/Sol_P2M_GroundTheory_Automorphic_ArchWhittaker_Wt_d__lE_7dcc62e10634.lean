-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_ArchWhittaker_Wt_d__lE_7dcc62e10634
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:10:01.410811+00:00
-- url     : https://prove2.me/submissions/77bc51c3-609d-4df9-9022-bd9f8ef7980e

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Theorems.hex_d4.hex_11.Thm_GroundTheory_Automorphic_ArchWhittaker_isSm_map
import Theorems.hex_ef.hex_d3.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_isSm_d__322bde858a82
import Theorems.hex_90.hex_4b.Thm_GroundTheory_Automorphic_ArchWhittaker_lT_smul
import Theorems.hex_62.hex_f8.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_lT_d__lE_99a0616a5c35
import Theorems.hex_10.hex_2c.Thm_GroundTheory_Automorphic_ArchWhittaker_Ad_aT_lE
import Theorems.hex_0d.hex_be.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivOp_map
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)
variable (l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ)
variable {σ l}
variable (σ l)
variable {σ l}
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution (hl : hGL2.IsSmoothContinuous (πσ σ) l) {ψ : ℝ → ℂ} {β : ℂ}
    (hψ : HasDerivAt ψ β 0)
    (hW : ∀ (x : ℝ) (w : H), IsSm σ w → lT σ l (σ (nMat x) w) = ψ x * lT σ l w)
    {u : H} (hu : IsSm σ u) (t : ℝ) :
    Wt σ l (dπ σ lE u) t = β * Real.exp (2 * t) * Wt σ l u t := by
  have e : σ (aT t) (dπ σ lE u) = ((Real.exp (2 * t) : ℝ) : ℂ) • dπ σ lE (σ (aT t) u) := by
    have := hGL2.derivOp_map (πσ σ) hu (aT t) lE
    rw [Ad_aT_lE, hGL2.derivOp_smul_left] at this
    rw [Complex.coe_smul]
    exact this.symm
  rw [Wt, e, lT_smul (isSm_dπ σ (isSm_map σ hu _) lE), lT_dπ_lE hl hψ hW (isSm_map σ hu _), Wt]
  ring
end GroundTheory.Automorphic.ArchWhittaker
