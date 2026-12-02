-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Univ.PeriodCoord.form_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T17:33:16.498258+00:00
-- url     : https://prove2.me/submissions/7a0547ec-586b-4a62-8dd4-25fd4655de9b

import Mathlib
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BigZe
import Definitions.hex_57.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelNormalFormOfHermitian
import Theorems.hex_7e.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Univ_PeriodCoord_star_mulVec_star
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.Cusp.Univ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Univ GlobalTheory.CompanionTheory.Ar.Cusp.Univ.PeriodCoord
variable {I : Type} [Fintype I] [DecidableEq I]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Univ.PeriodCoord
theorem _root_.solution (H M : Matrix I I ℂ) (a b : I → ℂ) :
    (M *ᵥ a) ⬝ᵥ H *ᵥ star (M *ᵥ b) = a ⬝ᵥ (Mᵀ * H * M.map star) *ᵥ star b := by
  have h1 : star (M *ᵥ b) = M.map star *ᵥ star b := by
    have := star_mulVec_star M (star b)
    rwa [star_star] at this
  have hv : ∀ (y v : I → ℂ), (M *ᵥ y) ⬝ᵥ v = y ⬝ᵥ Mᵀ *ᵥ v := by
    intro y v
    rw [dotProduct_mulVec, vecMul_transpose]
  rw [h1, hv, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
end GlobalTheory.CompanionTheory.Ar.Cusp.Univ.PeriodCoord
