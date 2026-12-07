-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RS.continuous_diagGL2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:06:42.299287+00:00
-- url     : https://prove2.me/submissions/732fee5e-e592-402b-9a79-ee35d2823b6e

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a5.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainIntegralCentralInvariance
import Theorems.hex_a3.hex_4f.Thm_GlobalTheory_CompanionTheory_RS_scalar_diagonal_inv
import Theorems.hex_a4.hex_1c.Thm_GlobalTheory_CompanionTheory_RS_continuous_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.Automorphic
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RS
theorem _root_.solution : Continuous fun z : Jd => (dg2 z z : G2) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have h1 : (Units.val ∘ fun z : Jd => (dg2 z z : G2)) = fun z : Jd => Matrix.scalar (Fin 2) (z : 𝔸[ℚ]) :=
      funext hecke_diagonal_val
    rw [h1]
    exact continuous_scalar.comp Units.continuous_val
  · have h2 : (fun z : Jd => (((dg2 z z : G2)⁻¹ : G2) : Matrix (Fin 2) (Fin 2) 𝔸[ℚ])) =
        fun z : Jd => Matrix.scalar (Fin 2) ((z⁻¹ : Jd) : 𝔸[ℚ]) :=
      funext fun z => by rw [scalar_diagonal_inv, hecke_diagonal_val]
    rw [h2]
    exact continuous_scalar.comp Units.continuous_coe_inv
end GlobalTheory.CompanionTheory.RS
