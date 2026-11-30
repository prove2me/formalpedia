-- Prove2me | solution 1 for GlobalTheory.T.theta_multiplier_normal_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:08.077055+00:00
-- url     : https://prove2.me/submissions/70f3ee48-6569-4e01-8c35-41148f7f49ba

import Mathlib
import Definitions.hex_b2.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaMultiplierNormalForm
import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_7c.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaMultiplierNormalFormStatement
import Theorems.hex_1f.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_exists_appellHumbert_frame_of_cubical


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A] [IsCommMonObj A] (Lr : RigLB A) (_ : CubicalStr A Lr) (g : ℕ) (u₀ : HolUnif A (⟨PUnit, fun _ => ⊤, fun _ _ => 1⟩ : LB A.left) g), ∃ (u : HolUnif A Lr.L g) (Hm : Matrix (Fin g) (Fin g) ℂ) (χ : u.Λ → ℂ), u.ex = u₀.ex ∧ Hm.IsHermitian ∧ (∀ l, ‖χ l‖ = 1) ∧ ∀ (l : u.Λ) i z, ⊤ ≤ (u.ex z).left ⁻¹ᵁ Lr.L.U i → u.fr i z = χ l * Complex.exp (Real.pi * (z ⬝ᵥ Hm.mulVec (star (l : Fin g → ℂ))) + Real.pi / 2 * ((l : Fin g → ℂ) ⬝ᵥ Hm.mulVec (star (l : Fin g → ℂ)))) * u.fr i (z + l) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.exists_appellHumbert_frame_of_cubical | exact GlobalTheory.CompanionTheory.Ar.exists_appellHumbert_frame_of_cubical | (intros; apply GlobalTheory.CompanionTheory.Ar.exists_appellHumbert_frame_of_cubical <;> assumption)
end _root_.GlobalTheory.T
