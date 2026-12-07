-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RsWhittaker.real_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:55.182654+00:00
-- url     : https://prove2.me/submissions/1569c8d3-b29d-4a35-aaac-12a31edd3bde

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_43.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftWhittakerExpansion
import Theorems.hex_98.hex_e2.Thm_GroundTheory_Automorphic_GL2Classical_coe_borelGL
import Theorems.hex_4b.hex_ac.Thm_GroundTheory_Automorphic_GL2Classical_det_borelGL_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GL2Classical.coe_borelGL



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RsWhittaker
open Ad3 Ad3.R
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {k N : ℕ} [NeZero N] {f : UpperHalfPlane → ℂ} {ω : HeckeCharacter ℚ} {φ : G2 → ℂ}
namespace GlobalTheory.CompanionTheory.RsWhittaker
theorem _root_.solution (hl : Lift k N f ω φ) (x t : ℝ) (ht : 0 < t) (z : UpperHalfPlane) (hz1 : z.re = x) (hz2 : z.im = t)
    (M : GL (Fin 2) ℝ) (hM : (M : Matrix (Fin 2) (Fin 2) ℝ) = !![t, x; 0, 1]) :
    φ (realEmb M) = (Real.sqrt t : ℂ) ^ (k : ℤ) * f z := by
  have e : M = borelGL z := Units.ext (by rw [hM, coe_borelGL, hz1, hz2])
  rw [e, hl.real _ (det_borelGL_pos z), archLift_borelGL, hz2]
end GlobalTheory.CompanionTheory.RsWhittaker
