-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftDecay.norm_eq_archLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:22:12.602246+00:00
-- url     : https://prove2.me/submissions/a73361ea-097b-4ad6-8040-da28dff5f571

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_55.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecay
import Theorems.hex_f3.hex_d7.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_norm_level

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
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Automorphic.AdelicGLn (integralFiniteGL FiniteAdelicGL prodEquiv)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate MatrixGroups ModularForm
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftDecay
namespace GlobalTheory.CompanionTheory.NewformLiftDecay
theorem _root_.solution {k N : ℕ} [NeZero N] {f : UpperHalfPlane → ℂ} {ω : HeckeCharacter ℚ} {φ : G2 → ℂ}
    (hL : Lift k N f ω φ) (γ : GL (Fin 2) ℚ) {h : GL (Fin 2) ℝ} (hpos : 0 < h.det.val) {u : FiniteAdelicGL ℚ 2}
    (hu : u ∈ Gamma0Level N) : ‖φ (dia2 γ * realEmb h * finEmb ℚ 2 u)‖ = ‖archLift (k : ℤ) f h‖ := by
  rw [norm_level hL hu, hL.left, hL.real h hpos]
end GlobalTheory.CompanionTheory.NewformLiftDecay
