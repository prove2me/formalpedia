-- Prove2me | solution 1 for GlobalTheory.T.polarisation_local_factor_system
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:36.994136+00:00
-- url     : https://prove2.me/submissions/fcd5387a-4510-441e-9b8a-a2016b7c9624

import Mathlib
import Definitions.hex_8a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationLocalFactorSystem
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_d6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationLocalFactorSystemStatement
import Theorems.hex_8d.hex_17.Thm_GlobalTheory_FactorThetaChar_exists_iso_theta_mul_char


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ j : Fl g → Pt E g → ℂ, IsFactor B τ (stdLat g) j → InducesPolarisation B τ (stdLat g) j → ∀ b ∈ B, ∃ U : Set E, IsOpen U ∧ b ∈ U ∧ U ⊆ B ∧ ∃ χ : Fl g → E → ℂ, (∀ l ∈ stdLat g, DifferentiableOn ℂ (χ l) U ∧ ∀ b' ∈ U, χ l b' ≠ 0) ∧ (∀ l ∈ stdLat g, ∀ l' ∈ stdLat g, ∀ b' ∈ U, χ (l + l') b' = χ l b' * χ l' b') ∧ ∃ φ, IsBundleIso U τ (stdLat g) j (fun l P => Complex.exp (2 * π * Complex.I * thetaExp (τ P.1) l P.2) * χ l P.1) φ := by
  first | exact @GlobalTheory.FactorThetaChar.exists_iso_theta_mul_char | exact GlobalTheory.FactorThetaChar.exists_iso_theta_mul_char | (intros; apply GlobalTheory.FactorThetaChar.exists_iso_theta_mul_char <;> assumption)
end _root_.GlobalTheory.T
