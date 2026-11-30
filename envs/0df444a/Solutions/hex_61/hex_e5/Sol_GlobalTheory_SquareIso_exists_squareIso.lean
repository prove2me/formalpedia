-- Prove2me | solution 1 for GlobalTheory.SquareIso.exists_squareIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:12:30.154875+00:00
-- url     : https://prove2.me/submissions/31e26f93-c42d-4fee-96f0-ffe9a0e936ea

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_08.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobalStatement
import Definitions.hex_d6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisationLocalFactorSystemStatement
import Definitions.hex_33.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareIsomorphism
import Theorems.hex_8e.hex_82.Thm_GlobalTheory_SquareIso_mulN_mem
import Theorems.hex_1e.hex_f0.Thm_GlobalTheory_SquareIso_iso_mono
import Theorems.hex_5b.hex_03.Thm_GlobalTheory_SquareIso_iso_base
import Theorems.hex_4d.hex_6b.Thm_GlobalTheory_SquareIso_local_sq
import Theorems.hex_d9.hex_84.Thm_GlobalTheory_T_bundle_isomorphism_local_to_global
import Theorems.hex_64.hex_9b.Thm_GlobalTheory_T_polarisation_local_factor_system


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
noncomputable section
open GlobalTheory GlobalTheory.SquareIso
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.SquareIso
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ →
    ∀ (j : Fl g → Pt E g → ℂ) (r : E → ℂ), IsFactor B τ (stdLat g) j →
    (∃ ι, IsBundleIso B τ (stdLat g) (mulPullFactor (-1) j) j ι) → IsRigidification B r →
    InducesPolarisation B τ (stdLat g) j → ∀ n : ℤ, ∃ φ, IsSquareIso B τ j r n φ := by
  intro g E _ _ _ B τ hτ j r hj ⟨ι, hι⟩ hr hpol n
  have hloc : ∀ b ∈ B, ∃ U : Set E, IsOpen U ∧ b ∈ U ∧ U ⊆ B ∧ ∃ φ,
      IsBundleIso U τ (stdLat g) (mulPullFactor n j) (fun l P => j l P ^ (n.natAbs ^ 2)) φ := by
    intro b hb
    obtain ⟨U, hUo, hbU, hUB, χ, hχ1, hχ2, φ₀, h₀⟩ := GlobalTheory.T.polarisation_local_factor_system hτ j hj hpol b hb
    exact ⟨U, hUo, hbU, hUB,
      local_sq n (fun l hl b hb => (hχ1 l hl).2 b hb) hχ2 h₀ (iso_mono hUB hι)⟩
  obtain ⟨φ, hφ, hφ0⟩ := GlobalTheory.T.bundle_isomorphism_local_to_global hτ (mulPullFactor n j) _
    (fun l hl P hP => (hj.1 _ (Submodule.smul_mem _ n hl)).2 _ (mulN_mem n hP)) hloc
  refine ⟨fun P => φ P * (r P.1 ^ (n.natAbs ^ 2) * (r P.1)⁻¹), iso_base (c := fun b => r b ^ (n.natAbs ^ 2) * (r b)⁻¹) ?_ ?_ hφ, fun b hb => ?_⟩
  · exact (hr.1.pow _).mul (hr.1.inv hr.2)
  · intro b hb
    exact mul_ne_zero (pow_ne_zero _ (hr.2 b hb)) (inv_ne_zero (hr.2 b hb))
  · show φ (zeroSec g b) * (r b ^ (n.natAbs ^ 2) * (r b)⁻¹) * r b = r b ^ (n.natAbs ^ 2)
    rw [hφ0 b hb]
    field_simp [hr.2 b hb]
end GlobalTheory.SquareIso
