-- Prove2me | solution 1 for GroundTheory.PAdicHodge.EigenWitt.exists_frobenius_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:54:54.716263+00:00
-- url     : https://prove2.me/submissions/2c20fa88-b050-4da1-ba34-690b2ac141f9

import Mathlib
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_0f.hex_44.Def_GroundTheory_PAdicHodge_TiltAlgClosed
import Definitions.hex_ff.hex_c9.Def_GroundTheory_PAdicHodge_TiltField
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.EigenWitt
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "C♭" => Tilt ℂ_[p] NormedField.valuation (normInteger ℂ_[p]) normInteger_integers p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.EigenWitt
theorem _root_.solution (w : ℤ_[p]ˣ) :
    ∃ b : (WittVector p (Fpbar p))ˣ,
      WittVector.frobenius (b : WittVector p (Fpbar p)) = (b : WittVector p (Fpbar p)) * padicIntToWittFpbar (w : ℤ_[p]) := by
  set a₂ := padicIntToWittFpbar (p := p) w
  have ha₂u : IsUnit a₂ := (w.isUnit).map _
  have ha₁ : (1 : WittVector p (Fpbar p)).coeff 0 ≠ 0 := by simp
  have ha₂ : a₂.coeff 0 ≠ 0 := by
    have := ha₂u.map (WittVector.constantCoeff (p := p) (R := Fpbar p))
    exact this.ne_zero
  have hrot := WittVector.frobenius_frobeniusRotation p ha₁ ha₂
  have hne := WittVector.frobeniusRotation_nonzero p ha₁ ha₂
  obtain ⟨m, u, hu⟩ := WittVector.exists_eq_pow_p_mul' _ hne
  refine ⟨u, ?_⟩
  rw [mul_one, hu, map_mul, map_pow, map_natCast, mul_assoc] at hrot
  exact mul_left_cancel₀ (pow_ne_zero _ (WittVector.irreducible p).ne_zero) hrot
end GroundTheory.PAdicHodge.EigenWitt
