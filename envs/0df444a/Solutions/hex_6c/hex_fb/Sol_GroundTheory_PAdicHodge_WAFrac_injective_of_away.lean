-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.injective_of_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:19:38.994075+00:00
-- url     : https://prove2.me/submissions/572ce981-5844-4e83-95d4-3598e2c5720f

import Mathlib
import Definitions.hex_68.hex_09.Def_GroundTheory_PAdicHodge_WAFracMain
import Definitions.hex_b0.hex_70.Def_GroundTheory_PAdicHodge_WAFracGeneric
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_40.hex_29.Def_GroundTheory_PAdicHodge_WAFracB
import Theorems.hex_aa.hex_ea.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_pow
import Theorems.hex_39.hex_5b.Thm_GroundTheory_PAdicHodge_Moves_pow
import Theorems.hex_d3.hex_89.Thm_GroundTheory_PAdicHodge_Robba_IsGaussScaling_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
  {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (t : R)
    [IsLocalization.Away t S] (hinj : Function.Injective (algebraMap R S)) (fR : R →+* R) (fS : S →+* S)
    (hf : ∀ x, fS (algebraMap R S x) = algebraMap R S (fR x)) (hfR : Function.Injective fR) :
    Function.Injective fS := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj t x
  have h1 := congrArg fS hy
  rw [map_mul, hx, zero_mul, hf] at h1
  have hy0 : y = 0 := hfR (hinj (by rw [← h1, map_zero, map_zero]))
  rw [hy0, map_zero] at hy
  have hu : IsUnit (algebraMap R S t ^ n) := (IsLocalization.Away.algebraMap_isUnit t).pow n
  exact hu.mul_left_eq_zero.1 hy
end GroundTheory.PAdicHodge.WAFrac
