-- Prove2me | solution 1 for GlobalTheory.Cartier.CartierDiv.supp_eq_bot_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:51:59.90194+00:00
-- url     : https://prove2.me/submissions/17e8aacd-4f28-46c2-be6e-046c32f15923

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Theorems.hex_be.hex_00.Thm_GlobalTheory_Cartier_CartierDiv_ext_of_isEqn
import Theorems.hex_cd.hex_0d.Thm_GlobalTheory_Cartier_CartierDiv_isEqn_zero
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Cartier
variable {X : Scheme.{0}} [IsIntegral X]
open GlobalTheory.Cartier.CartierDiv
variable {D E : CartierDiv X} {x : X} {f f' : X.functionField} {g g' : X.functionFieldˣ}
namespace GlobalTheory.Cartier.CartierDiv
theorem _root_.solution : D.supp = ⊥ ↔ D = 0 := by
  constructor
  · intro h
    refine ext_of_isEqn fun x => ⟨1, ?_, isEqn_zero x⟩
    by_contra hn
    have hx : x ∈ ((D.supp : Closeds X) : Set X) := hn
    rw [h, Closeds.coe_bot] at hx
    exact hx
  · rintro rfl
    refine SetLike.ext fun x => ⟨fun hx => absurd (isEqn_zero x) hx, fun hx => ?_⟩
    have h2 : x ∈ ((⊥ : Closeds X) : Set X) := hx
    rw [Closeds.coe_bot] at h2
    exact h2.elim
end GlobalTheory.Cartier.CartierDiv
