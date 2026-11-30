-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.mcomps_smul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:03:37.933423+00:00
-- url     : https://prove2.me/submissions/6a3d158c-14c3-45c3-b04a-dfd530f0444d

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_23.hex_18.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CompsOfMemMap
import Definitions.hex_ff.hex_d8.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent
import Theorems.hex_ab.hex_ad.Thm_Formalism_RepresentationBoundsCohomology_N1_mcomps_smul_eps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Finset
variable {ℓ : ℕ} {A : Type} [CommRing A] (φA : A →+* A) (ε : A)
  {D' D : Type} [AddCommGroup D'] [Module A D'] [AddCommGroup D] [Module A D] (Φ : D' →+ D)
  (N'' : Submodule A D')
variable (hΦ : ∀ (a : A) (x : D'), Φ (a • x) = φA a • Φ x)
include hΦ
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution (hℓ : 0 < ℓ) (hε : φA ε = ε ^ ℓ) (n : ℕ) {x : D}
    (hx : MComps ε Φ N'' ℓ x) : MComps ε Φ N'' ℓ (ε ^ n • x) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', mul_smul]
    exact mcomps_smul_eps φA ε Φ N'' hΦ hℓ hε ih
end Formalism.RepresentationBoundsCohomology.N1
