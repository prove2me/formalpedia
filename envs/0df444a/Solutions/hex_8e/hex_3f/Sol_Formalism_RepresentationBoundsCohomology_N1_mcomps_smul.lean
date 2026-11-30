-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.mcomps_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:51:34.943846+00:00
-- url     : https://prove2.me/submissions/d9b9367e-3cfa-40ef-b80f-069e739446a4

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_23.hex_18.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CompsOfMemMap
import Definitions.hex_ff.hex_d8.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent
import Theorems.hex_f4.hex_47.Thm_Formalism_RepresentationBoundsCohomology_N1_mcomps_smul_phi
import Theorems.hex_a5.hex_0e.Thm_Formalism_RepresentationBoundsCohomology_N1_mcomps_smul_pow
import Theorems.hex_19.hex_c6.Thm_Formalism_RepresentationBoundsCohomology_N1_mcomps_sum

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
theorem _root_.solution (hℓ : 0 < ℓ) (hε : φA ε = ε ^ ℓ)
    (hU : ∀ g : A, ∃! e : Fin ℓ → A, g = ∑ i : Fin ℓ, ε ^ (i : ℕ) * φA (e i))
    (r : A) {x : D} (hx : MComps ε Φ N'' ℓ x) : MComps ε Φ N'' ℓ (r • x) := by
  obtain ⟨e, he⟩ := (hU r).exists
  rw [he, sum_smul]
  refine mcomps_sum φA ε Φ N'' hΦ _ _ fun i _ => ?_
  rw [mul_smul]
  exact mcomps_smul_pow φA ε Φ N'' hΦ hℓ hε _ (mcomps_smul_phi φA ε Φ N'' hΦ _ hx)
end Formalism.RepresentationBoundsCohomology.N1
