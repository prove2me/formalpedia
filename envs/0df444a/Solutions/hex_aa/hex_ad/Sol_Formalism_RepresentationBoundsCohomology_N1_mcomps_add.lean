-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.mcomps_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:30:01.736467+00:00
-- url     : https://prove2.me/submissions/416b7cba-2993-4392-be5f-ca094851a02a

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_23.hex_18.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CompsOfMemMap
import Definitions.hex_ff.hex_d8.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent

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
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution {x y : D} (hx : MComps ε Φ N'' ℓ x) (hy : MComps ε Φ N'' ℓ y) :
    MComps ε Φ N'' ℓ (x + y) := by
  obtain ⟨m, hm, rfl⟩ := hx
  obtain ⟨m', hm', rfl⟩ := hy
  refine ⟨m + m', fun j => N''.add_mem (hm j) (hm' j), ?_⟩
  simp [map_add, smul_add, sum_add_distrib]
end Formalism.RepresentationBoundsCohomology.N1
