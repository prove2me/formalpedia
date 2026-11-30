-- Prove2me | solution 1 for LateralTheory.E.RootAICPf.evalMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:54:13.155135+00:00
-- url     : https://prove2.me/submissions/799f6531-ebc3-4b8b-955f-17f93f76ed0f

import Definitions.hex_53.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_HZeroPf
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_f1.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_RootAICPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.RootAICPf
open LateralTheory.E.t_E2Cut
namespace LateralTheory.E.RootAICPf
theorem _root_.solution {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K) (q : ℕ) (a : R) :
    φ ((cyclotomic q R).eval a) = (cyclotomic q K).eval (φ a) := by
  rw [← map_cyclotomic q φ, Polynomial.eval_map, Polynomial.eval₂_hom]
end LateralTheory.E.RootAICPf
