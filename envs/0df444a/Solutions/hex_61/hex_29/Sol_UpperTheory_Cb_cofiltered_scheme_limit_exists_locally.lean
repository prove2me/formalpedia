-- Prove2me | solution 1 for UpperTheory.Cb.cofiltered_scheme_limit_exists_locally
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:08:12.119269+00:00
-- url     : https://prove2.me/submissions/39f2e034-5974-4158-b77c-262babd142ab

import Mathlib
import Definitions.hex_fb.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_HasLimPf
import Definitions.hex_5d.hex_73.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_CofilteredSchemeLimitExistsLocally

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace UpperTheory.Cb
theorem _root_.solution :
    LateralTheory.E.BuildCut.LimInt → LateralTheory.E.t_E2Cut.Cont → LateralTheory.E.t_E2Cut.MV → LateralTheory.E.HasLimPf.Loc := by
  intro _ _ _ J _ _ D j₀ _ hlim
  haveI : ∀ U : (D.obj j₀).directedAffineCover.I₀, HasLimit (opensDiagram D j₀ U.1) :=
    fun U => hlim U.1 U.2
  exact ⟨⟨⟨UpperTheory.Cb.GluingProjections.glCone D j₀, UpperTheory.Cb.GluingProjections.isLimitGlCone D j₀⟩⟩⟩
end UpperTheory.Cb
