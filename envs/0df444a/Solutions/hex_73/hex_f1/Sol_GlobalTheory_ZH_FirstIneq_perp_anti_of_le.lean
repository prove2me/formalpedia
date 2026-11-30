-- Prove2me | solution 1 for GlobalTheory.ZH.FirstIneq.perp_anti_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:55:37.306052+00:00
-- url     : https://prove2.me/submissions/7afc19ce-3278-4dc1-818b-91e76cc70bb3

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_65.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FfDivFfMemOfSpecializes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FirstIneq
namespace GlobalTheory.ZH.FirstIneq
theorem _root_.solution {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
    {A B : AddSubgroup S.Gam} (h : A ≤ B) : S.perp B ≤ S.perp A :=
  fun _ ha x hx => ha x (h hx)
end GlobalTheory.ZH.FirstIneq
