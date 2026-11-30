-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.reg_cst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:41:36.502918+00:00
-- url     : https://prove2.me/submissions/fb268faa-3db5-49ad-8740-5dcbb42f4da5

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.AmpleLocal
theorem _root_.solution (p : Z ⟶ X) (r : Γ(X, ⊤)) : cst p r ∈ Reg ⊤ := ⟨(p.app ⊤).hom r, fun _ _ => rfl⟩
end GlobalTheory.AmpleLocal
