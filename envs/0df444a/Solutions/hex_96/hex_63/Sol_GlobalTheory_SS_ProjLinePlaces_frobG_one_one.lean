-- Prove2me | solution 1 for GlobalTheory.SS.ProjLinePlaces.frobG_one_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:29:15.391138+00:00
-- url     : https://prove2.me/submissions/4f49b664-70b2-49f4-bd38-d73387083ca2

import Mathlib
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_16.hex_36.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotFrobGUnitRat
import Theorems.hex_e6.hex_7b.Thm_GlobalTheory_SS_ProjLinePlaces_frobG_one_iff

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.ProjLinePlaces
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw IsDedekindDomain Polynomial WithZero
open scoped Classical
variable (k : Type) [Field k]
namespace GlobalTheory.SS.ProjLinePlaces
theorem _root_.solution {k : Type} [Field k] (G : Over (Sp k)) [GrpObj G] : FrobG G 1 1 :=
  (frobG_one_iff G 1).2 fun _ _ _ => ⟨1, le_rfl, by simp⟩
end GlobalTheory.SS.ProjLinePlaces
