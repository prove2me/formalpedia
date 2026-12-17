-- Prove2me | solution 1 for GlobalTheory.T.unitAt_of_cover_unitAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:19:59.414332+00:00
-- url     : https://prove2.me/submissions/f9115540-e448-4691-91e5-4d79d1af3a03

import Mathlib
import Definitions.hex_cc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtOfCoverUnitAt
import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_b2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricOfSameNorms
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegular
import Definitions.hex_d2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormShiftRationalMultipleLog
import Definitions.hex_e5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtOfCoverUnitAtStatement
import Theorems.hex_fb.hex_dd.Thm_P2M_GlobalTheory_unitAt_of_unitAt___cover_6f82465bad73


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : GlobalTheory.Mean4O.Cover Y) (g : Y.Fn) (x : Y.X),
    (∀ x' : V.G, V.π x' = x → UnitAt x' (V.φ g)) → UnitAt x g := by
  first | exact @GlobalTheory.unitAt_of_unitAt_φ_cover | exact GlobalTheory.unitAt_of_unitAt_φ_cover | (intros; apply GlobalTheory.unitAt_of_unitAt_φ_cover <;> assumption)
end _root_.GlobalTheory.T
