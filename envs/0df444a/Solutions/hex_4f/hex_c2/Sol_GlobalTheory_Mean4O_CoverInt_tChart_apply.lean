-- Prove2me | solution 1 for GlobalTheory.Mean4O.CoverInt.tChart_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:55:49.892541+00:00
-- url     : https://prove2.me/submissions/809e90a9-56d9-4adf-bf5d-91630246260c

import Mathlib
import Definitions.hex_39.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessRelFnB
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTChartSource
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt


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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory GlobalTheory.ChartGlue
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CoverInt
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {e : ℕ} {M : Man e}
namespace GlobalTheory.Mean4O.CoverInt
theorem _root_.solution (I : ManIs M Y) {a : Fin (M.n + 1)} (c : AlgChart Y.str (I.ε a) e) (x : M.X a) :
    tChart I c x = c.e (I.pt a x) := rfl
end GlobalTheory.Mean4O.CoverInt
