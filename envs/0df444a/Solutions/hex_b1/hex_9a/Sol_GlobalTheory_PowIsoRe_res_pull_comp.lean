-- Prove2me | solution 1 for GlobalTheory.PowIsoRe.res_pull_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:09:59.879877+00:00
-- url     : https://prove2.me/submissions/ce0caeb4-4c0c-4d86-886c-cb9dc57b6587

import Mathlib
import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_d6.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundlePowerIsoReindexedCharts
import Theorems.hex_2f.hex_59.Thm_GlobalTheory_PowIsoRe_res_res
import Theorems.hex_c8.hex_cb.Thm_GlobalTheory_PowIsoRe_pullU_res_pullU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat
open GlobalTheory GlobalTheory.PowIsoRe
namespace GlobalTheory.PowIsoRe
theorem _root_.solution {X Y Z : Scheme.{0}} (h : X ⟶ Y) (m : Y ⟶ Z) {W : Z.Opens} {V1 : Y.Opens}
    {V2 V3 T : X.Opens} (u : Γ(Z, W)ˣ) (e1 : V1 ≤ m ⁻¹ᵁ W) (e2 : V2 ≤ h ⁻¹ᵁ V1) (e3 : T ≤ V2)
    (e4 : V3 ≤ (h ≫ m) ⁻¹ᵁ W) (e5 : T ≤ V3) :
    res e3 (res e2 (pullU h V1 (res e1 (pullU m W u)))) = res e5 (res e4 (pullU (h ≫ m) W u)) := by
  rw [pullU_res_pullU, res_res, res_res, res_res]
end GlobalTheory.PowIsoRe
