-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition.ThetaSeriesSt.prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:07:34.578516+00:00
-- url     : https://prove2.me/submissions/f286eda8-1948-4b12-9611-f677a366e756

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Ex
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
namespace GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
namespace ThetaSeriesSt
theorem _root_.solution (h : ThetaSeriesSt) : ThetaSeriesPrimeSt := by
  rintro V _ _ _ hV D A G _ _ U C _ _ _ _ _ hC N ν m ⟨n, k, -, hn, -, rfl⟩
  exact h V hV D A G U C hC N ν _ hn.pow
end ThetaSeriesSt
end GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
