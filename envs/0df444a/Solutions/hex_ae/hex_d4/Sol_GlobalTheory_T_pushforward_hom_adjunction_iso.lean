-- Prove2me | solution 1 for GlobalTheory.T.pushforward_hom_adjunction_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:25:27.851957+00:00
-- url     : https://prove2.me/submissions/377af46f-a533-4e18-9aea-d66a20ad5eda

import Mathlib
import Definitions.hex_6b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardHomAdjunctionIso
import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_5b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardHomAdjunctionIsoStatement
import Theorems.hex_f9.hex_5f.Thm_GlobalTheory_HomPull_nonempty_pushforward_homMod_iso
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X Y : Scheme.{0}) (ρ : Y ⟶ X) (W : X.Modules) (N : Y.Modules), Nonempty ((Scheme.Modules.pushforward ρ).obj (homMod ((Scheme.Modules.pullback ρ).obj W) N) ≅ homMod W ((Scheme.Modules.pushforward ρ).obj N)) := by
  first | exact @GlobalTheory.HomPull.nonempty_pushforward_homMod_iso | exact GlobalTheory.HomPull.nonempty_pushforward_homMod_iso | (intros; apply GlobalTheory.HomPull.nonempty_pushforward_homMod_iso <;> assumption)
end _root_.GlobalTheory.T
