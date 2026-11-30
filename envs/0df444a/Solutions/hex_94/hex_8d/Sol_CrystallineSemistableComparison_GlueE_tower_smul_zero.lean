-- Prove2me | solution 1 for CrystallineSemistableComparison.GlueE.tower_smul_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:57:25.201931+00:00
-- url     : https://prove2.me/submissions/1f3f2e65-dacf-4c35-9d2e-b54aceda58f9

import Mathlib
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_bd.hex_42.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_TowerSmulZero
import Theorems.hex_c2.hex_07.Thm_CrystallineSemistableComparison_GlueE_H_smul_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
universe u v w
open CrystallineSemistableComparison CrystallineSemistableComparison.GlueE
namespace CrystallineSemistableComparison.GlueE
theorem _root_.solution {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : ℕ → (C ⥤ ModuleCat.{w} R))
    (r : ∀ n, F (n + 1) ⟶ F n) (j n : ℕ) (c : R) (h : ∀ (T : C) (x : (F n).obj T), c • x = 0) (x : (CH.towerH F r j).M n) :
    c • x = 0 :=
  H_smul_eq_zero (F n) c h j x
end CrystallineSemistableComparison.GlueE
