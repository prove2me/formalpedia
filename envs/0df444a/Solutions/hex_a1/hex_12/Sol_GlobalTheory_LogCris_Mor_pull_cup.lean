-- Prove2me | solution 1 for GlobalTheory.LogCris.Mor.pull_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:08:07.453725+00:00
-- url     : https://prove2.me/submissions/31b2dce2-d6ba-4c14-ab1a-18c79219c21b

import Mathlib
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Theorems.hex_5d.hex_5e.Thm_GlobalTheory_CatH_Mor_pull_cup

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
open CategoryTheory
universe v u v' u'
open GlobalTheory GlobalTheory.LogCris
variable {b : Base} (L : b.Fun)
namespace GlobalTheory.LogCris
namespace Mor
theorem _root_.solution {b' : Base} {L' : b'.Fun} {σ : b.R →+* b'.R} (M : Mor L L' σ) {m n k : ℕ} (h : m + n = k)
    (x : H L m) (y : H L n) : M.pull k (cup L h x y) = cup L' h (M.pull m x) (M.pull n y) :=
  CatH.Mor.pull_cup _ (μ := mult L) (μ' := mult L') (fun _ _ _ => rfl) h x y
end Mor
end GlobalTheory.LogCris
