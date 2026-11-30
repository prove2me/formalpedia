-- Prove2me | solution 1 for GlobalTheory.T.linearNormalisation_closed_subscheme
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:27:36.803622+00:00
-- url     : https://prove2.me/submissions/059a8a9d-7745-4f7d-bd41-d2cc6e74aea0

import Mathlib
import Definitions.hex_74.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearNormalisationClosedSubscheme
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_b1.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearNormalisationClosedSubschemeStatement
import Theorems.hex_57.hex_77.Thm_GlobalTheory_HomFixUniv_normal_closed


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
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Rg : Type) [CommRing Rg] (mA mB : ℕ) (α : Fin mA → Γ(Sp Rg, ⊤)) (β : Fin mB → Γ(Sp Rg, ⊤)), ∃ (Z : Scheme.{0}) (ιZ : Z ⟶ Sp (MvPolynomial (Fin (mA * mB)) Rg)), IsClosedImmersion ιZ ∧ ∀ (T : Scheme.{0}) (g : T ⟶ Sp (MvPolynomial (Fin (mA * mB)) Rg)), (GlobalTheory.HomFixUniv.Normal (g ≫ affπ Rg (mA * mB)) (matOf g) α β ↔ ∃ w : T ⟶ Z, w ≫ ιZ = g) := by
  first | (exact @GlobalTheory.HomFixUniv.normal_closed) | (exact GlobalTheory.HomFixUniv.normal_closed) | (intros; apply GlobalTheory.HomFixUniv.normal_closed  <;> assumption)
end _root_.GlobalTheory.T
