-- Prove2me | solution 1 for GlobalTheory.T.exists_conj_symmetric_smooth_function
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:17:43.293844+00:00
-- url     : https://prove2.me/submissions/892ce3fb-54ba-44c5-8e03-dd8ef1a08ca6

import Mathlib
import Definitions.hex_d9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjSymmetricSmoothFunction
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_da.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjSymmetricSmoothFunctionStatement
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_6c.hex_f4.Thm_GlobalTheory_Mean4O_ConjSmooth_exists_smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (e : ℕ) (M : Man e) (I : ManIs M Y) (f : M.Fun), M.Smooth f → ∃ f' : M.Fun, M.Smooth f' ∧ ∀ a a' x x', (I.pt a' x').1 = spMap (starRingEnd ℂ) ≫ (I.pt a x).1 → f' a' x' = f a x := by
  first | exact @GlobalTheory.Mean4O.ConjSmooth.exists_smooth_conj | exact GlobalTheory.Mean4O.ConjSmooth.exists_smooth_conj | (intros; apply GlobalTheory.Mean4O.ConjSmooth.exists_smooth_conj <;> assumption)
end _root_.GlobalTheory.T
