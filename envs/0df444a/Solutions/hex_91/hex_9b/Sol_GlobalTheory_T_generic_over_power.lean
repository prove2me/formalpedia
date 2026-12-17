-- Prove2me | solution 1 for GlobalTheory.T.generic_over_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:29.191141+00:00
-- url     : https://prove2.me/submissions/bbaab7ff-6e5d-43ed-81c4-3856883f234a

import Mathlib
import Definitions.hex_14.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericOverPower
import Mathlib
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
import Definitions.hex_22.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericOverPowerStatement
import Theorems.hex_05.hex_27.Thm_GlobalTheory_HtGen_genOver_pow_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.HtGen
open Formalism.MainNotions.DIV.Cons (intO)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (f : Y.X → Y.Fn) (ψ φ : ∀ v : HeightOneSpectrum (𝓞 F), TrueGeo.Ext v → AlgPt Y → ℝ) (l m : ℕ) (a : ℤ), l ≠ 0 → 0 < m → (∀ v e y, (l : 𝓞 F) ∈ v.asIdeal → φ v e y = m * ψ v e y + a * Real.log (e.w (l : AlgebraicClosure F))) → GenOver V f ψ l → GenOver V (fun y => f y ^ m) φ l := by
  first | exact @GlobalTheory.HtGen.genOver_pow_div | exact GlobalTheory.HtGen.genOver_pow_div | (intros; apply GlobalTheory.HtGen.genOver_pow_div <;> assumption)
end _root_.GlobalTheory.T
