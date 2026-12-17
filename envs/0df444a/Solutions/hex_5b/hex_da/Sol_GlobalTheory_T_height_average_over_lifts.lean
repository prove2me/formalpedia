-- Prove2me | solution 1 for GlobalTheory.T.height_average_over_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:11:18.834433+00:00
-- url     : https://prove2.me/submissions/c0098a94-80a0-45d9-ab8c-979c6b2d81c2

import Mathlib
import Definitions.hex_4a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightAverageOverLifts
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightAverageOverLiftsStatement
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a5.hex_32.Thm_GlobalTheory_Mean4O_mean_listed_eq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (e : ℕ) (M : Man e) (I : ManIs M Y) (x : Y.X) (d : ℕ) (z : ∀ a, Fin (d + 1) → M.X a) (g : ∀ σ, Pts Y σ → ℝ), IsClosed ({x} : Set Y.X) → I.Lists x z → M.κ * ∑ a, (∑ i, g (I.ε a) (I.pt a (z a i))) / ((d : ℝ) + 1) = (∑ σ : F →+* ℂ, ∑ᶠ (w : Pts Y σ) (_ : under w = x), g σ w) / ((Module.finrank ℚ F : ℝ) * (Nat.card {y : AlgPt Y // below y.1 = x} : ℝ)) := by
  first | exact @GlobalTheory.Mean4O.mean_listed_eq | exact GlobalTheory.Mean4O.mean_listed_eq | (intros; apply GlobalTheory.Mean4O.mean_listed_eq <;> assumption)
end _root_.GlobalTheory.T
