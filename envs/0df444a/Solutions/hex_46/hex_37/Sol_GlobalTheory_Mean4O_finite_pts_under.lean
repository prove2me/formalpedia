-- Prove2me | solution 1 for GlobalTheory.Mean4O.finite_pts_under
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:29:48.686486+00:00
-- url     : https://prove2.me/submissions/88a5b2f2-dd11-447f-b0e9-bdd3888ca1e4

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumSubConst
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Theorems.hex_b2.hex_2c.Thm_GlobalTheory_TrueGeo_HtTwist_exists_card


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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F}
namespace GlobalTheory.Mean4O
theorem _root_.solution (σ : F →+* ℂ) {x : Y.X} (hx : IsClosed ({x} : Set Y.X)) :
    Finite {z : Pts Y σ // under z = x} := by
  obtain ⟨N, hN, hc⟩ := HtTwist.exists_card Y.str x hx
  exact Nat.finite_of_card_ne_zero ((hc ℂ σ).trans_ne hN)
end GlobalTheory.Mean4O
