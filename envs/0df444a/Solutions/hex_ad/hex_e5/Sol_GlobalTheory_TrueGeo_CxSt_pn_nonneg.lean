-- Prove2me | solution 1 for GlobalTheory.TrueGeo.CxSt.pn_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:38:42.655305+00:00
-- url     : https://prove2.me/submissions/df34565e-5d82-4376-a5dc-ff1e6a9d4779

import Mathlib
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Theorems.hex_a7.hex_9c.Thm_GlobalTheory_ProjVar_Var_pn_nonneg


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter MeasureTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo
variable {F : Type} [Field F] [NumberField F]
attribute [instance] CxSt.fnCRing CxSt.fnCAlg
open GlobalTheory.TrueGeo.CxSt
variable (C : CxSt F) (Y : Var F) (σ : F →+* ℂ) (Δ : Y.Dv) (m : C.Met Y σ Δ)
namespace GlobalTheory.TrueGeo.CxSt
theorem _root_.solution (f : C.FnC Y σ) (y : Pts Y σ) : 0 ≤ C.pn Y σ Δ m f y := by
  obtain rfl := C.eq_std
  exact Var.pn_nonneg
end GlobalTheory.TrueGeo.CxSt
