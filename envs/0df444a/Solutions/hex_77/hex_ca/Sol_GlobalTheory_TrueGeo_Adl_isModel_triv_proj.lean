-- Prove2me | solution 1 for GlobalTheory.TrueGeo.Adl.isModel_triv_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:56:01.115046+00:00
-- url     : https://prove2.me/submissions/05e544f7-4980-462f-b051-61c737dee0bc

import Mathlib
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Theorems.hex_3c.hex_3a.Thm_GlobalTheory_TrueGeo_Adl_Induced_twist_fin
import Theorems.hex_31.hex_f3.Thm_GlobalTheory_TrueGeo_Adl_induced_triv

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
open Base
open GlobalTheory.TrueGeo.Adl
variable {C : CxSt F} {Y : Var F} {A : Adl C Y} {M : Model Y} {L : HermLB M.p} {k : ℕ+}
  {cf : HeightOneSpectrum (𝓞 F) → ℝ}
namespace GlobalTheory.TrueGeo.Adl
theorem _root_.solution (C : CxSt F) (n : ℕ) {c : HeightOneSpectrum (𝓞 F) → ℝ} (hc : (Function.support c).Finite)
    (j : ℕ+) : (((triv C (proj F n)).twist 0 c).divide j).IsModel :=
  IsModel.divide ⟨_, _, _, _, (induced_triv C (Model.pspace F n)).twist_fin hc⟩ j
end GlobalTheory.TrueGeo.Adl
