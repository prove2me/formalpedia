-- Prove2me | solution 1 for GlobalTheory.TrueGeo.Adl.nefFib_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:56:03.913478+00:00
-- url     : https://prove2.me/submissions/92639b0c-1184-429d-b758-2fc74e6b52f0

import Mathlib
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Theorems.hex_31.hex_f3.Thm_GlobalTheory_TrueGeo_Adl_induced_triv
import Theorems.hex_66.hex_e3.Thm_GlobalTheory_HermLB_isNef_triv
import Theorems.hex_55.hex_0c.Thm_GlobalTheory_isNef_triv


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
theorem _root_.solution (C : CxSt F) (M : Model Y) : (triv C Y).NefFib :=
  ⟨_, _, _, _, induced_triv C M, (HermLB.isNef_triv _ 0).vertical⟩
end GlobalTheory.TrueGeo.Adl
