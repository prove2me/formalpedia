-- Prove2me | solution 1 for GlobalTheory.CompHS.InfFr.mem_framesOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:03:28.052671+00:00
-- url     : https://prove2.me/submissions/0db6ac4f-0261-4056-9b43-b51a879fc81f

import Mathlib
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameAfterExtIffAnd
import Definitions.hex_dd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModuliPointIntegralFrameAfterFiniteExtension
import Definitions.hex_40.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFrameExtensionOfRankZeroSignature
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Theorems.hex_34.hex_73.Thm_GlobalTheory_CompHS_Reframes_liesOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CompHS
open NumberField IsDedekindDomain TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.AllWt GlobalTheory.FlagTan
open scoped ENNReal Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {K : Type} [Field K] [Algebra c.F K] {r : ℕ}
variable {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {y : FrPt Xo c K} {τ : K →+* ℂ}
open GlobalTheory.CompHS.InfFr
variable (F : InfFr U y τ) (x : ℝ)
namespace GlobalTheory.CompHS.InfFr
theorem _root_.solution {Z : Comp Xo c} (hy : LiesOn Z y) : F.pt ∈ framesOn (U (baseEmb c τ)) Z :=
  ⟨F.z.2, F.tri.liesOn hy⟩
end GlobalTheory.CompHS.InfFr
