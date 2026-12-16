-- Prove2me | solution 1 for GlobalTheory.CompHS.FinFr.abs_add_le_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:29:34.060875+00:00
-- url     : https://prove2.me/submissions/f3c25e43-0857-4b60-a0e3-6c8a48baea66

import Mathlib
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameAfterExtIffAnd
import Definitions.hex_dd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModuliPointIntegralFrameAfterFiniteExtension
import Definitions.hex_40.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFrameExtensionOfRankZeroSignature
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Theorems.hex_c2.hex_0d.Thm_Formalism_L2_Pj_nval_add
import Theorems.hex_0d.hex_d7.Thm_Formalism_L2_Pj_nval_ne_bot
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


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
variable {K : Type} [Field K] [NumberField K] [Algebra c.F K]
open GlobalTheory.CompHS.FinFr
variable {y : FrPt Xo c K} {v : FinitePlace K} (F : FinFr y v)
namespace GlobalTheory.CompHS.FinFr
theorem _root_.solution (a b : F.T.Fr) : F.abs (a + b) ≤ max (F.abs a) (F.abs b) :=
  le_max_iff.2 ((min_le_iff.1 (nval_add (V := F.T.V) F.e a b)).imp (nrmOf_anti _ (nval_ne_bot _ _))
    (nrmOf_anti _ (nval_ne_bot _ _)))
end GlobalTheory.CompHS.FinFr
