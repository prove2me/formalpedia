-- Prove2me | solution 1 for GlobalTheory.FlagZ.flagPt_mul_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:15:59.331839+00:00
-- url     : https://prove2.me/submissions/b43ca222-caed-4040-b688-b143f54d7bbc

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_5a.hex_55.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_FlatImageOfOverFractionFieldOfValuationRing
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Theorems.hex_25.hex_d8.Thm_GlobalTheory_FlagZ_flagPt_mul
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic
open GlobalTheory GlobalTheory.FlagZ
open GlobalTheory.FlagPoly GlobalTheory.ArInt Formalism.DegreeFormula
variable (ι : Type) [Fintype ι] (N : ℕ)
variable {ι N}
namespace GlobalTheory.FlagZ
theorem _root_.solution {A : Type} [CommRing A] (g b : ι → GL (Fin N) A)
    (hb : ∀ τ, (b τ).1.BlockTriangular id) :
    flagPt (Prod.fst : ι × Fin (N + 1) → ι) Prod.snd (g * b) = flagPt Prod.fst Prod.snd g :=
  flagPt_mul _ _ g b fun k _ _ h₁ h₂ => hb k.1 (h₁.trans_le h₂)
end GlobalTheory.FlagZ
