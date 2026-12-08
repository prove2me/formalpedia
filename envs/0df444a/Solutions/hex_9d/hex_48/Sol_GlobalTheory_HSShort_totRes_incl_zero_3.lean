-- Prove2me | solution 3 for GlobalTheory.HSShort.totRes_incl_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:15:10.700332+00:00
-- url     : https://prove2.me/submissions/d61a1226-1f06-468c-9f92-72bd37f511ff

import Mathlib
import Definitions.hex_c7.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InclEquiv
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_5f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToOneOfStalkMap
import Definitions.hex_da.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelDegreeZeroResiduesRangeEqTop
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open GlobalTheory.HSShort GlobalTheory.HSChoice MvPolynomial
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HSShort
theorem solution {K : Type} [Field K] [NumberField K] {X : Data K} {s : Fin X.D → Fin X.N → K} {hs : X.IsGood s} {δ : ℕ}
    (Co : Coord X.toGeo hs δ) (x : X.V 0) : totRes Co (incl X 0 x) = Co.ev 0 (hs.res 0 x.1) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold totRes; try unfold incl; try unfold Co.ev; first | rfl | simp_all | ring | omega | grind | aesop)
