-- Prove2me | solution 1 for GlobalTheory.T.factor_depth_bounded_odd_inert_prime_cmType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:17:22.443712+00:00
-- url     : https://prove2.me/submissions/df2f605e-4662-4ac9-921e-94dfe203ede6

import Mathlib
import Definitions.hex_2c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorDepthBoundedOddInertPrimeCmType
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_7c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorDepthBoundedOddInertPrimeCmTypeStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_ff.hex_2b.Thm_GlobalTheory_RefSum_facBetween_fine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.RefSum
open GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes (IsIntHom IsOrbit FrobOnType embX primeBelow SplitInK InertInK)
open GlobalTheory.IndefiniteRowSideFullHecke.BigBlockCharacters (HasChars)
open GlobalTheory.IndefiniteRowSideFullHecke.FactorDepthInertBounds (boundAll boundInert boundFine)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), ∀ (p : ℕ) [Fact p.Prime] (la : PointsOfFlagModel.abelian₂ p c), p ≠ 2 → ¬ (p : ℤ) ∣ discr E → InertInK H p → ∀ (f : Lt1 Dw) (k : ℕ), InPsi H f.1 → 1 ≤ k → ∃ A B : ℝ, FacBetween Xo la f k A B ∧ B - A ≤ boundFine p (Dw.p + Dw.q) Dw.q (rk f) k := by
  first | exact @GlobalTheory.RefSum.facBetween_fine | exact GlobalTheory.RefSum.facBetween_fine | (intros; apply GlobalTheory.RefSum.facBetween_fine <;> assumption)
end _root_.GlobalTheory.T
