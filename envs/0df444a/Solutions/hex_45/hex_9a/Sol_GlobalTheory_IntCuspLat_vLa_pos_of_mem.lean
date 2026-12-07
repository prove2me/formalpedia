-- Prove2me | solution 1 for GlobalTheory.IntCuspLat.vLa_pos_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:14:26.373054+00:00
-- url     : https://prove2.me/submissions/628a4b11-1200-4bb0-99a2-901b2d2c160f

import Mathlib
import Definitions.hex_4d.hex_2d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_VdHLeNatAbs
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_af.hex_56.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortGeneratorPlaceValuationBoundProof
import Definitions.hex_99.hex_29.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortBoundOfTrivAt
import Definitions.hex_01.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LatticeTrivialAtPrimeIndicesAndUnits
import Definitions.hex_b3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsotropicGroupPrimaryDecomposition
import Definitions.hex_36.hex_53.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueTranslatedProductValuationBound
import Definitions.hex_03.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulNonnegOfShortRule
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt GlobalTheory.PlaceInt.ShortTriv
open GlobalTheory GlobalTheory.IntCuspLat
namespace GlobalTheory.IntCuspLat
theorem _root_.solution {K : Type} [Field K] [NumberField K] (la : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {ℓ : ℕ}
    (h0 : ℓ ≠ 0) (h : (ℓ : 𝓞 K) ∈ la.asIdeal) : 0 < vLa la (ℓ : K) := by
  have h1 : la.valuation K (algebraMap (𝓞 K) K (ℓ : 𝓞 K)) < 1 := (la.valuation_lt_one_iff_mem _).2 h
  rw [map_natCast] at h1
  have h2 : la.valuation K (ℓ : K) ≠ 0 := (Valuation.ne_zero_iff _).2 (by exact_mod_cast h0)
  have := (WithZero.log_lt_log h2 one_ne_zero).2 h1
  rw [WithZero.log_one] at this
  unfold vLa
  omega
end GlobalTheory.IntCuspLat
