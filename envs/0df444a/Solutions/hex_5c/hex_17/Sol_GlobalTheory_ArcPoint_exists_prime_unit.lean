-- Prove2me | solution 1 for GlobalTheory.ArcPoint.exists_prime_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:01:10.708018+00:00
-- url     : https://prove2.me/submissions/62957056-2fc8-4186-af94-b9791ff53b12

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_e2.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFieldOfValues
import Definitions.hex_69.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcTorsionValuesNormsIntegralPositive
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQT
import Definitions.hex_e6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePointsStatement
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcSeriesIntegralAlgebraicOverPowerSeriesStatement
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsObjectWithThetaPointOfDegenerationSeriesStatement
import Definitions.hex_ca.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPointsAllPrimePowerLevelsOfSingleObjectStatement
import Definitions.hex_94.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PowerSeriesAlgebraicClosureCompatibleStatement
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FullTorsionPolarizedCMObjectExtendsAlgClosedStatement
import Definitions.hex_0a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FullTorsionObjectExistsUniqueModuliPointStatement
import Definitions.hex_05.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsExtendValuation
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.ArcPoint
namespace GlobalTheory.ArcPoint
theorem _root_.solution (O : Type) [CommRing O] [IsLocalRing O] {d : ℕ} (hd : d ≠ 0) :
    ∃ n : ℕ, n.Prime ∧ Odd n ∧ IsUnit (n : O) ∧ ¬ n ∣ d := by
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (d + 3)
  obtain ⟨q, hq, qp⟩ := Nat.exists_infinite_primes (p + 1)
  have key : ∀ n : ℕ, n.Prime → d + 3 ≤ n → IsUnit (n : O) → ∃ n : ℕ, n.Prime ∧ Odd n ∧ IsUnit (n : O) ∧ ¬ n ∣ d :=
    fun n hn h hu => ⟨n, hn, hn.odd_of_ne_two (by omega), hu, fun h' => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) h'; omega⟩
  obtain ⟨a, b, hab⟩ : IsCoprime (p : O) (q : O) :=
    Nat.Coprime.cast ((Nat.coprime_primes pp qp).2 (by omega))
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab with h | h
  · exact key p pp hp (isUnit_of_mul_isUnit_right h)
  · exact key q qp (by omega) (isUnit_of_mul_isUnit_right h)
end GlobalTheory.ArcPoint
