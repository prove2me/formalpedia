-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.ContD_wdeg_phiX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:53:33.110849+00:00
-- url     : https://prove2.me/submissions/74d00eb9-c66c-4cd8-bedc-92ea63e65d75

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Theorems.hex_5e.hex_ce.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_ContD_map_phiX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
omit hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace PhiData
theorem _root_.solution : 1 ≤ wdeg (P.φ X) := by
  have hu0 : constantCoeff ((P.u).map (IsLocalRing.residue O)) ≠ 0 :=
    ((P.hu.map (PowerSeries.map (IsLocalRing.residue O))).map (constantCoeff (R := IsLocalRing.ResidueField O))).ne_zero
  have h1 : ((P.φ X).map (IsLocalRing.residue O)).order = (l : ℕ∞) := by
    rw [P.ContD_map_phiX, map_mul, map_pow, PowerSeries.map_X, PowerSeries.order_mul,
      PowerSeries.order_X_pow]
    have h2 : ((P.u).map (IsLocalRing.residue O)).order = 0 := by
      rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, PowerSeries.order_eq_nat]
      refine ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [h2, zero_add]
  show 1 ≤ ((P.φ X).map (IsLocalRing.residue O)).order.toNat
  rw [h1, ENat.toNat_coe]
  exact (Nat.Prime.one_lt Fact.out).le
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries
