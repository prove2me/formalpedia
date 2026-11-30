-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration.cancel_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:56:31.773653+00:00
-- url     : https://prove2.me/submissions/941daf47-24f4-4754-b11c-4a4fb8288b14

import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Definitions.hex_c2.hex_98.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DivAddLogbLeEightMulErrorScale
import Definitions.hex_c8.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairXIff
import Theorems.hex_65.hex_ab.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeFiltration_mem_pair_X_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace ArcLengthThreeFiltration
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
private theorem exists_unit_natCast_eq_mul_uniformizer_pow_eO {l : ℕ} {ϖ : O} (hϖ : Irreducible ϖ) (hl0 : (l : O) ≠ 0) :
    ∃ u : Oˣ, (l : O) = ↑u * ϖ ^ eO (O := O) l := by
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hl0 hϖ
  have hl' : (l : O) = ↑u⁻¹ * ϖ ^ n := by
    rw [← hu, mul_comm (l : O), ← mul_assoc, Units.inv_mul, one_mul]
  have he : eO (O := O) l = n := by
    unfold eO
    rw [IsDiscreteValuationRing.addVal_def (l : O) u⁻¹ hϖ n hl']
    simp
  exact ⟨u⁻¹, by rw [he]; exact hl'⟩
end ArcLengthThreeFiltration
end Formalism.MainNotions.N.FrobeniusPowerSeries
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration
theorem _root_.solution {l : ℕ} [Fact l.Prime] {ϖ : O} (hϖ : Irreducible ϖ) (hl0 : (l : O) ≠ 0) (k s B : ℕ)
    (hks : k ≤ s) (f : O⟦X⟧)
    (h : C (l : O) ^ k * f ∈ Ideal.span {C ϖ ^ (eO (O := O) l * s), (X : O⟦X⟧) ^ B}) :
    f ∈ Ideal.span {C ϖ ^ (eO (O := O) l * (s - k)), (X : O⟦X⟧) ^ B} := by
  obtain ⟨u, hu⟩ := exists_unit_natCast_eq_mul_uniformizer_pow_eO hϖ hl0
  rw [← map_pow] at h ⊢
  rw [mem_pair_X_iff] at h ⊢
  intro j hj
  have hj' := h j hj
  rw [← map_pow, PowerSeries.coeff_C_mul, hu] at hj'
  have hpow : ϖ ^ (eO (O := O) l * s) = ϖ ^ (eO (O := O) l * (s - k)) * ϖ ^ (eO (O := O) l * k) := by
    rw [← pow_add, ← mul_add, Nat.sub_add_cancel hks]
  have hrw : ((u : O) * ϖ ^ eO (O := O) l) ^ k * coeff j f =
      (((u ^ k : Oˣ) : O) * coeff j f) * ϖ ^ (eO (O := O) l * k) := by
    rw [Units.val_pow_eq_pow_val, mul_pow, ← pow_mul]
    ring
  rw [hpow, hrw] at hj'
  have hne : ϖ ^ (eO (O := O) l * k) ≠ 0 := pow_ne_zero _ hϖ.ne_zero
  exact Units.dvd_mul_left.mp ((mul_dvd_mul_iff_right hne).mp hj')
end Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration
