-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pow_div_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:10:46.172422+00:00
-- url     : https://prove2.me/submissions/d8960162-4bb6-4244-8a76-6c10e80a9c22

import Definitions.hex_5d.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestBlockForm
import Definitions.hex_44.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Kummer
import Theorems.hex_9d.hex_d0.Thm_Formalism_MainNotions_ColumnSystems_Pf_natCast_unit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {O K : Type*} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] {p : ℕ} (hp : p.Prime)
    (hpO : ¬ IsUnit (p : O)) (hK : (p : K) ≠ 0) {M E : ℕ} (hM : M ≠ 0) (hE : M.factorization p ≤ E) :
    ∃ y : O, (p : K) ^ E / (M : K) = algebraMap O K y := by
  obtain ⟨u, hu⟩ := natCast_unit hpO (n := M / p ^ M.factorization p)
    ((Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_ordCompl hp hM))))
  refine ⟨(p : O) ^ (E - M.factorization p) * ((u⁻¹ : Oˣ) : O), ?_⟩
  have hMe : (M : K) = (p : K) ^ M.factorization p * algebraMap O K (u : O) := by
    rw [hu, map_natCast, ← Nat.cast_pow, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]
  have hu0 : algebraMap O K (u : O) * algebraMap O K ((u⁻¹ : Oˣ) : O) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hu1 : algebraMap O K (u : O) ≠ 0 := left_ne_zero_of_mul_eq_one hu0
  rw [hMe, map_mul, map_pow, map_natCast, div_eq_iff (mul_ne_zero (pow_ne_zero _ hK) hu1)]
  calc (p : K) ^ E = (p : K) ^ (E - M.factorization p) * (p : K) ^ M.factorization p := by
        rw [← pow_add, Nat.sub_add_cancel hE]
    _ = _ := by
        linear_combination (-(p : K) ^ (E - M.factorization p) * (p : K) ^ M.factorization p) * hu0
end Formalism.MainNotions.ColumnSystems.Pf
