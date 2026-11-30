-- Prove2me | solution 1 for UpperTheory.V.Loc.sc_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:35:30.900591+00:00
-- url     : https://prove2.me/submissions/007782eb-ab9d-4fde-bbfa-35ff37ec83ba

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_f8.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SmoothComplA
import Theorems.hex_3e.hex_18.Thm_UpperTheory_V_Loc_sc_max
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.Loc
namespace UpperTheory.V.Loc
theorem _root_.solution {O E R : Type} [CommRing O] [Field E] [Algebra O E] [CommRing R] [Algebra O R]
    (x : R →ₐ[O] O) (n : ℕ) (D : Fin n → (R →ₗ[O] E))
    (hD : ∀ i a b, D i (a * b) = algebraMap O E (x a) * D i b + algebraMap O E (x b) * D i a) :
    ∃ f : R →ₐ[O] MvPowerSeries (Fin n) E ⧸ maximalIdeal (MvPowerSeries (Fin n) E) ^ (0 + 2),
      ∀ a, f a = Ideal.Quotient.mk _ (MvPowerSeries.C (algebraMap O E (x a)) + ∑ i, MvPowerSeries.C (D i a) * MvPowerSeries.X i) := by
  have h1 : ∀ i, D i 1 = 0 := fun i => by simpa using hD i 1 1
  let L : R →ₗ[O] MvPowerSeries (Fin n) E :=
    { toFun := fun a => MvPowerSeries.C (algebraMap O E (x a)) + ∑ i, MvPowerSeries.C (D i a) * MvPowerSeries.X i
      map_add' := fun a b => by simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun c a => by
        simp only [map_smul, RingHom.id_apply]
        simp only [smul_eq_mul, map_mul, Algebra.smul_def, mul_add, Finset.mul_sum, mul_assoc,
          MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] }
  have hm : ∀ a, ∑ i, MvPowerSeries.C (D i a) * MvPowerSeries.X i ∈ maximalIdeal (MvPowerSeries (Fin n) E) :=
    fun a => (sc_max E n _).2 (by simp)
  refine ⟨AlgHom.ofLinearMap ((Ideal.Quotient.mkₐ O _).toLinearMap ∘ₗ L) ?_ fun a b => ?_, fun a => rfl⟩
  · simp [L, h1]
  · show Ideal.Quotient.mk _ (L (a * b)) = Ideal.Quotient.mk _ (L a) * Ideal.Quotient.mk _ (L b)
    rw [← map_mul, eq_comm, Ideal.Quotient.eq]
    have : L a * L b - L (a * b) = (∑ i, MvPowerSeries.C (D i a) * MvPowerSeries.X i) * (∑ i, MvPowerSeries.C (D i b) * MvPowerSeries.X i) := by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, hD, map_mul, map_add, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [this, zero_add, pow_two]
    exact Ideal.mul_mem_mul (hm a) (hm b)
end UpperTheory.V.Loc
