-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QDerivative.sub_raise_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:46:15.620837+00:00
-- url     : https://prove2.me/submissions/056325bf-2363-41cd-bacd-c98b64f997b3

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_ea.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConnectionOnDividedPowerBasis
import Theorems.hex_1a.hex_cf.Thm_GlobalTheory_CompanionTheory_QDerivative_map_mem_of_repr
import Theorems.hex_ca.hex_a6.Thm_GlobalTheory_CompanionTheory_QDerivative_shift_e
import Theorems.hex_c3.hex_45.Thm_GlobalTheory_CompanionTheory_QDerivative_raise_e
import Theorems.hex_2b.hex_ad.Thm_GlobalTheory_CompanionTheory_QDerivative_D_succ
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul


attribute [local simp] GlobalTheory.CompanionTheory.QDerivative.shift_e
attribute [local simp] GlobalTheory.CompanionTheory.QDerivative.raise_e

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QDerivative
variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
namespace GlobalTheory.CompanionTheory.QDerivative
theorem _root_.solution (e : Module.Basis ℕ B M) (J : Ideal B) (q : B) (ν : ℕ → B) (D : M →ₗ[B] M)
    (hqJ : q - 1 ∈ J) (hνJ : ∀ m, 2 ≤ m → ν m ∈ J) (hν1 : ν 1 = 1)
    (hD : ∀ k, D (e k) = (∑ i ∈ Finset.range k, q ^ i) • e k +
      ∑ m ∈ Finset.range k, (ν (m + 1) * q ^ (k - (m + 1))) • e (k - (m + 1))) (z : M) :
    ((D * shift e - 1) - raise e) z ∈ J • (⊤ : Submodule B M) := by
  have hqpow : ∀ i : ℕ, q ^ i - 1 ∈ J := by
    intro i
    have := sub_dvd_pow_sub_pow q 1 i
    rw [one_pow] at this
    exact Ideal.mem_of_dvd J this hqJ
  have hs : ∀ {c : B} (x : M), c ∈ J → c • x ∈ J • (⊤ : Submodule B M) :=
    fun x hc => Submodule.smul_mem_smul hc trivial
  refine map_mem_of_repr e _ _ z fun k => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have h : ((D * shift e - 1) - raise e) (e k) =
      (∑ i ∈ Finset.range (k + 1), (q ^ i - 1)) • e (k + 1) +
      (∑ m ∈ Finset.range k, (ν (m + 2) * q ^ (k - (m + 1))) • e (k - (m + 1)) +
        (q ^ k - 1) • e k) := by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, shift_e, raise_e, Module.End.one_apply,
      D_succ e q ν D hν1 hD k, Finset.sum_sub_distrib, sub_smul, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, one_smul]
    abel
  rw [h]
  refine Submodule.add_mem _ (hs _ (J.sum_mem fun i _ => hqpow i)) (Submodule.add_mem _ ?_ (hs _ (hqpow k)))
  exact Submodule.sum_mem _ fun m _ => hs _ (J.mul_mem_right _ (hνJ _ (by omega)))
end GlobalTheory.CompanionTheory.QDerivative
