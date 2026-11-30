-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QDerivative.mul_shift_mem_grade
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:29:40.161893+00:00
-- url     : https://prove2.me/submissions/d725ace6-2657-4af6-9fbc-c1ff68e31b09

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_ea.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConnectionOnDividedPowerBasis
import Theorems.hex_1a.hex_cf.Thm_GlobalTheory_CompanionTheory_QDerivative_map_mem_of_repr
import Theorems.hex_52.hex_c4.Thm_GlobalTheory_CompanionTheory_QDerivative_smul_mem_grade
import Theorems.hex_ca.hex_a6.Thm_GlobalTheory_CompanionTheory_QDerivative_shift_e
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

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Polynomial DividedPowers GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QDerivative
variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
namespace GlobalTheory.CompanionTheory.QDerivative
theorem _root_.solution (e : Module.Basis ℕ B M) (I : ℕ → Ideal B) (q : B) (ν : ℕ → B)
    (D : M →ₗ[B] M) (hmul : ∀ a c, I a * I c ≤ I (a + c)) (hanti : ∀ a c, a ≤ c → I c ≤ I a)
    (hνI : ∀ m, ν (m + 1) ∈ I m)
    (hD : ∀ k, D (e k) = (∑ i ∈ Finset.range k, q ^ i) • e k +
      ∑ m ∈ Finset.range k, (ν (m + 1) * q ^ (k - (m + 1))) • e (k - (m + 1)))
    (r : ℕ) (z : M) (hz : z ∈ grade e I r) : (D * shift e) z ∈ grade e I r := by
  refine map_mem_of_repr e _ _ z fun k => ?_
  have ha := hz k
  generalize e.repr z k = a at ha
  rw [map_smul, Module.End.mul_apply, shift_e, hD (k + 1), smul_add, Finset.smul_sum, smul_smul]
  refine Submodule.add_mem _ (smul_mem_grade e I r _ ?_) (Submodule.sum_mem _ fun m hm => ?_)
  · exact hanti _ _ (by omega) (Ideal.mul_mem_right _ _ ha)
  · rw [smul_smul]
    refine smul_mem_grade e I r _ ?_
    rw [← mul_assoc]
    refine Ideal.mul_mem_right _ _ ?_
    have hm' : m < k + 1 := Finset.mem_range.mp hm
    exact hanti _ _ (by omega) (hmul _ _ (Ideal.mul_mem_mul ha (hνI m)))
end GlobalTheory.CompanionTheory.QDerivative
