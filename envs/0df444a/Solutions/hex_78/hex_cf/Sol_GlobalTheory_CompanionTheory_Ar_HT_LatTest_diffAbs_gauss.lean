-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.LatTest.diffAbs_gauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:37:10.006421+00:00
-- url     : https://prove2.me/submissions/1e33a9ce-ff7c-4090-9e6a-699302e4fb7d

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_ac.hex_71.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_EigProjRegNeZero
import Theorems.hex_13.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatTest_diffAbs_of_span
import Theorems.hex_69.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_diffAbs_of_span
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.LatTest
open Module NumberField TensorProduct
variable {A : Type} [CommRing A] {K : Type} [Field K] [Algebra A K]
  {V : Type} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
  {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CompanionTheory.Ar.HT.LatTest
theorem _root_.solution [IsCyclotomicExtension {4} ℚ E] (v : Valuation K NNReal) (σ : E →+* K) :
    diffAbs v σ = v 2 := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ E
  have hadj := IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ
  have hQ : Algebra.adjoin ℚ {algebraMap (𝓞 E) E hζ.toInteger} = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have h := conductor_mul_differentIdeal ℤ ℚ E hζ.toInteger hQ
  have hm : minpoly ℤ hζ.toInteger = Polynomial.X ^ 2 + 1 := by
    rw [← minpoly.algebraMap_eq (RingOfIntegers.coe_injective (K := E)) hζ.toInteger]
    change minpoly ℤ (IsCyclotomicExtension.zeta 4 ℚ E) = _
    rw [← Polynomial.cyclotomic_eq_minpoly hζ (by norm_num)]
    have := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (p := 2) (n := 1) Nat.prime_two
    norm_num [Finset.sum_range_succ] at this
    rw [this]; ring
  rw [conductor_eq_top_of_adjoin_eq_top hadj, Ideal.top_mul, hm] at h
  rw [diffAbs_of_span v σ h]
  have h4 : v (σ (IsCyclotomicExtension.zeta 4 ℚ E)) = 1 := by
    have : v (σ (IsCyclotomicExtension.zeta 4 ℚ E)) ^ 4 = 1 := by
      rw [← map_pow, ← map_pow, hζ.pow_eq_one, map_one, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).1 this
  have h5 : ((Polynomial.aeval hζ.toInteger (Polynomial.derivative (Polynomial.X ^ 2 + 1 : Polynomial ℤ)) : 𝓞 E) : E)
      = 2 * IsCyclotomicExtension.zeta 4 ℚ E := by
    simp; norm_num; rw [map_ofNat, map_ofNat]; rfl
  rw [h5, map_mul, map_mul, h4, mul_one, map_ofNat]
end GlobalTheory.CompanionTheory.Ar.HT.LatTest
