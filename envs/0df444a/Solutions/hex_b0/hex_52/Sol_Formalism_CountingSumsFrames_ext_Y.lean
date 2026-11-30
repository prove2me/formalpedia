-- Prove2me | solution 1 for Formalism.CountingSumsFrames.ext_Y
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T23:05:57.873151+00:00
-- url     : https://prove2.me/submissions/6084c25a-7dc3-4d3e-b631-6510435a1ded

import Definitions.hex_2a.hex_c1.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_WeightSpaceDimensionMonotone
import Definitions.hex_1a.hex_39.Def_Formalism_PolynomialDimension_MultinomialDepth_MonoCount
import Theorems.hex_45.hex_40.Thm_Formalism_CountingSumsFrames_ext_eq_sum
import Theorems.hex_ea.hex_c0.Thm_Formalism_CountingSumsFrames_isL_monomial_ltr
import Theorems.hex_a5.hex_a4.Thm_Formalism_CountingSumsFrames_killL_of_isL
import Theorems.hex_24.hex_fe.Thm_Formalism_CountingSumsFrames_isF_of_polLz
import Theorems.hex_02.hex_df.Thm_Formalism_CountingSumsFrames_mul_ltr_pol
import Theorems.hex_3a.hex_43.Thm_Formalism_CountingSumsFrames_ext_glAct
import Theorems.hex_06.hex_c7.Thm_Formalism_CountingSumsFrames_ext_wh
import Theorems.hex_a6.hex_4e.Thm_Formalism_CountingSumsFrames_slc_C
import Theorems.hex_21.hex_a3.Thm_Formalism_GM_DimensionMonotonicity_ycond_mul_B
import Theorems.hex_52.hex_ec.Thm_Formalism_GM_DimensionMonotonicity_ycond_of_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CountingSumsFrames
open MvPolynomial Finset Formalism.GM.DimensionMonotonicity Formalism.GM.M
variable {p : ℕ} [Fact p.Prime] {N r : ℕ}
namespace Formalism.CountingSumsFrames
theorem _root_.solution [NeZero r] (L : Letters N) (j0 : ℕ) {q : ℕ} (J : Fin q → ℕ) (M : Fin q → WithTop ℤ)
    (φ : MvPolynomial (Fin N × Fin r) ℚ_[p] →ₗ[ℚ_[p]] MvPolynomial (Fin N × Fin r) ℚ_[p])
    (hφ1 : ∀ c d x, φ (glAct p L j0 c d x) = glAct p L j0 c d (φ x))
    (hφw : ∀ ν x, x ∈ weightedHomogeneousSubmodule ℚ_[p] (wv L j0) ν → φ x ∈ weightedHomogeneousSubmodule ℚ_[p] (wv L j0) ν)
    (hφP : ∀ x, φ x ∈ Pol p r (Lz L j0)) (hφC : ∀ x ∈ Cset p L j0 J M, φ x ∈ Cset p L j0 J M) :
    ∀ x ∈ Y p L J M, ext (fsj N r j0) φ x ∈ Y p L J M := by
  classical
  intro x hx
  obtain ⟨hxP, hxY⟩ := Submodule.mem_inf.mp hx
  have hφF : ∀ x, IsF (fsj N r j0) (φ x) := fun x => isF_of_polLz L j0 (hφP x)
  have hsum := ext_eq_sum (fsj N r j0) φ x (x.support.image (ltr (fsj N r j0)))
    (fun m hm => Finset.mem_image_of_mem _ hm)
  refine Submodule.mem_inf.mpr ⟨?_, (Submodule.mem_iInf _).mpr fun k => ?_⟩
  · rw [hsum]
    refine Submodule.sum_mem _ fun m hm => ?_
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hm
    exact mul_ltr_pol L j0 (hφP _) (((MvPolynomial.mem_restrictSupport_iff ℚ_[p]).mp hxP) hm')
  · by_cases hk : J k < j0
    · rw [hsum]
      refine Submodule.sum_mem _ fun m hm => ?_
      obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hm
      have h1 := (Submodule.mem_iInf _).mp (Submodule.mem_inf.mp (hφC _ (slc_C L j0 J M hx (ltr (fsj N r j0) m')))).2 k
      rw [Mup, if_pos hk] at h1
      rw [mul_comm]
      exact ycond_mul_B L (le_of_lt hk) (M k) (killL_of_isL le_rfl (isL_monomial_ltr _ m' 1)) _ h1
    · have hJ : j0 ≤ J k := by omega
      exact ycond_of_comm L (J k) (M k) (ext (fsj N r j0) φ) (ext_glAct L hJ φ hφ1 hφF)
        (fun ν F hF => ext_wh L hJ φ hφw hφF ν F hF) x ((Submodule.mem_iInf _).mp hxY k)
end Formalism.CountingSumsFrames
