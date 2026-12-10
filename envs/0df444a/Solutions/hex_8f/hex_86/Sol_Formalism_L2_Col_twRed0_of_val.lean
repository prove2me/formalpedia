-- Prove2me | solution 1 for Formalism.L2.Col.twRed0_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T11:18:36.372853+00:00
-- url     : https://prove2.me/submissions/641acafb-edc6-4450-8ee6-eb183b8eabdb

import Definitions.hex_cc.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTwTopQ
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_b7.hex_86.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HilbertNinetyNormOne
import Definitions.hex_8b.hex_e8.Def_Formalism_LocalToGlobal_Columns_ChainTwFrA
import Definitions.hex_b3.hex_c7.Def_Formalism_LocalToGlobal_Columns_DiagUnitMemAndNormalizesKOne
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E))
namespace Formalism.L2.Col
theorem _root_.solution {w : E} (hw : P.valuation E w < 1) : IntAt P w ∧ redP P w = 0 := by
  classical
  obtain ⟨x, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) w
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hsE : algebraMap (𝓞 E) E s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  obtain ⟨m, hm⟩ : ∃ m : ℕ, P.intValuation s = WithZero.exp (-(m : ℤ)) :=
    ⟨_, P.intValuation_if_neg hs0⟩
  obtain ⟨J, hJ⟩ := (P.intValuation_le_pow_iff_dvd s m).mp hm.le
  have hJP : ¬ J ≤ P.asIdeal := by
    intro hle
    have h2 : P.asIdeal ^ (m + 1) ∣ Ideal.span {s} := by
      rw [hJ, pow_succ]
      exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hle)
    have h3 := (P.intValuation_le_pow_iff_dvd s (m + 1)).mpr h2
    rw [hm, WithZero.exp_le_exp] at h3
    push_cast at h3
    omega
  obtain ⟨t, htJ, htP⟩ := SetLike.not_le_iff_exists.mp hJP
  have htE : algebraMap (𝓞 E) E t ≠ 0 := by
    have ht0 : t ≠ 0 := fun h => htP (h ▸ P.asIdeal.zero_mem)
    rwa [Ne, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 E) E)]
  have hx : x ∈ P.asIdeal ^ m := by
    rw [← P.intValuation_le_pow_iff_mem, ← hm, ← HeightOneSpectrum.valuation_of_algebraMap (K := E),
      ← HeightOneSpectrum.valuation_of_algebraMap (K := E)]
    change P.valuation E (algebraMap (𝓞 E) E x) ≤ P.valuation E (algebraMap (𝓞 E) E s)
    have e : algebraMap (𝓞 E) E x = (algebraMap (𝓞 E) E x / algebraMap (𝓞 E) E s) * algebraMap (𝓞 E) E s := by
      field_simp
    rw [e, map_mul]
    exact mul_le_of_le_one_left' hw.le
  have hxt : x * t ∈ Ideal.span {s} := by
    rw [hJ]
    exact Ideal.mul_mem_mul hx htJ
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hxt
  have hz' : algebraMap (𝓞 E) E x / algebraMap (𝓞 E) E s = algebraMap (𝓞 E) E z / algebraMap (𝓞 E) E t := by
    rw [div_eq_div_iff hsE htE, ← map_mul, ← map_mul, ← hz, mul_comm]
  have hrel : algebraMap (𝓞 E) E t * (algebraMap (𝓞 E) E x / algebraMap (𝓞 E) E s) = algebraMap (𝓞 E) E z := by
    rw [hz']
    field_simp
  have ht1 : P.valuation E (algebraMap (𝓞 E) E t) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.mpr htP
  have hzP : z ∈ P.asIdeal := by
    rw [← P.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := E)]
    change P.valuation E (algebraMap (𝓞 E) E z) < 1
    rw [← hrel, map_mul, ht1, one_mul]
    exact hw
  refine ⟨⟨z, t, htP, hrel⟩, redP_eq P htP hrel ?_⟩
  rw [mul_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
  exact hzP
end Formalism.L2.Col
