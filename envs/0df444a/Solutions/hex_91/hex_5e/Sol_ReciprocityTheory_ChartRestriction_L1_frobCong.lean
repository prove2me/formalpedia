-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.frobCong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:49:50.600198+00:00
-- url     : https://prove2.me/submissions/25df95d0-141e-4351-8e87-44dc52a6da6c

import Mathlib
import Definitions.hex_dd.hex_44.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGDefs
import Definitions.hex_14.hex_6b.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGBasic
import Definitions.hex_1c.hex_66.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModPrincNorm
import Definitions.hex_44.hex_59.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_IsIntegralOfRoot
import Definitions.hex_51.hex_63.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModLatTau
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_06.hex_f5.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModCMPoint
import Definitions.hex_2d.hex_ec.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModVanish
import Definitions.hex_d9.hex_de.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModFrobSer
import Definitions.hex_7a.hex_a8.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModKronPt
import Definitions.hex_0f.hex_bf.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModFrobCong
import Theorems.hex_0f.hex_e0.Thm_ReciprocityTheory_ChartRestriction_L1_natCard_mem
import Theorems.hex_89.hex_2f.Thm_ReciprocityTheory_ChartRestriction_L1_Gm_vanish
import Theorems.hex_35.hex_f0.Thm_ReciprocityTheory_ChartRestriction_L1_cmPoint
import Theorems.hex_75.hex_8b.Thm_ReciprocityTheory_ChartRestriction_L1_exists_Om
import Theorems.hex_2c.hex_5b.Thm_ReciprocityTheory_ChartRestriction_L1_jInv_eq_jT
import Theorems.hex_cc.hex_a9.Thm_ReciprocityTheory_ChartRestriction_L1_kronPt
import Theorems.hex_ad.hex_3a.Thm_ReciprocityTheory_ChartRestriction_L1_latTau
import Theorems.hex_91.hex_b1.Thm_ReciprocityTheory_ChartRestriction_L1_mem_of_isIntegral
import Theorems.hex_c1.hex_3d.Thm_ReciprocityTheory_ChartRestriction_L1_one_sub_zeta_pow
import Theorems.hex_52.hex_f0.Thm_ReciprocityTheory_ChartRestriction_L1_princ_form
import Theorems.hex_fc.hex_b3.Thm_ReciprocityTheory_ChartRestriction_L1_zetaC_isPrimitiveRoot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical UpperHalfPlane
open NumberField IsDedekindDomain Formalism.L2.Th1.CM Neutral.HilbertClassField
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution {d : ℕ} {L : PeriodPair} (hsf : Squarefree d) (hd : d % 4 = 3) (hL : HasCMBy d L)
    (x : Om d) (hx : (x : ℂ) = jInv L) (A : ValuationSubring (Om d)) (v : HeightOneSpectrum (𝓞 (KQ d)))
    (hA : LiesAbove A v) (hp : (Nat.card (𝓞 (KQ d) ⧸ v.asIdeal)).Prime)
    (hv : ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ = 1) :
    x ^ Nat.card (𝓞 (KQ d) ⧸ v.asIdeal) - x ∈ A.nonunits := by
  set N := Nat.card (𝓞 (KQ d) ⧸ v.asIdeal) with hN
  have hd0 : 0 < d := by omega
  obtain ⟨c, τ, hτ⟩ := latTau L
  have hj : jInv L = jT τ := jInv_eq_jT hτ
  obtain ⟨a, b, hab⟩ := princ_form hsf hd v hv
  obtain ⟨A', B', C', D', h1, h2, h3⟩ := cmPoint hd0 hL hτ a b
  have hG : Gm N τ = 0 := by
    apply Gm_vanish hp.pos τ A' B' C' D'
    · linarith
    · rw [← h1, h2]
      ring
  obtain ⟨r, hr, hrel⟩ := kronPt hp hG
  obtain ⟨r0, hr0m, hr0⟩ := one_sub_zeta_pow hp
  have hzint : IsIntegral ℤ (zetaC N) := (zetaC_isPrimitiveRoot hp.ne_zero).isIntegral hp.pos
  have hr0int : IsIntegral ℤ r0 := by
    have hle : Rm N ≤ (integralClosure ℤ ℂ).toSubring :=
      Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hzint)
    exact hle hr0m
  obtain ⟨r', hr'c, hr'i⟩ := exists_Om d hr
  obtain ⟨r0', hr0'c, hr0'i⟩ := exists_Om d hr0int
  have hC : (((x ^ N - x) ^ (2 * N) : Om d) : ℂ) = (((N : Om d) * r0' * r' ^ N : Om d) : ℂ) := by
    push_cast
    rw [hr'c, hr0'c, hx, hj, pow_mul, hrel, mul_pow, hr0]
  have hEq : (x ^ N - x) ^ (2 * N) = (N : Om d) * r0' * r' ^ N := Subtype.ext hC
  have hNu := natCard_mem hA
  rw [ValuationSubring.mem_nonunits_iff] at hNu ⊢
  have hv1 : A.valuation r0' ≤ 1 := (A.valuation_le_one_iff _).mpr (mem_of_isIntegral A hr0'i)
  have hv2 : A.valuation r' ≤ 1 := (A.valuation_le_one_iff _).mpr (mem_of_isIntegral A hr'i)
  have hv3 : A.valuation ((x ^ N - x) ^ (2 * N)) < 1 := by
    rw [hEq, map_mul, map_mul, map_pow]
    exact mul_lt_one_of_lt_of_le (mul_lt_one_of_lt_of_le hNu hv1) (pow_le_one' hv2 _)
  by_contra hcon
  rw [map_pow] at hv3
  exact absurd hv3 (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp hcon) _))
end ReciprocityTheory.ChartRestriction.L1
