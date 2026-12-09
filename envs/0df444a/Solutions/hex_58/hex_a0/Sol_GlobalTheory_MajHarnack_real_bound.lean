-- Prove2me | solution 1 for GlobalTheory.MajHarnack.real_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T00:04:04.162083+00:00
-- url     : https://prove2.me/submissions/ca5dedc5-cc2e-4619-a285-3d9385b68683

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_73.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlane
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Matrix
open GlobalTheory GlobalTheory.MajHarnack
namespace GlobalTheory.MajHarnack
theorem _root_.solution {a b p q ρ d m s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hρ : 0 ≤ ρ) (hd : 0 ≤ d) (hm : 0 < m) (hρd : ρ ^ 2 * (d + 4 * m) = d) (hba : b ≤ ρ * a)
    (hs : s = a ^ 2 - b ^ 2) (hs' : s ≤ p * a + q * b) :
    2 * s - (p ^ 2 - q ^ 2) ≤ (2 + d / m) * (p ^ 2 + q ^ 2) := by
  have hk : 0 < 1 - ρ ^ 2 := by
    by_contra h
    nlinarith
  have hK : 2 + d / m = 2 * (1 + ρ ^ 2) / (1 - ρ ^ 2) := by
    field_simp
    nlinarith
  have h1 : s ≤ 2 * a * (p + ρ * q) - (1 - ρ ^ 2) * a ^ 2 := by
    have : b ^ 2 ≤ (ρ * a) ^ 2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left hba hq]
  have h2 : (1 - ρ ^ 2) * s ≤ (p + ρ * q) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hk.le, sq_nonneg ((1 - ρ ^ 2) * a - (p + ρ * q))]
  rw [hK, div_mul_eq_mul_div, le_div_iff₀ hk]
  nlinarith [mul_nonneg hρ (sq_nonneg (p - q)), mul_nonneg (sq_nonneg (1 - ρ)) (add_nonneg (sq_nonneg p) (sq_nonneg q))]
end GlobalTheory.MajHarnack
