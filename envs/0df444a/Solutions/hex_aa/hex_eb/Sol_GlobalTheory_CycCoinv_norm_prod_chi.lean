-- Prove2me | solution 1 for GlobalTheory.CycCoinv.norm_prod_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T16:12:02.094874+00:00
-- url     : https://prove2.me/submissions/90a5642f-2bf0-46da-a4ed-911087dcde84

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_0a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplex
import Definitions.hex_f0.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicNormZpowSubOnePadicValInt
import Definitions.hex_40.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDecompositionCompletedCyclotomicIntegersStatement
import Definitions.hex_34.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormZpowSubOneLeTer
import Definitions.hex_cd.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalProdEqZeroHodgeTateCyclotomicFrameStatement
import Definitions.hex_ee.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionCoinvariantsTwistedCyclotomicGenerator
import Theorems.hex_18.hex_57.Thm_GlobalTheory_CycCoinv_norm_chi
import Theorems.hex_f6.hex_fe.Thm_GlobalTheory_Cyc_LiftExp_norm_zpow_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc Polynomial
open GlobalTheory GlobalTheory.CycCoinv
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.CycCoinv
theorem _root_.solution {χ : GQ l →* ℚ_[l]ˣ} {K : FinExt l} {j : ℕ} (hj : Lev l j) {g : GQ l}
    (hg : IsGen χ K j g) (J : Finset ℤ) (i : ℤ) :
    ‖∏ u ∈ J.erase i, ((χ g : ℚ_[l]) ^ (-i) - (χ g : ℚ_[l]) ^ (-u))‖
      = ((l : ℝ)⁻¹) ^ (∑ u ∈ J.erase i, (j + padicValInt l (u - i))) := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun u hu => ?_
  have hne : u - i ≠ 0 := sub_ne_zero.2 (Finset.ne_of_mem_erase hu)
  have e : (χ g : ℚ_[l]) ^ (-i) - (χ g : ℚ_[l]) ^ (-u)
      = (χ g : ℚ_[l]) ^ (-u) * ((χ g : ℚ_[l]) ^ (u - i) - 1) := by
    rw [mul_sub, ← zpow_add₀ (χ g).ne_zero, mul_one]
    congr 2; ring
  rw [e, norm_mul, norm_zpow, norm_chi hj hg, one_zpow, one_mul,
    GlobalTheory.Cyc.LiftExp.norm_zpow_sub_one l j hj _ hg.2 _ hne, inv_pow, ← zpow_natCast, ← zpow_neg]
  push_cast; rfl
end GlobalTheory.CycCoinv
