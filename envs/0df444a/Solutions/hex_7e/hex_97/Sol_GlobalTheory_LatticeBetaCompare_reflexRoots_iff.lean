-- Prove2me | solution 1 for GlobalTheory.LatticeBetaCompare.reflexRoots_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:43:41.65121+00:00
-- url     : https://prove2.me/submissions/78526429-41ee-4cce-818b-ef916142afad

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ad.hex_e5.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ReflexNormIndexIdeal
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_9d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoeEqSpanDetOfIntVecLe
import Definitions.hex_e5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MultAddMultConjugate
import Theorems.hex_fd.hex_f5.Thm_GlobalTheory_LatticeBetaCompare_isBe_unique
import Theorems.hex_bb.hex_2f.Thm_GlobalTheory_LatticeBetaCompare_isBe_principal
import Theorems.hex_54.hex_b6.Thm_GlobalTheory_LatticeBetaCompare_isBe_pow
import Theorems.hex_6f.hex_07.Thm_GlobalTheory_LatticeBetaCompare_isBe_of_pow
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatticeBetaCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleHarmonicLattice GlobalTheory.IndefiniteRowSideFullHecke.ReflexNormIndexIdeal GlobalTheory.GenusLatCompare
open scoped nonZeroDivisors Pointwise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {H : Host E} (Dw : Datum H) {l : Level H} (c : Coeff l)
variable {Dw c}
variable (Dw c)
namespace GlobalTheory.LatticeBetaCompare
theorem _root_.solution : ReflexRoots Dw c ↔ ReflexLe Dw c := by
  refine forall₂_congr fun 𝔞 h0 => ⟨?_, ?_⟩
  · rintro ⟨h, γ, ψ, hh, hγ, hψ⟩
    exact ⟨ψ, isBe_of_pow hh (by rw [hγ, hψ]; exact isBe_principal Dw c _)⟩
  · rintro ⟨β, hβ⟩
    let I : (Ideal (𝓞 E))⁰ := ⟨𝔞, mem_nonZeroDivisors_of_ne_zero h0⟩
    obtain ⟨h, hh, e⟩ := (isOfFinOrder_of_finite (ClassGroup.mk0 I)).exists_pow_eq_one
    rw [← map_pow] at e
    obtain ⟨γ, hγ⟩ : (𝔞 ^ h).IsPrincipal := (ClassGroup.mk0_eq_one_iff (I ^ h).2).1 e
    change 𝔞 ^ h = Ideal.span {γ} at hγ
    obtain ⟨ζ, hζ, e⟩ := isBe_unique (pow_ne_zero h h0) (hγ ▸ isBe_principal Dw c γ) (isBe_pow hβ h)
    obtain ⟨k, hk, hζ⟩ := hζ.exists_pow_eq_one
    refine ⟨h * k, γ ^ k, β, Nat.mul_pos hh hk, by rw [pow_mul, hγ, Ideal.span_singleton_pow], ?_⟩
    rw [pow_mul, e, mul_pow, hζ, one_mul]
    simp only [reflexNorm, ← Finset.prod_pow, RingOfIntegers.coe_eq_algebraMap, map_pow, ← pow_mul, mul_comm k]
end GlobalTheory.LatticeBetaCompare
