-- Prove2me | solution 1 for GlobalTheory.EmbedReadsValuation.norm_eq_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:33:58.468944+00:00
-- url     : https://prove2.me/submissions/e654a58c-7c2d-42ad-b91c-f7103d98a4a0

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_a9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingPadicComplexInt
import Definitions.hex_35.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingOfDvr
import Theorems.hex_6d.hex_aa.Thm_GlobalTheory_EmbedReadsValuation_vV_unit_mul_pow
import Theorems.hex_60.hex_19.Thm_GlobalTheory_EmbedReadsValuation_norm_unit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_59.hex_72.Thm_Formalism_L2_Pj_vV_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Pj
open GlobalTheory GlobalTheory.EmbedReadsValuation
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
variable {C : Type} [NormedField C] (eF : FractionRing V →+* C)
namespace GlobalTheory.EmbedReadsValuation
theorem _root_.solution (h1 : ∀ a : V, ‖eF (algebraMap V _ a)‖ ≤ 1) {ϖ : V} (hϖ : Irreducible ϖ)
    (z : FractionRing V) (hz : z ≠ 0) :
    ‖eF z‖ = ‖eF (algebraMap V _ ϖ)‖ ^ (vV V z) := by
  have hinj : Function.Injective (algebraMap V (FractionRing V)) := IsFractionRing.injective V _
  have hc0 : ‖eF (algebraMap V _ ϖ)‖ ≠ 0 := by
    rw [norm_ne_zero_iff, map_ne_zero, Ne, ← map_zero (algebraMap V (FractionRing V)), hinj.eq_iff]
    exact hϖ.ne_zero
  have key : ∀ a : V, a ≠ 0 → ‖eF (algebraMap V _ a)‖ = ‖eF (algebraMap V _ ϖ)‖ ^ (vV V (algebraMap V (FractionRing V) a)) := by
    intro a ha
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    rw [vV_unit_mul_pow hϖ, map_mul, map_mul, norm_mul, norm_unit eF h1, one_mul, map_pow, map_pow, norm_pow,
      zpow_natCast]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := V) z
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb' : algebraMap V (FractionRing V) b ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap V (FractionRing V)), hinj.eq_iff]; exact hb0
  have ha' : algebraMap V (FractionRing V) a ≠ 0 := by
    intro h; apply hz; rw [h, zero_div]
  have ha0 : a ≠ 0 := by intro h; apply ha'; rw [h, map_zero]
  have hv : vV V (algebraMap V (FractionRing V) a / algebraMap V (FractionRing V) b) =
      vV V (algebraMap V (FractionRing V) a) - vV V (algebraMap V (FractionRing V) b) := by
    have := vV_mul (V := V) hz hb'
    rw [div_mul_cancel₀ _ hb'] at this
    omega
  rw [hv, zpow_sub₀ hc0, ← key a ha0, ← key b hb0, map_div₀, norm_div]
end GlobalTheory.EmbedReadsValuation
