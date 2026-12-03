-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT.one_le_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:58:08.160508+00:00
-- url     : https://prove2.me/submissions/76350e1f-ffd9-4990-a727-880321bf32db

import Definitions.hex_d4.hex_17.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTArith
import Definitions.hex_f9.hex_b5.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTNorm
import Theorems.hex_e2.hex_71.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_absNorm_bIdeal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9f.hex_85.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_dual_mul_diff
import Theorems.hex_84.hex_f4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_LT_hT_right_mem_dual
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField FractionalIdeal
open scoped nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
theorem _root_.solution (S : HSpace E) (hσ : ∀ (φ : E →+* ℂ) a, φ (star a) = star (φ a)) (q : ℕ)
    (L : Submodule (𝓞 E) S.V) (hL : LatT S q L) (hq : q ≠ 0) (z : S.V) (hz : TrDual S L z)
    (ha : S.hT z z ≠ 0) :
    1 ≤ |Algebra.norm ℚ (S.hT z z)| * ((q : ℚ) * ((discr E).natAbs : ℚ) ^ 2) := by
  set a := S.hT z z with ha_def
  set 𝔟 := bIdeal S L z with h𝔟
  set 𝔡 := differentIdeal ℤ (𝓞 E) with h𝔡
  obtain ⟨hbn, hb0⟩ := absNorm_bIdeal S q L hL hq z hz
  have hd : Ideal.absNorm 𝔡 = (discr E).natAbs := absNorm_differentIdeal E (𝓞 E)
  have hd0 : (discr E).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero E)
  have hle1 : spanSingleton (𝓞 E)⁰ a * (𝔟 : FractionalIdeal (𝓞 E)⁰ E) ≤ dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [FractionalIdeal.mul_le]
    intro i hi j hj
    obtain ⟨w, rfl⟩ := (mem_spanSingleton _).1 hi
    obtain ⟨b, hb, rfl⟩ := (mem_coeIdeal _).1 hj
    have hwb : w * b ∈ 𝔟 := 𝔟.mul_mem_left w hb
    have hL' : (w * b) • z ∈ L := hwb.1
    have hm := hT_right_mem_dual S hσ L z hz hL'
    have e : S.hT z ((w * b) • z) = w • a * algebraMap (𝓞 E) E b := by
      rw [← algebraMap_smul E (w * b) z, map_smul, smul_eq_mul, Algebra.smul_def, map_mul]
      ring
    rwa [e] at hm
  have hJ : spanSingleton (𝓞 E)⁰ a * (𝔟 : FractionalIdeal (𝓞 E)⁰ E) * (𝔡 : FractionalIdeal (𝓞 E)⁰ E) ≤ 1 :=
    (FractionalIdeal.mul_le.2 fun i hi j hj ↦ mul_mem_mul (hle1 hi) hj).trans dual_mul_diff.le
  have hJ0 : spanSingleton (𝓞 E)⁰ a * (𝔟 : FractionalIdeal (𝓞 E)⁰ E) * (𝔡 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · rwa [Ne, spanSingleton_eq_zero_iff]
    · rw [Ne, coeIdeal_eq_zero]
      intro h; apply hb0; change Ideal.absNorm 𝔟 = 0; rw [h, Ideal.absNorm_bot]
    · rw [Ne, coeIdeal_eq_zero]
      intro h; apply hd0; rw [← hd, h, Ideal.absNorm_bot]
  obtain ⟨I, hI⟩ := le_one_iff_exists_coeIdeal.1 hJ
  have hI0 : I ≠ ⊥ := by
    intro h; apply hJ0; rw [← hI, h, coeIdeal_bot]
  have hnI : (1 : ℚ) ≤ Ideal.absNorm I := by
    have : Ideal.absNorm I ≠ 0 := fun h ↦ hI0 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hval : FractionalIdeal.absNorm (spanSingleton (𝓞 E)⁰ a * (𝔟 : FractionalIdeal (𝓞 E)⁰ E) *
      (𝔡 : FractionalIdeal (𝓞 E)⁰ E)) = |Algebra.norm ℚ a| * Ideal.absNorm 𝔟 * Ideal.absNorm 𝔡 := by
    rw [map_mul, map_mul, absNorm_span_singleton, coeIdeal_absNorm, coeIdeal_absNorm]
  rw [← hI, coeIdeal_absNorm] at hval
  rw [hval, hd] at hnI
  have hbq : (Ideal.absNorm 𝔟 : ℚ) ≤ q * (discr E).natAbs := by exact_mod_cast hbn
  have hN : 0 ≤ |Algebra.norm ℚ a| := abs_nonneg _
  have hD : (0 : ℚ) ≤ (discr E).natAbs := by positivity
  calc (1 : ℚ) ≤ |Algebra.norm ℚ a| * Ideal.absNorm 𝔟 * (discr E).natAbs := hnI
    _ ≤ |Algebra.norm ℚ a| * (q * (discr E).natAbs) * (discr E).natAbs := by gcongr
    _ = _ := by ring
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality.LT
