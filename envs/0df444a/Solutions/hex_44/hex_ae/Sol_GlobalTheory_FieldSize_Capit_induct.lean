-- Prove2me | solution 1 for GlobalTheory.FieldSize.Capit.induct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:36:35.139136+00:00
-- url     : https://prove2.me/submissions/6e40acf1-cf30-429a-a788-ecdd4878924c

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_34.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRootStatement
import Definitions.hex_64.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubmoduleEqSpanOfPowEqSpanPow
import Definitions.hex_84.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFieldIdealsPrincipal
import Theorems.hex_44.hex_b6.Thm_GlobalTheory_FieldSize_Capit_clMap_mk0_eq_one_iff
import Theorems.hex_3f.hex_bd.Thm_GlobalTheory_FieldSize_Capit_isPrincipal_mono
import Theorems.hex_6c.hex_f9.Thm_P2M_GlobalTheory_FieldSize_Capit_sz_mono__9e7e430587ff
import Theorems.hex_0b.hex_b1.Thm_GlobalTheory_FieldSize_Capit_step
import Theorems.hex_7e.hex_6e.Thm_GlobalTheory_FieldSize_finiteDimensional_of_sz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize
open scoped IntermediateField nonZeroDivisors
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.Capit
variable {E : Type} [Field E] [NumberField E] (φ : E →+* ℂ)
namespace GlobalTheory.FieldSize.Capit
theorem _root_.solution (n : ℕ) : ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (a b : ℝ) (h : ∀ x, φ x ∈ F), Sz F a b →
    (clMap (intMap φ F h) (intMap_injective φ F h)).ker.index = n →
    ∃ (K : IntermediateField ℚ ℂ) (hFK : F ≤ K), Sz K (a + Real.log n) (b + Real.log n) ∧
      ∀ I : (Ideal (𝓞 E))⁰, (I.1.map (intMap φ K fun x => hFK (h x))).IsPrincipal := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F _ a b h hF hn
  by_cases hall : ∀ I : (Ideal (𝓞 E))⁰, (I.1.map (intMap φ F h)).IsPrincipal
  · have := Real.log_natCast_nonneg n
    exact ⟨F, le_rfl, sz_mono' hF (by linarith) (by linarith), hall⟩
  push Not at hall
  obtain ⟨I, hI⟩ := hall
  set f := clMap (intMap φ F h) (intMap_injective φ F h) with hf
  have hne : f (ClassGroup.mk0 I) ≠ 1 := fun h1 => hI ((clMap_mk0_eq_one_iff _ _ I).mp h1)
  set k := orderOf (f (ClassGroup.mk0 I)) with hk
  have hk0 : 0 < k := orderOf_pos _
  have hk1 : k ≠ 1 := fun h1 => hne (orderOf_eq_one_iff.mp h1)
  have hpow : f (ClassGroup.mk0 (I ^ k)) = 1 := by rw [map_pow, map_pow, pow_orderOf_eq_one]
  obtain ⟨K, hFK, hK, hIK⟩ := step φ F a b hF h k hk0 I.1 (nonZeroDivisors.coe_ne_zero I)
    ((clMap_mk0_eq_one_iff _ _ (I ^ k)).mp hpow)
  haveI := finiteDimensional_of_sz hK
  haveI : NumberField K := NumberField.mk
  set g := clMap (intMap φ K fun x => hFK (h x)) (intMap_injective φ K _) with hg
  have hle : f.ker ≤ g.ker := by
    intro c hc
    obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective c
    exact (clMap_mk0_eq_one_iff _ _ J).mpr (isPrincipal_mono φ hFK h _ ((clMap_mk0_eq_one_iff _ _ J).mp hc))
  have hmem : ClassGroup.mk0 I ∈ g.ker := (clMap_mk0_eq_one_iff _ _ I).mpr hIK
  have hmul := Subgroup.relIndex_mul_index hle
  rw [Subgroup.relIndex_ker, hn] at hmul
  have hkr : k ≤ Nat.card (g.ker.map f) :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.orderOf_dvd_natCard _ (Subgroup.mem_map_of_mem f hmem))
  have hm0 : 0 < g.ker.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hkm : k * g.ker.index ≤ n := hmul ▸ Nat.mul_le_mul_right _ hkr
  have hlt : g.ker.index < n := by
    have : 2 ≤ k := by omega
    nlinarith
  obtain ⟨L, hKL, hL, hall⟩ := ih _ hlt K _ _ _ hK rfl
  have hlog : Real.log k + Real.log g.ker.index ≤ Real.log n := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hkm)
  exact ⟨L, hFK.trans hKL, sz_mono' hL (by linarith) (by linarith), hall⟩
end GlobalTheory.FieldSize.Capit
