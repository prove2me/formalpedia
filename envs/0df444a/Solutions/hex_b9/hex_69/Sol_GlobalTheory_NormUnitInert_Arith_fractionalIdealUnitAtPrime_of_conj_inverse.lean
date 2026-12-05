-- Prove2me | solution 1 for GlobalTheory.NormUnitInert.Arith.fractionalIdealUnitAtPrime_of_conj_inverse
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:05:37.343996+00:00
-- url     : https://prove2.me/submissions/c9a3aaee-0ed8-4bbb-b6f6-42fe9d3b95e3

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_22.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmEmbeddingsEqOneOfInert
import Theorems.hex_c0.hex_15.Thm_GlobalTheory_NormUnitInert_Arith_goal_of_cnd
import Theorems.hex_09.hex_a6.Thm_GlobalTheory_NormUnitInert_Arith_mem_comap_integers_fractionalIdeal_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
section arith
open NumberField IsLocalization
open scoped nonZeroDivisors
namespace GlobalTheory.NormUnitInert.Arith
variable {K : Type*} [Field K] [NumberField K]
section main
variable (c : K ≃+* K) (p : ℕ) [hp : Fact p.Prime] (𝔞 𝔟 : Submodule (𝓞 K) K)
variable {c p 𝔞 𝔟}
theorem idealDescent_conjInvariant_of_inverse (hb : ∀ x, x ∈ 𝔟 ↔ c x ∈ 𝔞) (hab : 𝔞 * 𝔟 = 1) :
    Cnd c 𝔞 (Submodule.comap (Algebra.linearMap (𝓞 K) K) 𝔟) := by
  have hba : 𝔟 * 𝔞 = 1 := by rw [mul_comm]; exact hab

  have hint : ∀ a ∈ 𝔞, ∀ b ∈ 𝔟, a * b ∈ (1 : Submodule (𝓞 K) K) := fun a ha b hb' => by
    rw [← hab]; exact Submodule.mul_mem_mul ha hb'
  refine ⟨?_, le_antisymm ?_ ?_⟩
  ·
    have hb0 : 𝔟 ≠ ⊥ := by
      rintro rfl
      rw [Submodule.mul_bot] at hab
      have h1 : (1 : K) ∈ (1 : Submodule (𝓞 K) K) := Submodule.one_le.mp le_rfl
      rw [← hab, Submodule.mem_bot] at h1
      exact one_ne_zero h1
    obtain ⟨b, hbm, hb0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb0
    obtain ⟨⟨z, d⟩, hz⟩ := IsLocalization.surj (𝓞 K)⁰ b
    simp only at hz
    intro hbot
    have hzmem : z ∈ Submodule.comap (Algebra.linearMap (𝓞 K) K) 𝔟 := by
      rw [mem_comap_integers_fractionalIdeal_iff]
      have : (z : K) = (d : 𝓞 K) • b := by
        rw [Algebra.smul_def, mul_comm]; exact hz.symm
      rw [this]; exact 𝔟.smul_mem _ hbm
    rw [hbot, Ideal.mem_bot] at hzmem
    subst hzmem
    have hd0 : algebraMap (𝓞 K) K (d : 𝓞 K) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
    rw [map_zero] at hz
    exact hb0' ((mul_eq_zero.mp hz).resolve_right hd0)
  · rw [Submodule.mul_le]
    intro m hm n hn
    obtain ⟨y, hy, rfl⟩ := (mem_coeSubmodule _ _).1 hm
    have hyn : algebraMap (𝓞 K) K y * n ∈ (1 : Submodule (𝓞 K) K) := by
      rw [mul_comm]; exact hint n hn _ hy
    obtain ⟨z, hz⟩ := Submodule.mem_one.mp hyn
    refine (mem_coeSubmodule _ _).2 ⟨z, ?_, hz⟩
    refine (Ideal.mem_map_of_equiv (RingOfIntegers.mapRingEquiv c) z).2
      ⟨(RingOfIntegers.mapRingEquiv c).symm z, ?_, (RingOfIntegers.mapRingEquiv c).apply_symm_apply z⟩
    rw [mem_comap_integers_fractionalIdeal_iff, hb, RingOfIntegers.mapRingEquiv_symm_apply, RingEquiv.apply_symm_apply]
    change algebraMap (𝓞 K) K z ∈ 𝔞
    rw [hz, ← Algebra.smul_def]
    exact 𝔞.smul_mem y hn
  · intro m hm
    obtain ⟨z, hz, rfl⟩ := (mem_coeSubmodule _ _).1 hm
    obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_of_equiv (RingOfIntegers.mapRingEquiv c) z).1 hz
    have hwa : c (w : K) ∈ 𝔞 := (hb _).1 ((mem_comap_integers_fractionalIdeal_iff w).1 hw)
    have hzK : algebraMap (𝓞 K) K (RingOfIntegers.mapRingEquiv c w) = c (w : K) := rfl
    rw [hzK]
    set z' : 𝓞 K := RingOfIntegers.mapRingEquiv c w with hz'
    have hz'K : (z' : K) = c (w : K) := rfl

    have hsp : Submodule.span (𝓞 K) {(z' : K)} * 𝔟 ≤ coeSubmodule K (Submodule.comap (Algebra.linearMap (𝓞 K) K) 𝔟) := by
      rw [Submodule.mul_le]
      intro u hu n hn
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [smul_mul_assoc]
      refine Submodule.smul_mem _ r ?_
      obtain ⟨q, hq⟩ := Submodule.mem_one.mp (hint _ (hz'K ▸ hwa) n hn)
      refine (mem_coeSubmodule _ _).2 ⟨q, ?_, hq⟩
      rw [mem_comap_integers_fractionalIdeal_iff]
      change algebraMap (𝓞 K) K q ∈ 𝔟
      rw [hq, ← Algebra.smul_def]
      exact 𝔟.smul_mem z' hn
    have h1 : (1 : K) ∈ 𝔟 * 𝔞 := by rw [hba]; exact Submodule.one_le.mp le_rfl
    have hmem : (z' : K) * 1 ∈ Submodule.span (𝓞 K) {(z' : K)} * (𝔟 * 𝔞) :=
      Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) h1
    rw [mul_one, ← mul_assoc] at hmem
    rw [← hz'K]
    have hle : Submodule.span (𝓞 K) {(z' : K)} * 𝔟 * 𝔞 ≤
        coeSubmodule K (Submodule.comap (Algebra.linearMap (𝓞 K) K) 𝔟) * 𝔞 := by
      rw [Submodule.mul_le]
      intro u hu a ha
      exact Submodule.mul_mem_mul (hsp hu) ha
    exact hle hmem
end main
end GlobalTheory.NormUnitInert.Arith
end arith
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsLocalization
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.NormUnitInert GlobalTheory.NormUnitInert.Arith
variable {K : Type*} [Field K] [NumberField K]
variable (c : K ≃+* K) (p : ℕ) [hp : Fact p.Prime] (𝔞 𝔟 : Submodule (𝓞 K) K)
variable {c p 𝔞 𝔟}
theorem solution (hst : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → ((p : ℕ) : 𝓞 K) ∈ P →
      P.map (RingOfIntegers.mapRingEquiv c) = P)
    (hb : ∀ x, x ∈ 𝔟 ↔ c x ∈ 𝔞) (hab : 𝔞 * 𝔟 = 1) : Goal p 𝔞 := by
  exact goal_of_cnd hst _ _ rfl (idealDescent_conjInvariant_of_inverse hb hab)
