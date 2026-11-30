-- Prove2me | solution 1 for GlobalTheory.CMVal.LatLoc.lattice_near_orderC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:28:40.165141+00:00
-- url     : https://prove2.me/submissions/59d4cd8b-f3f4-4de3-93b3-259c48fc7db5

import Mathlib
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicRingClassLatticeOneEqOrder
import Definitions.hex_7b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewise
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdempotentAdelesAndSmallAdelicMatrices
import Definitions.hex_f5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLatticeOrderCoprimeIndex
import Theorems.hex_49.hex_d0.Thm_GlobalTheory_CMVal_LatLoc_natCast_coord
import Theorems.hex_ff.hex_36.Thm_GlobalTheory_CMVal_LatLoc_val_nat_le_one
import Theorems.hex_c8.hex_74.Thm_GlobalTheory_CMVal_LatLoc_val_nat_eq_one
import Theorems.hex_d3.hex_f5.Thm_GlobalTheory_CMVal_LatLoc_mul_mem_hatO
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f2.hex_77.Thm_GlobalTheory_CMVal_Euler_mul_coord
import Theorems.hex_94.hex_81.Thm_GlobalTheory_CMVal_HatCap_mem_orderC_of_mem_hatO
import Theorems.hex_27.hex_7c.Thm_GlobalTheory_CMVal_HatPlace_val_mul_le
import Theorems.hex_ad.hex_48.Thm_GlobalTheory_CMVal_PicFin_mul_mem_hatO
import Theorems.hex_f7.hex_63.Thm_GlobalTheory_CMVal_algebraMap_mem_hatO
import Theorems.hex_a1.hex_ea.Thm_GlobalTheory_UnRep_SmallMat_exists_nsmul_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex GlobalTheory.CMVal.Euler
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LatLoc
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CMVal.LatLoc
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (c : Ideal (OF E)), c ≠ ⊥ → ∀ (l : ℕ), l.Prime →
    ∀ y : (Af E)ˣ, (∀ P : HeightOneSpectrum (𝓞 E), (l : 𝓞 E) ∈ P.asIdeal → (y : Af E) P = 1) →
    ∃ n : ℕ, n.Coprime l ∧ (∀ x ∈ lattice c y, (n : E) * x ∈ orderC c) ∧ ∀ x ∈ orderC c, (n : E) * x ∈ lattice c y := by
  intro E _ _ _ c hc l hl y hy
  have hy' : ∀ P : HeightOneSpectrum (𝓞 E), (l : 𝓞 E) ∈ P.asIdeal → (↑y⁻¹ : Af E) P = 1 := fun P hP => by
    have h : ((y : Af E) * ↑y⁻¹) P = 1 := by rw [Units.mul_inv]; rfl
    rwa [mul_coord, hy P hP, one_mul] at h
  obtain ⟨m₁, hm₁, hi₁⟩ := GlobalTheory.UnRep.SmallMat.exists_nsmul_integral (F := E) (y : Af E)
  obtain ⟨m₂, hm₂, hi₂⟩ := GlobalTheory.UnRep.SmallMat.exists_nsmul_integral (F := E) (↑y⁻¹ : Af E)
  have hN : Ideal.absNorm c ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have hn0 : Ideal.absNorm c * m₁ * m₂ ≠ 0 := mul_ne_zero (mul_ne_zero hN hm₁) hm₂
  obtain ⟨k, n, hln, hkn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 l hl.one_lt.ne'

  have hint : ∀ (m : ℕ) (u : Af E), (∀ v, (m • u) v ∈ v.adicCompletionIntegers E) → ∀ w : HeightOneSpectrum (𝓞 E),
      Valued.v ((m : Af E) w) * Valued.v (u w) ≤ 1 := fun m u hmu w => by
    have h := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (hmu w)
    change Valued.v (m • u w) ≤ 1 at h
    rwa [nsmul_eq_mul, map_mul, ← natCast_coord] at h
  have hNw : ∀ w : HeightOneSpectrum (𝓞 E), Valued.v ((Ideal.absNorm c : Af E) w) ≤
      WithZero.exp (-(multiplicity w.asIdeal (Ideal.map (algebraMap (OF E) (𝓞 E)) c) : ℤ)) := fun w => by
    have h := HatPlace.val_mul_le hc (Ideal.absNorm_mem c) (y := 1) (fun w => by
      show Valued.v ((1 : w.adicCompletion E)) ≤ 1
      rw [map_one]) w
    have e : iota ((Ideal.absNorm c : ℕ) : OF E) * 1 = (Ideal.absNorm c : Af E) := by
      rw [mul_one, iota, map_natCast, map_natCast]
    rwa [e] at h
  have hnw : ∀ w : HeightOneSpectrum (𝓞 E), (l : 𝓞 E) ∉ w.asIdeal →
      Valued.v ((n : Af E) w) = Valued.v ((Ideal.absNorm c : Af E) w) * Valued.v ((m₁ : Af E) w) *
        Valued.v ((m₂ : Af E) w) := fun w hw => by
    have h1 : Valued.v (((Ideal.absNorm c * m₁ * m₂ : ℕ) : Af E) w) = Valued.v ((n : Af E) w) := by
      rw [hkn, Nat.cast_mul, Nat.cast_pow, mul_coord, map_mul]
      have h2 : Valued.v ((((l : ℕ) : Af E) ^ k) w) = 1 := by
        rw [← Nat.cast_pow, natCast_coord, Nat.cast_pow, map_pow, ← natCast_coord, val_nat_eq_one hw, one_pow]
      rw [h2, one_mul]
    rw [← h1, Nat.cast_mul, Nat.cast_mul, mul_coord, mul_coord, map_mul, map_mul]
  have hle : ∀ a b : WithZero (Multiplicative ℤ), a ≤ 1 → b ≤ 1 → ∀ e, ∀ t : WithZero (Multiplicative ℤ), t ≤ e →
      t * a * b ≤ e := fun a b ha hb e t ht =>
    (mul_le_mul' (mul_le_mul' ht ha) hb).trans_eq (by rw [mul_one, mul_one])
  refine ⟨n, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hl).2 hln), fun x hx => ?_, fun x hx => ?_⟩
  · have h := LatLoc.mul_mem_hatO hc hy (n := n) (fun w hw => by
      rw [hnw w hw]
      refine ⟨hle _ _ (val_nat_le_one _ w) (val_nat_le_one _ w) _ _ (hNw w), ?_⟩
      have e : Valued.v ((Ideal.absNorm c : Af E) w) * Valued.v ((m₁ : Af E) w) * Valued.v ((m₂ : Af E) w) *
          Valued.v ((y : Af E) w) = Valued.v ((Ideal.absNorm c : Af E) w) * (Valued.v ((m₁ : Af E) w) *
            Valued.v ((y : Af E) w)) * Valued.v ((m₂ : Af E) w) := by ac_rfl
      rw [e]
      exact hle _ _ (hint m₁ _ hi₁ w) (val_nat_le_one _ w) _ _ (hNw w)) (mem_lattice.1 hx)
    have e : (n : Af E) * (algebraMap E (Af E) x * (↑y⁻¹ : Af E)) * (y : Af E) = algebraMap E (Af E) ((n : E) * x) := by
      rw [mul_assoc, mul_assoc, Units.inv_mul, mul_one, map_mul, map_natCast]
    rw [e] at h
    exact HatCap.mem_orderC_of_mem_hatO hc h
  · have h := LatLoc.mul_mem_hatO hc hy' (n := n) (fun w hw => by
      rw [hnw w hw]
      refine ⟨hle _ _ (val_nat_le_one _ w) (val_nat_le_one _ w) _ _ (hNw w), ?_⟩
      have e : Valued.v ((Ideal.absNorm c : Af E) w) * Valued.v ((m₁ : Af E) w) * Valued.v ((m₂ : Af E) w) *
          Valued.v ((↑y⁻¹ : Af E) w) = Valued.v ((Ideal.absNorm c : Af E) w) * Valued.v ((m₁ : Af E) w) *
            (Valued.v ((m₂ : Af E) w) * Valued.v ((↑y⁻¹ : Af E) w)) := by ac_rfl
      rw [e]
      exact hle _ _ (val_nat_le_one _ w) (hint m₂ _ hi₂ w) _ _ (hNw w)) (algebraMap_mem_hatO hx)
    rw [mem_lattice, map_mul, map_natCast]
    exact h
end GlobalTheory.CMVal.LatLoc
