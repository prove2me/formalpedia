-- Prove2me | solution 1 for Formalism.L2.Ker.absolute_value_split_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:11:11.07948+00:00
-- url     : https://prove2.me/submissions/30bbec25-c1d3-4287-b1d9-e2ce884cc99a

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
import Theorems.hex_c0.hex_71.Thm_Formalism_L2_Ker_ab_one_mul
import Theorems.hex_a1.hex_b7.Thm_Formalism_L2_Ker_ab_one_inv
import Theorems.hex_24.hex_1f.Thm_Formalism_L2_Ker_ab_one_div
import Theorems.hex_dc.hex_30.Thm_Formalism_L2_Ker_ab_read
import Theorems.hex_28.hex_ef.Thm_Formalism_L2_Ker_ab_one_star
import Theorems.hex_90.hex_70.Thm_P2M_Formalism_L2_Ker_ab_one_star__f7caf5353f6e
import Theorems.hex_76.hex_07.Thm_Formalism_L2_Ker_local_factor_over_two
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_91.hex_c4.Thm_Formalism_L2_Col_rlh_fixed
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
namespace Formalism.L2.Ker
theorem _root_.solution : AbsSplit := by
  intro X hX A _ lam Rm hL v P hP hne x b hbQ hbP
  have hne' : P ≠ conjPrime₂ P := fun h => hne h.symm
  obtain ⟨b1, h11, h12⟩ := ab_read hne' x
  obtain ⟨b2, h21, h22⟩ := ab_read hne' (star x)
  rw [Units.coe_star] at h21
  have hover : ∀ P' : HeightOneSpectrum (𝓞 X.E), P'.asIdeal.under (𝓞 X.F) = v.asIdeal → P' = P ∨ P' = conjPrime₂ P :=
    fun P' h => local_factor_over_two X hX P P' (h.trans hP.symm)
  have key : ∀ y : X.Eˣ, OneAt P (y : X.E) → OneAt (conjPrime₂ P) (y : X.E) → lam v y = 1 := fun y h1 h2 =>
    hL.wild v y fun P' h' => by
      rcases hover P' h' with h | h
      · rw [h]; exact h1
      · rw [h]; exact h2
  have hx0 : (x : X.E) ≠ 0 := x.ne_zero
  have hsx0 : star (x : X.E) ≠ 0 := star_ne_zero.2 hx0
  have hb10 : (b1 : X.E) ≠ 0 := b1.ne_zero
  have hb20 : (b2 : X.E) ≠ 0 := b2.ne_zero
  have hsb20 : star (b2 : X.E) ≠ 0 := star_ne_zero.2 hb20
  have hb0 : (b : X.E) ≠ 0 := b.ne_zero
  have s1 : lam v (x / (b1 * star b2)) = 1 := by
    apply key
    · rw [Units.val_div_eq_div_val, Units.val_mul, Units.coe_star]
      have e : (x : X.E) / ((b1 : X.E) * star (b2 : X.E)) = ((b1 : X.E) / (x : X.E))⁻¹ * (star (b2 : X.E))⁻¹ := by field_simp
      rw [e]
      exact ab_one_mul (ab_one_inv h11) (ab_one_inv (ab_one_star' h22))
    · rw [Units.val_div_eq_div_val, Units.val_mul, Units.coe_star]
      have e : (x : X.E) / ((b1 : X.E) * star (b2 : X.E)) = (b1 : X.E)⁻¹ * star (((b2 : X.E) / star (x : X.E))⁻¹) := by
        rw [star_inv₀, star_div₀, star_star, inv_div]
        field_simp
      rw [e]
      exact ab_one_mul (ab_one_inv h12) (ab_one_star (ab_one_inv h21))
  have s2 : lam v (b2 * star b2) = 1 := by
    have hfix : star ((b2 : X.E) * star (b2 : X.E)) = (b2 : X.E) * star (b2 : X.E) := by
      rw [star_mul', star_star, mul_comm]
    obtain ⟨k, hk⟩ := (rlh_fixed hX _).1 hfix
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [map_zero] at hk
      exact (mul_ne_zero hb20 hsb20) hk.symm
    have e : b2 * star b2 = Units.map (algebraMap X.F X.E).toMonoidHom (Units.mk0 k hk0) := by
      apply Units.ext
      rw [Units.val_mul, Units.coe_star]
      exact hk.symm
    rw [e]
    exact hL.trivF v _
  have s3 : lam v (b / (b1 / b2)) = 1 := by
    apply key
    · rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val]
      have e : (b : X.E) / ((b1 : X.E) / (b2 : X.E)) =
          ((b : X.E) / ((x : X.E) / star (x : X.E))) * (((b1 : X.E) / (x : X.E))⁻¹ * ((b2 : X.E) / star (x : X.E))) := by field_simp
      rw [e]
      exact ab_one_mul hbP (ab_one_mul (ab_one_inv h11) h21)
    · rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val]
      exact ab_one_div hbQ (ab_one_div h12 h22)
  rw [map_div, map_mul, div_eq_one] at s1
  rw [map_mul] at s2
  rw [map_div, map_div, div_eq_one] at s3
  rw [s1, s3, eq_inv_of_mul_eq_one_right s2, div_eq_mul_inv]
end Formalism.L2.Ker
