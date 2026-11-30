-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.eq_smul_zonalSpherical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:54:13.78115+00:00
-- url     : https://prove2.me/submissions/8ac3ded9-3d56-45fd-92fc-bd5d3e630870

import Mathlib
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
import Theorems.hex_c8.hex_5a.Thm_GroundTheory_Automorphic_Spherical_evalAt_esymmL_self_ne_zero
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_c5.hex_9f.Thm_GroundTheory_Automorphic_GLnLocal_permGL_mem_integralGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_fc.hex_4a.Thm_GroundTheory_Automorphic_Spherical_diagPow_eq_torusPow
import Theorems.hex_b8.hex_65.Thm_GroundTheory_Automorphic_Spherical_eq_zero_of_recursion
import Theorems.hex_06.hex_d0.Thm_GroundTheory_Automorphic_Spherical_exists_perm_antitone
import Theorems.hex_15.hex_28.Thm_GroundTheory_Automorphic_Spherical_kappa_pos
import Theorems.hex_0c.hex_af.Thm_GroundTheory_Automorphic_Spherical_permGL_conj_torusPow
import Theorems.hex_52.hex_a7.Thm_GroundTheory_Automorphic_Spherical_recursion_of_integral_eq
import Theorems.hex_2f.hex_88.Thm_GroundTheory_Automorphic_Spherical_zonalSpherical_mul_left
import Theorems.hex_96.hex_17.Thm_GroundTheory_Automorphic_Spherical_zonalSpherical_mul_right
import Theorems.hex_7c.hex_c4.Thm_GroundTheory_Automorphic_Spherical_zonalSpherical_one
import Theorems.hex_ee.hex_82.Thm_GroundTheory_Automorphic_Spherical_zonalSpherical_recursion
import Theorems.hex_1d.hex_76.Thm_GroundTheory_Automorphic_Spherical_zonalSpherical_torusPow_comp
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (z : Fin n → ℂˣ) {f : GL (Fin n) F → ℂ}
    (hfK : ∀ g, ∀ k ∈ integralGL F n, f (g * k) = f g)
    (hfK' : ∀ k ∈ integralGL F n, ∀ g, f (k * g) = f g)
    (heig : ∀ (h : SphericalHecke μ (F := F) (n := n)) (g : GL (Fin n) F),
      ∫ x, (h : HeckeAlgebra μ) x * f (g * x) ∂μ = evalAt z (satakeTransform μ h) * f g)
    (g : GL (Fin n) F) : f g = f 1 * zonalSpherical μ z g := by
  set F' : (Fin n → ℤ) → ℂ := fun m =>
    f (torusPow F n m) - f 1 * zonalSpherical μ z (torusPow F n m) with hF'
  have hcomp : ∀ (m : Fin n → ℤ) (σ : Equiv.Perm (Fin n)), f (torusPow F n (m ∘ σ)) = f (torusPow F n m) := by
    intro m σ
    rw [← permGL_conj_torusPow, hfK _ _ (permGL_mem_integralGL F n σ),
      hfK' _ ((integralGL F n).inv_mem (permGL_mem_integralGL F n σ))]
  have hswap : ∀ (m : Fin n → ℤ) (i j : Fin n), (j : ℕ) = i + 1 → m j = m i + 1 →
      F' (m ∘ Equiv.swap i j) = F' m := by
    intro m i j _ _
    simp only [hF']
    rw [hcomp, zonalSpherical_torusPow_comp]
  have key := eq_zero_of_recursion (fun S => (kappa F S : ℝ)) (fun S => by exact_mod_cast kappa_pos S)
    (fun r => sqrtQ F ^ (r * (n - r)) * evalAt z (esymmL n r))
    (by
      rw [Nat.sub_self, mul_zero, pow_zero, one_mul]
      exact evalAt_esymmL_self_ne_zero z)
    F'
    (by
      intro m hm r hr
      have h1 := zonalSpherical_recursion (μ := μ) z hm hr
      have h2 := recursion_of_integral_eq (μ := μ) z hfK (fun u hu g => hfK' u hu.2 g) hm hr
        (heig _ _)
      simp only [hF', Complex.ofReal_natCast]
      calc _ = sqrtQ F ^ (r * (n - r)) * evalAt z (esymmL n r) * f (torusPow F n m) -
            f 1 * (sqrtQ F ^ (r * (n - r)) * evalAt z (esymmL n r) *
              zonalSpherical μ z (torusPow F n m)) := by ring
        _ = _ := by
          rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun S _ => by ring)
    (fun m hm S => Or.inr (by
      obtain ⟨σ, hσ, hfσ⟩ := exists_perm_antitone F' hswap hm S
      exact ⟨σ, hσ, hfσ.symm⟩))
    (by simp only [hF', torusPow_zero, zonalSpherical_one, mul_one, sub_self])
  obtain ⟨l, hl, k₁, hk₁, k₂, hk₂, rfl⟩ := Cartan.exists_eq_mul_diagPow_mul F n g
  rw [hfK _ _ hk₂, hfK' _ hk₁, zonalSpherical_mul_right z _ hk₂, zonalSpherical_mul_left z hk₁,
    diagPow_eq_torusPow]
  exact sub_eq_zero.1 (key l hl)
end GroundTheory.Automorphic.Spherical
