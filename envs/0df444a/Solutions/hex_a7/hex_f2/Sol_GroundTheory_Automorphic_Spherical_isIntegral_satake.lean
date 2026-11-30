-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.isIntegral_satake
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:32:31.775532+00:00
-- url     : https://prove2.me/submissions/f2c8d6f9-07d3-49fa-af45-000a20882d22

import Mathlib
import Definitions.hex_12.hex_e1.Def_GroundTheory_AutomorphicForms_SphericalMinuscule
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Theorems.hex_49.hex_31.Thm_GroundTheory_Automorphic_Spherical_satake_centralHecke
import Theorems.hex_b0.hex_07.Thm_GroundTheory_Automorphic_Spherical_qF_pos
import Theorems.hex_39.hex_59.Thm_GroundTheory_Automorphic_Spherical_isIntegral_yElt
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_fd.hex_42.Thm_GroundTheory_Automorphic_Spherical_isIntegral_of_forall
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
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



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Polynomial
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution :
    Algebra.IsIntegral (satakeHom μ (F := F) (n := n)).range (LaurentRing n) := by
  classical
  have hq : ((qF F : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (qF_pos (F := F)).ne'
  have hK : (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2
      (measureReal_compactOpen_pos μ (isCompact_integralGL F n) (isOpen_integralGL F n)).ne'
  have h₁ : ∀ i, IsIntegral (satakeHom μ (F := F) (n := n)).range
      (monomial (Pi.single i 1 : Fin n → ℤ)) := by
    intro i
    have : monomial (Pi.single i 1 : Fin n → ℤ) = ((qF F : ℂ) ^ (n - 1 - i.val))⁻¹ • yElt F i := by
      rw [yElt, AddMonoidAlgebra.smul_single', inv_mul_cancel₀ (pow_ne_zero _ hq)]
    rw [this]
    exact (isIntegral_yElt i).smul _
  refine isIntegral_of_forall _ h₁ fun i => ?_
  have hc : monomial (fun _ => (-1 : ℤ)) ∈ (satakeHom μ (F := F) (n := n)).range := by
    have : monomial (fun _ => (-1 : ℤ)) =
        (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ)⁻¹ • satake μ (centralHecke μ) := by
      rw [satake_centralHecke, smul_smul, inv_mul_cancel₀ hK, one_smul]
    rw [this]
    exact Subalgebra.smul_mem _ (AlgHom.mem_range_self _ _) _
  have heq : monomial (Pi.single i (-1) : Fin n → ℤ) = monomial (fun _ => (-1 : ℤ)) *
      ∏ j ∈ Finset.univ.erase i, monomial (Pi.single j 1 : Fin n → ℤ) := by
    rw [AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_mul_single, Finset.prod_const_one,
      one_mul]
    congr 1
    funext m
    by_cases hm : m = i
    · subst hm
      simp [Finset.sum_apply, Pi.single_apply]
    · simp [Finset.sum_apply, Pi.single_apply, hm]
  rw [heq]
  refine IsIntegral.mul (isIntegral_algebraMap (x := (⟨_, hc⟩ : (satakeHom μ).range))) ?_
  exact IsIntegral.prod _ fun j _ => h₁ j
end GroundTheory.Automorphic.Spherical
