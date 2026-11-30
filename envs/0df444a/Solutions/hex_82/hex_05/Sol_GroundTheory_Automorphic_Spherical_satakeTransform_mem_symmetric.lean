-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.satakeTransform_mem_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:34:12.635157+00:00
-- url     : https://prove2.me/submissions/dc243843-ba77-4232-8ba9-ed5d6dd39599

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Theorems.hex_c2.hex_e2.Thm_GroundTheory_Automorphic_Spherical_defect_nonneg
import Theorems.hex_2b.hex_3b.Thm_GroundTheory_Automorphic_Spherical_defect_lt
import Theorems.hex_8b.hex_fb.Thm_GroundTheory_Automorphic_Spherical_cartanType_out
import Theorems.hex_d6.hex_1e.Thm_GroundTheory_Automorphic_Spherical_mk_mem_cosetSupport
import Theorems.hex_c3.hex_2a.Thm_GroundTheory_Automorphic_Spherical_exists_apply_ne_zero
import Theorems.hex_d6.hex_37.Thm_GroundTheory_Automorphic_Spherical_exists_orbitSum_preimage
import Theorems.hex_54.hex_dc.Thm_GroundTheory_Automorphic_Spherical_apply_sum
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c2.hex_7f.Thm_GroundTheory_Automorphic_Spherical_apply_eq_apply_cartanType
import Theorems.hex_5b.hex_ae.Thm_GroundTheory_Automorphic_Spherical_apply_out
import Theorems.hex_99.hex_26.Thm_GroundTheory_Automorphic_Spherical_cartanType_spec
import Theorems.hex_ca.hex_0c.Thm_GroundTheory_Automorphic_Spherical_orbitSum_mem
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
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (h : SphericalHecke μ (F := F) (n := n)) :
    satakeTransform μ h ∈ symmetricLaurent n := by
  classical
  suffices H : ∀ k : ℕ, ∀ h : SphericalHecke μ (F := F) (n := n),
      (∀ g, (h : HeckeAlgebra μ) g ≠ 0 → defect (cartanType F n g) < k) →
        satakeTransform μ h ∈ symmetricLaurent n by
    refine H (((cosetSupport h).sup fun x => (defect (cartanType F n x.out)).toNat) + 1) h
      fun g hg => ?_
    have h1 := Finset.le_sup (f := fun x : GL (Fin n) F ⧸ integralGL F n =>
      (defect (cartanType F n x.out)).toNat) (mk_mem_cosetSupport hg)
    simp only [cartanType_out] at h1
    have h2 := Int.self_le_toNat (defect (cartanType F n g))
    omega
  intro k
  induction k with
  | zero =>
    intro h hh
    have h0 : h = 0 := by
      by_contra hne
      obtain ⟨g, hg⟩ := exists_apply_ne_zero hne
      have := hh g hg
      have := defect_nonneg (cartanType_spec g).1
      omega
    rw [h0, map_zero]
    exact Subalgebra.zero_mem _
  | succ k ih =>
    intro h hh
    set Top : Finset (Fin n → ℤ) := ((cosetSupport h).filter fun x =>
      (h : HeckeAlgebra μ) x.out ≠ 0 ∧ defect (cartanType F n x.out) = k).image
        fun x => cartanType F n x.out
    have hTop : ∀ ν ∈ Top, Cartan.IsDominant ν ∧ defect ν = k := by
      intro ν hν
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hν
      exact ⟨(cartanType_spec x.out).1, (Finset.mem_filter.1 hx).2.2⟩
    choose! H hHs hHle hHne using fun ν (hν : ν ∈ Top) =>
      exists_orbitSum_preimage (μ := μ) (hTop ν hν).1
    set c : (Fin n → ℤ) → ℂ := fun ν =>
      (h : HeckeAlgebra μ) (Cartan.diagPow F n ν) / (H ν : HeckeAlgebra μ) (Cartan.diagPow F n ν)
    set h' := h - ∑ ν ∈ Top, c ν • H ν
    have hsum : satakeTransform μ (∑ ν ∈ Top, c ν • H ν) ∈ symmetricLaurent n := by
      rw [map_sum]
      refine Subalgebra.sum_mem _ fun ν hν => ?_
      rw [map_smul, hHs ν hν]
      exact Subalgebra.smul_mem _ (orbitSum_mem ν) _
    have hh' : ∀ g, (h' : HeckeAlgebra μ) g ≠ 0 → defect (cartanType F n g) < k := by
      intro g hg
      by_contra hge
      push Not at hge
      apply hg
      have happ : (h' : HeckeAlgebra μ) g =
          (h : HeckeAlgebra μ) g - ∑ ν ∈ Top, c ν * (H ν : HeckeAlgebra μ) g := by
        simp only [h', HeckeAlgebraLevel.val_sub, HeckeAlgebra.coe_sub, Pi.sub_apply, apply_sum,
          HeckeAlgebraLevel.val_smul, HeckeAlgebra.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [happ]
      have hzero : ∀ ν ∈ Top, ν ≠ cartanType F n g → (H ν : HeckeAlgebra μ) g = 0 := by
        intro ν hν hne
        by_contra hH
        have := defect_lt (hHle ν hν g hH) (Ne.symm hne)
        rw [(hTop ν hν).2] at this
        omega
      by_cases hmem : cartanType F n g ∈ Top
      · rw [Finset.sum_eq_single_of_mem _ hmem fun ν hν hne => by rw [hzero ν hν hne, mul_zero]]
        rw [apply_eq_apply_cartanType h g, apply_eq_apply_cartanType (H (cartanType F n g)) g]
        simp only [c]
        rw [div_mul_cancel₀ _ (hHne _ hmem), sub_self]
      · rw [Finset.sum_eq_zero fun ν hν => by
          rw [hzero ν hν fun he => hmem (he ▸ hν), mul_zero], sub_zero]
        by_contra hg0
        have hdef : defect (cartanType F n g) = k := by
          have := hh g hg0
          omega
        exact hmem (Finset.mem_image.2 ⟨QuotientGroup.mk g, Finset.mem_filter.2
          ⟨mk_mem_cosetSupport hg0, by rw [apply_out]; exact hg0, by rw [cartanType_out]; exact hdef⟩,
          cartanType_out g⟩)
    have heq : h = h' + ∑ ν ∈ Top, c ν • H ν := by
      simp only [h', sub_add_cancel]
    rw [heq, map_add]
    exact Subalgebra.add_mem _ (ih h' hh') hsum
end GroundTheory.Automorphic.Spherical
