-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.coeff_satake_ne_zero_of_maximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:30:40.359369+00:00
-- url     : https://prove2.me/submissions/f1768185-2bcc-4548-adeb-8c3993408931

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Theorems.hex_40.hex_f4.Thm_GroundTheory_Automorphic_Spherical_domLE_cartanType
import Theorems.hex_d6.hex_1e.Thm_GroundTheory_Automorphic_Spherical_mk_mem_cosetSupport
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_38.hex_93.Thm_GroundTheory_Automorphic_Iwasawa_iwasawaExponent_torusPow
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c2.hex_7f.Thm_GroundTheory_Automorphic_Spherical_apply_eq_apply_cartanType
import Theorems.hex_5b.hex_ae.Thm_GroundTheory_Automorphic_Spherical_apply_out
import Theorems.hex_fc.hex_4a.Thm_GroundTheory_Automorphic_Spherical_diagPow_eq_torusPow
import Theorems.hex_e0.hex_75.Thm_GroundTheory_Automorphic_Spherical_iwasawaExponent_out
import Theorems.hex_49.hex_36.Thm_GroundTheory_Automorphic_Spherical_satake_coeff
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
theorem _root_.solution {h : SphericalHecke μ (F := F) (n := n)} {ν : Fin n → ℤ}
    (hc : (h : HeckeAlgebra μ) (Cartan.diagPow F n ν) ≠ 0)
    (hmax : ∀ g, (h : HeckeAlgebra μ) g ≠ 0 → DomLE ν (cartanType F n g) → cartanType F n g = ν) :
    (satake μ h).coeff ν ≠ 0 := by
  classical
  rw [satake_coeff]
  set c := (h : HeckeAlgebra μ) (Cartan.diagPow F n ν)
  have hclaim : ∀ x ∈ cosetSupport h,
      (if iwasawaExponent F n x.out = ν then (h : HeckeAlgebra μ) x.out else 0) =
        if iwasawaExponent F n x.out = ν ∧ (h : HeckeAlgebra μ) x.out ≠ 0 then c else 0 := by
    intro x _
    by_cases hxz : (h : HeckeAlgebra μ) x.out = 0
    · simp [hxz]
    by_cases hi : iwasawaExponent F n x.out = ν
    · rw [if_pos hi, if_pos ⟨hi, hxz⟩]
      have hd := domLE_cartanType x.out
      rw [hi] at hd
      rw [apply_eq_apply_cartanType, hmax x.out hxz hd]
    · rw [if_neg hi, if_neg fun h' => hi h'.1]
  rw [Finset.sum_congr rfl hclaim, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hν : iwasawaExponent F n (Cartan.diagPow F n ν) = ν := by
    rw [diagPow_eq_torusPow, iwasawaExponent_torusPow]
  have hmem : (QuotientGroup.mk (Cartan.diagPow F n ν) : GL (Fin n) F ⧸ integralGL F n) ∈
      (cosetSupport h).filter (fun x => iwasawaExponent F n x.out = ν ∧
        (h : HeckeAlgebra μ) x.out ≠ 0) := by
    refine Finset.mem_filter.2 ⟨mk_mem_cosetSupport hc, ?_, ?_⟩
    · rw [iwasawaExponent_out, hν]
    · rw [apply_out]
      exact hc
  have hK : (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2
      (measureReal_compactOpen_pos μ (isCompact_integralGL F n) (isOpen_integralGL F n)).ne'
  exact mul_ne_zero hK (mul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨_, hmem⟩)) hc)
end GroundTheory.Automorphic.Spherical
