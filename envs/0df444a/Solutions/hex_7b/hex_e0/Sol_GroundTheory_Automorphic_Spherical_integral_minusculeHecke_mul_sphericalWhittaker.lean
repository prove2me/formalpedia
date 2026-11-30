-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.integral_minusculeHecke_mul_sphericalWhittaker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:00:40.301233+00:00
-- url     : https://prove2.me/submissions/44618095-d389-4b74-8440-2d790ae5db7c

import Mathlib
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Theorems.hex_5d.hex_78.Thm_GroundTheory_Automorphic_Spherical_iwasawaUnip_mem
import Theorems.hex_12.hex_5f.Thm_GroundTheory_Automorphic_Spherical_iwasawaInt_mem
import Theorems.hex_d9.hex_6f.Thm_GroundTheory_Automorphic_Spherical_eq_iwasawa
import Theorems.hex_aa.hex_35.Thm_GroundTheory_Automorphic_Spherical_sphericalWhittaker_mul_left
import Theorems.hex_90.hex_92.Thm_GroundTheory_Automorphic_Spherical_sphericalWhittaker_mul_right
import Theorems.hex_b1.hex_91.Thm_GroundTheory_Automorphic_Spherical_integral_hecke_mul_left
import Theorems.hex_23.hex_7e.Thm_GroundTheory_Automorphic_Spherical_integral_minusculeHecke_mul_sphericalWhittaker_torusPow
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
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
local notation "π" => (GLnLocal.uniformizer F : F)
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue''
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {ψ₀ : AddChar F ℂ}
    (hψ₀ : ∀ x ∈ 𝒪[F], ψ₀ x = 1) (hψ₁ : ∃ x : F, π * x ∈ 𝒪[F] ∧ ψ₀ x ≠ 1) (z : Fin n → ℂˣ)
    {r : ℕ} (hr : r ≤ n) (g : GL (Fin n) F) :
    ∫ x, (minusculeHecke μ r : HeckeAlgebra μ) x * sphericalWhittaker ψ₀ z (g * x) ∂μ =
      evalAt z (satakeTransform μ (minusculeHecke μ r)) * sphericalWhittaker ψ₀ z g := by
  have hg := eq_iwasawa g
  set u := iwasawaUnip g
  set e := iwasawaExponent F n g
  set k := iwasawaInt g
  have hu : u ∈ unipotent F n := iwasawaUnip_mem g
  have hk : k ∈ integralGL F n := iwasawaInt_mem g
  have h1 : ∀ x, sphericalWhittaker ψ₀ z (g * x) =
      Whittaker.psiN ψ₀ u * sphericalWhittaker ψ₀ z (torusPow F n e * (k * x)) := by
    intro x
    rw [← sphericalWhittaker_mul_left hψ₀ z hu]
    congr 1
    rw [hg]
    group
  simp only [h1]
  rw [show (fun x => (minusculeHecke μ r : HeckeAlgebra μ) x * (Whittaker.psiN ψ₀ u *
      sphericalWhittaker ψ₀ z (torusPow F n e * (k * x)))) = fun x => Whittaker.psiN ψ₀ u *
      ((minusculeHecke μ r : HeckeAlgebra μ) x * sphericalWhittaker ψ₀ z (torusPow F n e * (k * x)))
      by funext x; ring, integral_const_mul,
    integral_hecke_mul_left (minusculeHecke μ r) (fun y => sphericalWhittaker ψ₀ z (torusPow F n e * y)) hk,
    integral_minusculeHecke_mul_sphericalWhittaker_torusPow hψ₀ hψ₁ z hr e]
  conv_rhs => rw [hg, sphericalWhittaker_mul_right hψ₀ z _ hk, sphericalWhittaker_mul_left hψ₀ z hu]
  ring
end GroundTheory.Automorphic.Spherical
