-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.mul_mem_minusculeSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T14:30:58.155187+00:00
-- url     : https://prove2.me/submissions/9753f694-a412-4a5a-84f1-8ba4db70b886

import Mathlib
import Definitions.hex_36.hex_76.Def_GroundTheory_AutomorphicForms_SphericalTriangular
import Definitions.hex_12.hex_e1.Def_GroundTheory_AutomorphicForms_SphericalMinuscule
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_da.hex_bd.Thm_GroundTheory_Automorphic_Spherical_mbdd_zero_iff
import Theorems.hex_cc.hex_3b.Thm_GroundTheory_Automorphic_Spherical_bdd_neg_one_iff
import Theorems.hex_fe.hex_80.Thm_GroundTheory_Automorphic_Spherical_mul_mem_of_forall_mem
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_ae.hex_ba.Thm_GroundTheory_Automorphic_Spherical_valuation_det_eq_one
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
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open ValuativeRel (valuation)
open scoped ValuativeRel
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {k : ℕ} {g a b : GL (Fin n) F} (hg : g ∈ minusculeSet F n k)
    (ha : a ∈ integralGL F n) (hb : b ∈ integralGL F n) : a * g * b ∈ minusculeSet F n k := by
  obtain ⟨h1, h2, h3⟩ := hg
  have ha' := (mem_integralGL_iff F n).1 ha
  have hb' := (mem_integralGL_iff F n).1 hb
  refine ⟨fun i j => ?_, fun i j => ?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact mul_mem_of_forall_mem (mul_mem_of_forall_mem ha'.1 h1) hb'.1 i j
  · rw [← bdd_neg_one_iff]
    have hmat : (((a * g * b)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
        (b⁻¹ : GL (Fin n) F) * ((g⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
          ((a⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) := by
      rw [_root_.mul_inv_rev, _root_.mul_inv_rev, ← mul_assoc, Units.val_mul, Units.val_mul]
    have := ((mbdd_zero_iff.2 hb'.2).mul (fun i j => bdd_neg_one_iff.2 (h2 i j))).mul
      (mbdd_zero_iff.2 ha'.2)
    rw [← hmat] at this
    simpa using this i j
  · rw [Units.val_mul, Units.val_mul, det_mul, det_mul, map_mul, map_mul,
      valuation_det_eq_one ha, valuation_det_eq_one hb, h3, one_mul, mul_one]
end GroundTheory.Automorphic.Spherical
