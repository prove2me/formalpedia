-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.mul_tailSum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:28:42.313841+00:00
-- url     : https://prove2.me/submissions/9b0eb611-b889-4825-9291-10dd0c7abc30

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Theorems.hex_89.hex_29.Thm_GroundTheory_Automorphic_Spherical_tailSum_self
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_a4.hex_23.Thm_GroundTheory_Automorphic_Spherical_tailSum_succ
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
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {ν : Fin n → ℤ} (hν : Antitone ν) {m : ℕ} (hm : m ≤ n) :
    (n : ℤ) * tailSum ν hm ≤ m * ∑ i, ν i := by
  have key : ∀ k (hmk : m ≤ k), ∀ hk : k ≤ n, (k : ℤ) * tailSum ν hm ≤ m * tailSum ν hk := by
    intro k hmk
    induction k, hmk using Nat.le_induction with
    | base => intro _; rw [mul_comm]
    | succ k hmk ih =>
      intro hk1
      have hk : k ≤ n := by omega
      have ih' := ih hk
      rw [tailSum_succ ν hk1]
      set v := ν ⟨n - (k + 1), by omega⟩
      have hbound : tailSum ν hm ≤ m * v := by
        have : ∀ j : Fin m, ν (tailEmb hm j) ≤ v := fun j =>
          hν (show (⟨n - (k + 1), by omega⟩ : Fin n) ≤ tailEmb hm j by
            simp only [tailEmb, Fin.le_def]
            omega)
        calc tailSum ν hm = ∑ j : Fin m, ν (tailEmb hm j) := rfl
          _ ≤ ∑ _j : Fin m, v := Finset.sum_le_sum fun j _ => this j
          _ = m * v := by simp
      push_cast
      nlinarith
  have := key n hm le_rfl
  rwa [tailSum_self] at this
end GroundTheory.Automorphic.Spherical
