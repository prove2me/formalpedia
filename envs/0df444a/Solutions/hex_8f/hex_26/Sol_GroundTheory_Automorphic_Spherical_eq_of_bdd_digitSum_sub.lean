-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.eq_of_bdd_digitSum_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:31:58.479544+00:00
-- url     : https://prove2.me/submissions/6a84aaa7-f665-48e6-8cb4-aaa7abfdbe5a

import Mathlib
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_ec.hex_86.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedDegree
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_b2.hex_6e.Thm_GroundTheory_Automorphic_Spherical_Bdd_mono
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_d4.hex_46.Thm_GroundTheory_Automorphic_Spherical_Bdd_neg
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_73.hex_1b.Thm_GroundTheory_Automorphic_Spherical_bdd_of_mem
import Theorems.hex_0d.hex_6f.Thm_GroundTheory_Automorphic_Spherical_bdd_zpow
import Theorems.hex_1e.hex_48.Thm_GroundTheory_Automorphic_Spherical_residue_residueLift
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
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
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "ϖ" => (GLnLocal.uniformizer F : F)
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (m : ℕ) {a b : Fin m → 𝓀[F]}
    (h : Bdd F m (digitSum F m a - digitSum F m b)) : a = b := by
  induction m with
  | zero => exact funext fun t => t.elim0
  | succ m ih =>
    rw [digitSum_succ, digitSum_succ] at h
    set D := digitSum F m (Fin.tail a) - digitSum F m (Fin.tail b)
    have hD : D ∈ 𝒪[F] := Subring.sub_mem _ (digitSum_mem _ _) (digitSum_mem _ _)
    have hd : (residueLift F (a 0) : F) + ϖ * digitSum F m (Fin.tail a) -
        ((residueLift F (b 0) : F) + ϖ * digitSum F m (Fin.tail b)) =
        ((residueLift F (a 0) : F) - residueLift F (b 0)) + ϖ * D := by
      simp only [D]; ring
    rw [hd] at h
    have hϖD : Bdd F 1 (ϖ * D) := by
      have := (bdd_zpow (F := F) 1).mul (bdd_of_mem hD)
      rwa [zpow_one, add_zero] at this
    have h0 : Bdd F 1 ((residueLift F (a 0) : F) - residueLift F (b 0)) := by
      have := (h.mono (show (1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) by omega)).add hϖD.neg
      rwa [add_neg_cancel_right] at this
    have ha0 : a 0 = b 0 := by
      have hmax : residueLift F (a 0) - residueLift F (b 0) ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
        have := (mem_maximalIdeal_pow_iff F (m := 1)
          (y := residueLift F (a 0) - residueLift F (b 0))).2 (by
            rw [pow_one]
            push_cast
            simpa [Bdd] using h0)
        rwa [pow_one] at this
      have := (IsLocalRing.residue_eq_zero_iff _).2 hmax
      rw [map_sub, residue_residueLift, residue_residueLift, sub_eq_zero] at this
      exact this
    have htail : Bdd F m D := by
      rw [ha0, sub_self, zero_add] at h
      have := (bdd_zpow (F := F) (-1)).mul h
      rw [← mul_assoc, ← zpow_add_one₀ (Cartan.uniformizer_ne_zero F), neg_add_cancel, zpow_zero,
        one_mul] at this
      convert this using 1
      push_cast
      ring
    have ht := ih htail
    funext t
    refine Fin.cases ha0 (fun t => ?_) t
    exact congrFun ht t
end GroundTheory.Automorphic.Spherical
