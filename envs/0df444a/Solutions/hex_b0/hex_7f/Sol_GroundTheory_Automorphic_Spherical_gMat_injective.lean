-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.gMat_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:43:55.896588+00:00
-- url     : https://prove2.me/submissions/d2eb09f9-b134-42c1-bdbf-17bc7fcd239a

import Mathlib
import Definitions.hex_36.hex_76.Def_GroundTheory_AutomorphicForms_SphericalTriangular
import Definitions.hex_12.hex_e1.Def_GroundTheory_AutomorphicForms_SphericalMinuscule
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_1e.hex_48.Thm_GroundTheory_Automorphic_Spherical_residue_residueLift
import Theorems.hex_7b.hex_80.Thm_GroundTheory_Automorphic_Spherical_coe_unipC
import Theorems.hex_a7.hex_f4.Thm_GroundTheory_Automorphic_Spherical_coe_unipC_inv
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_31.hex_7f.Thm_GroundTheory_Automorphic_Iwasawa_coe_torusPow
import Theorems.hex_d1.hex_a4.Thm_GroundTheory_Automorphic_Iwasawa_torusPow_neg
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_73.hex_1b.Thm_GroundTheory_Automorphic_Spherical_bdd_of_mem
import Theorems.hex_0d.hex_6f.Thm_GroundTheory_Automorphic_Spherical_bdd_zpow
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
theorem _root_.solution (S : Finset (Fin n)) :
    Function.Injective fun c : Pairs S → 𝓀[F] =>
      (QuotientGroup.mk (gMat S c) : GL (Fin n) F ⧸ integralGL F n) := by
  intro c c' h
  have hk : (gMat S c)⁻¹ * gMat S c' ∈ integralGL F n := QuotientGroup.eq.1 h
  have hint := ((mem_integralGL_iff F n).1 hk).1
  funext p
  obtain ⟨⟨b, a⟩, hb, ha, hba⟩ := p
  have hmat : (((gMat S c)⁻¹ * gMat S c' : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      diagonal (fun i => π ^ (-lamS S) i) * (1 + (cMat S c' - cMat S c)) *
        diagonal (fun i => π ^ lamS S i) := by
    rw [gMat, gMat, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, Units.val_mul, ← torusPow_neg,
      coe_torusPow, coe_torusPow, coe_unipC_inv, coe_unipC]
    have : (1 - cMat S c) * (1 + cMat S c') = 1 + (cMat S c' - cMat S c) := by
      rw [sub_mul, one_mul, mul_add, mul_one, cMat_mul_cMat, add_zero]
      abel
    rw [← this]
    simp only [Matrix.mul_assoc]
  have hentry : ((gMat S c)⁻¹ * gMat S c' : GL (Fin n) F) b a =
      π ^ (-1 : ℤ) * (cMat S c' b a - cMat S c b a) := by
    have h1 : lamS S b = 1 := if_pos hb
    have h2 : lamS S a = 0 := if_neg ha
    have := congrFun (congrFun hmat b) a
    rw [mul_diagonal, diagonal_mul] at this
    rw [this]
    simp only [Pi.neg_apply, h1, h2, zpow_zero, mul_one, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply_ne (ne_of_lt hba), zero_add]
  have hmem := hint b a
  rw [hentry] at hmem
  have hbdd : Bdd F 1 (cMat S c' b a - cMat S c b a) := by
    have := (bdd_of_mem hmem).mul (bdd_zpow (F := F) 1)
    rwa [zero_add, mul_comm, ← mul_assoc, ← zpow_add₀ (Cartan.uniformizer_ne_zero F),
      add_neg_cancel, zpow_zero, one_mul] at this
  have hpair : (b, a).1 ∈ S ∧ (b, a).2 ∉ S ∧ (b, a).1 < (b, a).2 := ⟨hb, ha, hba⟩
  simp only [cMat, dif_pos hpair] at hbdd
  have hmax : residueLift F (c' ⟨(b, a), hpair⟩) - residueLift F (c ⟨(b, a), hpair⟩) ∈
      IsLocalRing.maximalIdeal 𝒪[F] := by
    have := (mem_maximalIdeal_pow_iff F (m := 1)
      (y := residueLift F (c' ⟨(b, a), hpair⟩) - residueLift F (c ⟨(b, a), hpair⟩))).2 (by
        rw [pow_one]
        push_cast
        simpa [Bdd] using hbdd)
    rwa [pow_one] at this
  have := (IsLocalRing.residue_eq_zero_iff _).2 hmax
  rw [map_sub, residue_residueLift, residue_residueLift, sub_eq_zero] at this
  exact this.symm
end GroundTheory.Automorphic.Spherical
