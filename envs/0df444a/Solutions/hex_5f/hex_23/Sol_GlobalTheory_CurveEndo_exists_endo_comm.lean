-- Prove2me | solution 1 for GlobalTheory.CurveEndo.exists_endo_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:09:14.382064+00:00
-- url     : https://prove2.me/submissions/5a3a67e8-fcb8-451b-8e17-771e42228702

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_5a.hex_76.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHomOfLinearScalingHermForm
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_10.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfSumEmbeddingSmul
import Definitions.hex_3d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsLieCombOneIffComp
import Definitions.hex_e7.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCmEndomorphismCommConjugation
import Theorems.hex_3a.hex_b5.Thm_GlobalTheory_CurveEndo_comm_of_fixed
import Theorems.hex_1c.hex_6e.Thm_GlobalTheory_CurveEndo_rt0_conj_neg_ne_zero
import Theorems.hex_5c.hex_8b.Thm_GlobalTheory_CurveEndo_mem_lattice
import Theorems.hex_5f.hex_43.Thm_GlobalTheory_CurveEndo_exists_norm
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f1.hex_9d.Thm_GlobalTheory_exists_hom_of_linear_scaling_hermForm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CurveEndo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CurveEndo
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (C : Curve H), ∃ W : C.P.A ⟶ C.P.A, IsMonHom W ∧ (∀ z, C.pt z ≫ W.left = C.pt (wC H (0, 1) * z)) ∧ (∀ z z', C.pt z = C.pt z' ↔ ∃ a, z - z' = wC H a) ∧ (∀ x : Sp ℂ ⟶ C.P.A.left, x ≫ C.P.A.hom = 𝟙 _ → ∃ z, C.pt z = x) ∧ ∀ τ : ℂ ≃+* ℂ, τ H.rt0 = H.rt0 → ∀ io : C.P.A.left ⟶ C.P.A.left, IsGrpPullback C.P.A C.P.A (spMap (τ : ℂ →+* ℂ)) io → W.left ≫ io = io ≫ W.left := by
  intro E _ _ _ H C
  obtain ⟨Hm, χ, Ef, hA, hd, he, hθ, -⟩ := C.theta
  obtain ⟨n, hn⟩ := exists_norm H
  have hsq := H.sqrt_neg_disc_sq
  have hα : wC H (0, 1) = (1 + H.rt0) / 2 := by simp [wC]
  obtain ⟨W, hW, hF⟩ := exists_hom_of_linear_scaling_hermForm C.P C.P C.u C.u Hm χ Hm χ hA hA
    (fun k => (hθ k).2) (fun k => (hθ k).1) (wC H (0, 1) • LinearMap.id) n
    (fun l hl => by
      obtain ⟨a, rfl⟩ := (mem_lattice C l).1 hl
      refine (mem_lattice C _).2 ⟨(-(n * a.2), a.1 + a.2), ?_⟩
      funext _
      simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul, wC]
      push_cast
      linear_combination (C.c * a.2 / 4) * hsq - (C.c * a.2 / 4) * hn)
    (fun x y => by
      have e : wC H (0, 1) * starRingEnd ℂ (wC H (0, 1)) = n := by
        rw [hα, map_div₀, map_add, rt0_conj_neg_ne_zero, map_one, map_ofNat]
        linear_combination (-1 / 4 : ℂ) * hsq + (1 / 4 : ℂ) * hn
      simp only [LinearMap.smul_apply, LinearMap.id_apply, hermForm, star_smul, Matrix.mulVec_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [← e, ← _root_.mul_assoc, _root_.mul_comm (wC H (0, 1))]
      rfl)
  refine ⟨W, hW, fun z => ?_, fun z z' => ?_, fun x hx => ?_, fun τ hτ io h => ?_⟩
  · unfold Curve.pt
    rw [← Over.comp_left, ← hF]
    congr 2
    funext _
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have e := C.u.ex_add (fun _ => C.c * (z - z')) (fun _ => C.c * z')
    have e' : ((fun _ => C.c * (z - z')) + fun _ => C.c * z' : Fin C.P.g → ℂ) = fun _ => C.c * z := by
      funext _
      simp only [Pi.add_apply]
      ring
    rw [e'] at e
    have e₁ : C.pt z = C.pt z' ↔ C.u.ex (fun _ => C.c * z) = C.u.ex (fun _ => C.c * z') :=
      ⟨fun h => Over.OverMorphism.ext h, fun h => congrArg (fun t => t.left) h⟩
    rw [e₁, e, mul_eq_right, C.u.ker, mem_lattice]
    refine exists_congr fun a => ⟨fun h => ?_, fun h => by rw [h]⟩
    exact mul_left_cancel₀ C.c_ne (congrFun h ⟨0, by rw [C.g_eq]; omega⟩)
  · obtain ⟨z, hz⟩ := C.u.ex_onto (Over.homMk x hx)
    have hg := C.g_eq
    refine ⟨z ⟨0, by omega⟩ / C.c, ?_⟩
    have : (fun _ => C.c * (z ⟨0, by omega⟩ / C.c)) = z := by
      funext j
      rw [mul_div_cancel₀ _ C.c_ne]
      congr 1
      exact Fin.ext (by have := j.2; simp only; omega)
    unfold Curve.pt
    rw [this, hz]
    rfl
  · refine comm_of_fixed C.P C.g_eq C.u hd he W (wC H (0, 1)) hF τ ?_ io h
    rw [hα, map_div₀, map_add, hτ, map_one, map_ofNat]
end GlobalTheory.CurveEndo
