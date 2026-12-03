-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_ratio_isIntegral_702286c5a46b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:31:57.882207+00:00
-- url     : https://prove2.me/submissions/b4056451-6b37-4105-9556-675c9d2fe6f8

import Mathlib
import Definitions.hex_ea.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameFibrePt
import Definitions.hex_50.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_POneBlockPointDeg
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_fe.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameFibrePt
import Theorems.hex_99.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_inl_mul_eq_zero_cc2cfcf777ce
import Theorems.hex_b6.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_frame_ratio_0a7b39f5b5bc
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_e2.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_coneMap_rename
import Theorems.hex_57.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isIntegralElem_coneMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ] {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {x : Ix κ → Ω}
  {e : Fin (D + 1) → Ix κ}
variable (G : GenFibre (inrV (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1)))) (graphP x e))
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
theorem _root_.solution (hF : IsProjFrame x e) (i : κ) :
    IsIntegral G.Φ (G.x' (aV D i) / G.x' (aV D (e 0).2)) := by
  obtain ⟨p, hmon, hp⟩ := isIntegralElem_coneMap x e hF (X ⟨(), i⟩)
  set F : MRing (GlobalTheory κ) :=
    p.eval₂ (rename e : MvPolynomial (Fin (D + 1)) ℤ →ₐ[ℤ] MRing (GlobalTheory κ)).toRingHom (X ⟨(), i⟩) with hFdef
  have hF0 : F ∈ coordIdeal ℤ x := by
    rw [coordIdeal, RingHom.mem_ker]
    have e1 : (coneMap ℤ x : MRing (GlobalTheory κ) →ₐ[ℤ] Polynomial Ω).toRingHom.comp
        (rename e : MvPolynomial (Fin (D + 1)) ℤ →ₐ[ℤ] MRing (GlobalTheory κ)).toRingHom =
        (coneMap ℤ (x ∘ e) : MvPolynomial (Fin (D + 1)) ℤ →+* Polynomial Ω) :=
      RingHom.ext fun q => coneMap_rename x e q
    change (coneMap ℤ x : MRing (GlobalTheory κ) →ₐ[ℤ] Polynomial Ω).toRingHom F = 0
    rw [hFdef, Polynomial.hom_eval₂, e1]
    exact hp
  have h0 := aeval_inl_mul_eq_zero G hF0 (RingHom.id G.Φ') (G.x' (aV D (e 0).2))⁻¹
  set t : Ix κ → G.Φ' := fun p => RingHom.id G.Φ' (G.x' (aV D p.2)) * (G.x' (aV D (e 0).2))⁻¹ with ht
  set cc : Fin (D + 1) → G.Φ := fun k => G.x ⟨(), k⟩ / G.x ⟨(), 0⟩ with hcc
  have e2 : (aeval t : MRing (GlobalTheory κ) →ₐ[ℤ] G.Φ').toRingHom.comp
      (rename e : MvPolynomial (Fin (D + 1)) ℤ →ₐ[ℤ] MRing (GlobalTheory κ)).toRingHom =
      (algebraMap G.Φ G.Φ').comp (aeval cc : MvPolynomial (Fin (D + 1)) ℤ →ₐ[ℤ] G.Φ).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => by simp) (fun k => ?_)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, aeval_X]
    rw [hcc, ← frame_ratio G hF k, ht]
    simp [div_eq_mul_inv]
  have e3 : G.x' (aV D i) / G.x' (aV D (e 0).2) =
      (aeval t : MRing (GlobalTheory κ) →ₐ[ℤ] G.Φ').toRingHom (X ⟨(), i⟩) := by
    simp [ht, div_eq_mul_inv]
  refine ⟨p.map (aeval cc : MvPolynomial (Fin (D + 1)) ℤ →ₐ[ℤ] G.Φ).toRingHom, hmon.map _, ?_⟩
  rw [Polynomial.eval₂_map, ← e2, e3, ← Polynomial.hom_eval₂, ← hFdef]
  exact h0
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
