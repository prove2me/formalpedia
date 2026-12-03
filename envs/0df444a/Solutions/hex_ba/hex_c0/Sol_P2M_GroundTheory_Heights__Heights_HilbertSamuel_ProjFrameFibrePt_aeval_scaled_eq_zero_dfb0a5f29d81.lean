-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_scaled_eq_zero_dfb0a5f29d81
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:09:38.988755+00:00
-- url     : https://prove2.me/submissions/4c7c3207-7f1a-4a22-b637-2d0d433ba53f

import Mathlib
import Definitions.hex_ea.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameFibrePt
import Definitions.hex_50.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_POneBlockPointDeg
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_fe.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameFibrePt
import Theorems.hex_f5.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_graphMap_inl_d27bc10e0513
import Theorems.hex_9e.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_graphMap_inr_0635726e7f7d
import Theorems.hex_f0.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_eval__inl_mul_eq_zero_41ef77c05822
import Theorems.hex_e0.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_x__frame_mul_f7cda7147f4c
import Theorems.hex_25.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_x__frame_ne_zero_ac3efa157388
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_39.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_linForm_projMat_451b8a586017
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
theorem _root_.solution (hF : IsProjFrame x e) {F : MRing (Sum.elim (GlobalTheory κ) (GlobalTheory (Fin (D + 1))))}
    (hF' : F ∈ graphP x e) :
    aeval (fun v : Σ k, Sum.elim (GlobalTheory κ) (GlobalTheory (Fin (D + 1))) k =>
      algebraMap G.Φ' (RatFunc G.Φ') (G.x' v) *
        Sum.elim (fun _ => (algebraMap G.Φ' (RatFunc G.Φ') (G.x' (aV D (e 0).2)))⁻¹ * RatFunc.X)
          (fun _ => 1) v.1) F = 0 := by
  set ℓ := algebraMap G.Φ' (RatFunc G.Φ') with hℓ
  have hu : ℓ (G.x' (aV D (e 0).2)) ≠ 0 := (map_ne_zero ℓ).2 (x'_frame_ne_zero G hF)
  have hW : (RatFunc.X : RatFunc G.Φ') ≠ 0 := RatFunc.X_ne_zero
  set s := (ℓ (G.x' (aV D (e 0).2)))⁻¹ * RatFunc.X with hs
  let lam0 : MRing (GlobalTheory κ) ⧸ coordIdeal ℤ x →+* RatFunc G.Φ' :=
    Ideal.Quotient.lift _
      (eval₂Hom (Int.castRingHom (RatFunc G.Φ')) (fun p : Ix κ => ℓ (G.x' (aV D p.2)) * s))
      (fun f hf => eval₂_inl_mul_eq_zero G hf ℓ s)
  let lam : MvPolynomial Unit (MRing (GlobalTheory κ) ⧸ coordIdeal ℤ x) →+* RatFunc G.Φ' :=
    eval₂Hom lam0 fun _ => ℓ (G.x' (bV κ 0)) / RatFunc.X
  have hcomp : lam.comp (graphMap (coordIdeal ℤ x) (linForm (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1))) (projMat e))) =
      (aeval (fun v : Σ k, Sum.elim (GlobalTheory κ) (GlobalTheory (Fin (D + 1))) k =>
        ℓ (G.x' v) * Sum.elim (fun _ => s) (fun _ => 1) v.1)).toRingHom := by
    have hinl : ∀ i : κ, lam (graphMap (coordIdeal ℤ x) (linForm (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1)))
        (projMat e)) (X (aV D (⟨(), i⟩ : Ix κ).2))) = ℓ (G.x' (aV D i)) * s := by
      intro i
      rw [graphMap_inl]
      simp only [lam, lam0, coe_eval₂Hom, eval₂_C]
      erw [Ideal.Quotient.lift_mk]
      simp
    have hinr : ∀ j : Fin (D + 1), lam (graphMap (coordIdeal ℤ x) (linForm (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1)))
        (projMat e)) (X (bV κ j))) = ℓ (G.x' (bV κ j)) := by
      intro j
      have hj := congrArg ℓ (x'_frame_mul G (e := e) j)
      rw [map_mul, map_mul] at hj
      rw [graphMap_inr, ProjFrameGraph.linForm_projMat]
      simp [lam, lam0, hs]
      field_simp
      linear_combination hj
    refine MvPolynomial.ringHom_ext (fun r => by simp) ?_
    rintro ⟨(w | w), j⟩
    · cases w
      simpa using hinl j
    · cases w
      simpa using hinr j
  have h1 := DFunLike.congr_fun hcomp F
  rw [graphP, graphIdeal, RingHom.mem_ker] at hF'
  rw [RingHom.comp_apply, hF', map_zero] at h1
  exact h1.symm
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
