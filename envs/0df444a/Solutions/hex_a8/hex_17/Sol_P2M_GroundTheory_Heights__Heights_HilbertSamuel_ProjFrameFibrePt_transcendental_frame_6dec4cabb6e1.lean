-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_transcendental_frame_6dec4cabb6e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:05:13.87166+00:00
-- url     : https://prove2.me/submissions/1aca790c-850e-4c30-acb7-71b34304e864

import Mathlib
import Definitions.hex_ea.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameFibrePt
import Definitions.hex_50.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_POneBlockPointDeg
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_fe.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameFibrePt
import Theorems.hex_25.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_x__frame_ne_zero_ac3efa157388
import Theorems.hex_ba.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_aeval_scaled_eq_zero_dfb0a5f29d81
import Theorems.hex_40.hex_80.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameFibrePt_exists_clear_poly_e7f58e02fa86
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
theorem _root_.solution (hF : IsProjFrame x e) : Transcendental G.Φ (G.x' (aV D (e 0).2)) := by
  rw [transcendental_iff]
  intro Q hQ
  obtain ⟨b, hb, F, hbF⟩ := exists_clear_poly G Q
  set evx := (aeval G.x : MRing (GlobalTheory (Fin (D + 1))) →ₐ[ℤ] G.Φ).toRingHom with hevx
  set ren := (rename (inrV (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1)))) :
    MRing (GlobalTheory (Fin (D + 1))) →ₐ[ℤ] MRing (Sum.elim (GlobalTheory κ) (GlobalTheory (Fin (D + 1))))).toRingHom with hren
  set Fz : MRing (Sum.elim (GlobalTheory κ) (GlobalTheory (Fin (D + 1)))) := F.eval₂ ren (X (aV D (e 0).2)) with hFz
  have hcx : (aeval G.x' : MRing (Sum.elim (GlobalTheory κ) (GlobalTheory (Fin (D + 1)))) →ₐ[ℤ] G.Φ').toRingHom.comp ren =
      (algebraMap G.Φ G.Φ').comp evx := by
    refine MvPolynomial.ringHom_ext (fun r => by simp) (fun q => ?_)
    simp [hren, hevx, G.compat]
  have hFz0 : Fz ∈ graphP x e := by
    rw [← G.genericFibre_ker_target, RingHom.mem_ker]
    change (aeval G.x' : MRing (Sum.elim (GlobalTheory κ) (GlobalTheory (Fin (D + 1)))) →ₐ[ℤ] G.Φ').toRingHom Fz = 0
    rw [hFz, Polynomial.hom_eval₂, hcx, ← Polynomial.eval₂_map, ← hbF, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rw [← Polynomial.aeval_def, hQ, mul_zero]
  have hz := aeval_scaled_eq_zero G hF hFz0
  set ℓ := algebraMap G.Φ' (RatFunc G.Φ') with hℓ
  have hu : ℓ (G.x' (aV D (e 0).2)) ≠ 0 := (map_ne_zero ℓ).2 (x'_frame_ne_zero G hF)
  set z := fun v : Σ k, Sum.elim (GlobalTheory κ) (GlobalTheory (Fin (D + 1))) k =>
      ℓ (G.x' v) * Sum.elim (fun _ => (ℓ (G.x' (aV D (e 0).2)))⁻¹ * RatFunc.X) (fun _ => 1) v.1 with hz_def
  have hcz : (aeval z : MRing (Sum.elim (GlobalTheory κ) (GlobalTheory (Fin (D + 1)))) →ₐ[ℤ] RatFunc G.Φ').toRingHom.comp ren =
      (ℓ.comp (algebraMap G.Φ G.Φ')).comp evx := by
    refine MvPolynomial.ringHom_ext (fun r => by simp) (fun q => ?_)
    simp [hren, hevx, hz_def, inrV]
    rw [← G.compat q]
    rfl
  have hzu : (aeval z : MRing (Sum.elim (GlobalTheory κ) (GlobalTheory (Fin (D + 1)))) →ₐ[ℤ] RatFunc G.Φ').toRingHom
      (X (aV D (e 0).2)) = RatFunc.X := by
    simp [hz_def]
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  have h2 : (aeval z : MRing (Sum.elim (GlobalTheory κ) (GlobalTheory (Fin (D + 1)))) →ₐ[ℤ] RatFunc G.Φ').toRingHom Fz = 0 := hz
  rw [hFz, Polynomial.hom_eval₂, hcz, hzu, ← Polynomial.eval₂_map, ← hbF] at h2

  have h3 : algebraMap (Polynomial G.Φ') (RatFunc G.Φ')
      ((Polynomial.C (aeval G.x b) * Q).map (algebraMap G.Φ G.Φ')) = 0 := by
    rw [← h2, ← Polynomial.eval₂_C_X (p := (Polynomial.C (aeval G.x b) * Q).map (algebraMap G.Φ G.Φ')),
      Polynomial.hom_eval₂, Polynomial.eval₂_map, RatFunc.algebraMap_X]
    congr 1
  rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective G.Φ'),
    Polynomial.map_eq_zero_iff (algebraMap G.Φ G.Φ').injective, mul_eq_zero, Polynomial.C_eq_zero] at h3
  exact h3.resolve_left hb
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjFrameFibrePt
