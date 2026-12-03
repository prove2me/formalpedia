-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_graph_cross_bd3a2ef0a643
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:32:08.113577+00:00
-- url     : https://prove2.me/submissions/52735247-8102-499c-afe4-9d0e82ed5033

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
import Definitions.hex_fc.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionNormSqExtension
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_b8.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_analyticAt_eval_8accfd5c1d4e
import Theorems.hex_8b.hex_36.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_cross_mem_de9f439ff48e
import Theorems.hex_65.hex_04.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_eval_rename_old_49b8b8727d3f
import Theorems.hex_a1.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_fderiv_eq_zero_of_tangent_5c53403a2a70
import Theorems.hex_ed.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_oldL_apply_d58a5a6c7c80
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {N : ℕ}
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {A : HermLine ι} {m : ℕ} {v : Fin N → Ω}
  {d e : (∀ k, ι k) → K → ℕ} {G : (∀ k, ι k) → Fin N → MRing ι} {F : Finset (MRing ι × (K → ℕ))}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
theorem _root_.solution (hGy : ∀ c j, aeval y (G c j) = v j * aeval y (chartMon c (d c)))
    (hG : ∀ c j, IsMultiHomog (G c j) (e c)) (c₀ : ∀ k, ι k)
    {z w : (Σ k, addIdx ι N k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal (addBlock y v)))
    (hw : IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal (addBlock y v)) z w) (j j' : Fin N) :
    z ⟨none, j⟩ * ev (G c₀ j') (basePart₂ z) = z ⟨none, j'⟩ * ev (G c₀ j) (basePart₂ z) ∧
      w ⟨none, j⟩ * ev (G c₀ j') (basePart₂ z) + z ⟨none, j⟩ * fderiv ℂ (ev (G c₀ j')) (basePart₂ z) (basePart₂ w) =
        w ⟨none, j'⟩ * ev (G c₀ j) (basePart₂ z) + z ⟨none, j'⟩ * fderiv ℂ (ev (G c₀ j)) (basePart₂ z) (basePart₂ w) := by
  have hmem := cross_mem (v := v) (hG c₀ j) (hG c₀ j') j j' (by rw [hGy, hGy]; ring)
  have hfun : (fun z' : (Σ k, addIdx ι N k) → ℂ => eval z' (map (Int.castRingHom ℂ)
      (X ⟨none, j⟩ * rename (oldEmb ι N) (G c₀ j') - X ⟨none, j'⟩ * rename (oldEmb ι N) (G c₀ j)))) =
      fun z' => z' ⟨none, j⟩ * ev (G c₀ j') (oldL ι N z') - z' ⟨none, j'⟩ * ev (G c₀ j) (oldL ι N z') := by
    funext z'
    simp only [map_sub, map_mul, map_X, eval_X, eval_rename_old]
    rfl
  refine ⟨?_, ?_⟩
  · have h0 := hz.2 _ hmem
    simp only [map_sub, map_mul, map_X, eval_X, eval_rename_old] at h0
    exact sub_eq_zero.mp h0
  · have h0 := fderiv_eq_zero_of_tangent hw hmem
    have hd : ∀ j'', HasFDerivAt (fun z' : (Σ k, addIdx ι N k) → ℂ => ev (G c₀ j'') (oldL ι N z'))
        ((fderiv ℂ (ev (G c₀ j'')) (oldL ι N z)).comp (oldL ι N)) z :=
      fun j'' => ((analyticAt_eval _ _).differentiableAt.hasFDerivAt).comp z (oldL ι N).hasFDerivAt
    have hH := ((hasFDerivAt_apply (𝕜 := ℂ) (⟨none, j⟩ : Σ k, addIdx ι N k) z).mul (hd j')).sub
      ((hasFDerivAt_apply (𝕜 := ℂ) (⟨none, j'⟩ : Σ k, addIdx ι N k) z).mul (hd j))
    have hH' : HasFDerivAt (fun z' : (Σ k, addIdx ι N k) → ℂ =>
        z' ⟨none, j⟩ * ev (G c₀ j') (oldL ι N z') - z' ⟨none, j'⟩ * ev (G c₀ j) (oldL ι N z')) _ z := hH
    rw [hfun, hH'.fderiv] at h0
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, oldL_apply] at h0
    linear_combination h0
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
