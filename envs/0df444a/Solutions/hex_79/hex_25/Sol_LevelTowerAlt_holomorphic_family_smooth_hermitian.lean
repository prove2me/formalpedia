-- Prove2me | solution 1 for LevelTowerAlt.holomorphic_family_smooth_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:49:09.615137+00:00
-- url     : https://prove2.me/submissions/1dfc209c-fcbc-42d6-ad9a-b386d9e5feb3

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
import Definitions.hex_cf.hex_d7.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_HolomorphicFamilySmoothHermitian
import Theorems.hex_50.hex_7d.Thm_LevelTowerAlt_Sg_posDef_Hm
import Theorems.hex_fb.hex_06.Thm_LevelTowerAlt_Sg_mul_entry
import Theorems.hex_a5.hex_e3.Thm_LevelTowerAlt_Sg_per_eq
import Theorems.hex_41.hex_92.Thm_LevelTowerAlt_Sg_frm_det
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_61.hex_f8.Thm_LevelTowerAlt_Sg_MS_const
import Theorems.hex_b1.hex_28.Thm_LevelTowerAlt_Sg_MS_mono
import Theorems.hex_ac.hex_25.Thm_LevelTowerAlt_Sg_MS_of_diff
import Theorems.hex_d2.hex_e9.Thm_LevelTowerAlt_Sg_herm_smooth
import Theorems.hex_9d.hex_f7.Thm_LevelTowerAlt_Sg_isPsh_of_tangent
import Theorems.hex_5b.hex_3a.Thm_LevelTowerAlt_Sg_local_frame
import Theorems.hex_bc.hex_15.Thm_LevelTowerAlt_Sg_logdet_psh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt.Sg
namespace LevelTowerAlt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (Ψ : Type) [Fintype Ψ] (n : ℕ) (U : Set (Fin n → ℂ)) (R : (Fin n → ℂ) → RiemLat E g Λ), IsOpen U → IsHolFam U R → (∀ i j, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => ((R t).Hm i j).re) U ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => ((R t).Hm i j).im) U) ∧ (∀ a x, DifferentiableOn ℂ (fun t => (R t).B a x) U) ∧ ∀ (m : ℕ) (u : Fin m → (Fin n → ℂ) → Fin g → ℂ), (∀ i, DifferentiableOn ℂ (u i) U) → (∀ t ∈ U, LinearIndependent ℂ fun i => u i t) → ReciprocityTheory.AnForm.A.IsPsh U fun t => Real.log ((R t).gram fun i => u i t).det.re := by
  intro E _ _ _ g Λ _ _ Ψ _ n U R hU hR
  rcases U.eq_empty_or_nonempty with rfl | ⟨t1, ht1⟩
  · refine ⟨fun i j => ⟨contDiffOn_empty, contDiffOn_empty⟩, fun a x => differentiableOn_empty, fun m u _ _ => ?_⟩
    exact isPsh_of_tangent (continuousOn_empty _) fun t0 h => absurd h (Set.notMem_empty t0)
  haveI := (R t1).free
  haveI := (R t1).fin
  let e : Module.Basis (Fin g ⊕ Fin g) ℤ Λ :=
    (Module.finBasisOfFinrankEq ℤ Λ (n := g + g) (by rw [(R t1).rank, two_mul])).reindex finSumFinEquiv.symm
  have hK : (frm (R t1).form e).det ≠ 0 := frm_det (R t1).unimod.1 e
  have hper : ∀ v : Fin g ⊕ Fin g → Λ, MS ℂ U fun t => per (R t) v := fun v =>
    MS.of_diff hU fun i j => differentiableOn_pi.1 (hR.2 (v i)) j
  have he : ∀ t ∈ U, per (R t) e * (R t).Hm * (per (R t) e)ᴴ - (per (R t) e * (R t).Hm * (per (R t) e)ᴴ)ᵀ =
      frm (R t1).form e := fun t ht => by rw [per_eq, hR.1 t ht t1 ht1]
  refine ⟨fun i j => ?_, fun a x t0 ht0 => ?_, fun m u hu hli => ?_⟩
  · have h := herm_smooth (H := fun t => (R t).Hm) (hper e) hK he i j
    exact ⟨Complex.reCLM.contDiff.comp_contDiffOn h, Complex.imCLM.contDiff.comp_contDiffOn h⟩
  · obtain ⟨V, G, C, hVo, htV, hVU, hG, -, hGC, -⟩ :=
      local_frame (H := fun t => (R t).Hm) hU (hper e) hK he ht0
    have hM : MS ℂ V fun t => (Matrix.of fun _ : Unit => x) * (G t * C) * per (R t) (fun k => a • e k) :=
      ((MS.const _).mul (hG.mul (MS.const _))).mul ((hper _).mono hVU)
    have hD : DifferentiableOn ℂ (fun t => (R t).B a x) V := by
      refine differentiableOn_pi.2 fun j => ((hM () j).differentiableOn (by simp)).congr fun t ht => ?_
      have hrow : ∀ (y : Matrix Unit (Fin g ⊕ Fin g) ℂ) (v : Fin g ⊕ Fin g → Λ),
          (y * per (R t) v) () = ∑ k, y () k • (R t).P (v k) := by
        intro y v
        funext b
        simp [Matrix.mul_apply, per, Finset.sum_apply]
      have h1 : x = ∑ k, ((Matrix.of fun _ : Unit => x) * (G t * C)) () k • (R t).P (e k) := by
        rw [← hrow, Matrix.mul_assoc, hGC t ht, Matrix.mul_one]
        rfl
      refine congrFun (f := (R t).B a x) ?_ j
      refine Eq.trans ?_ (hrow ((Matrix.of fun _ : Unit => x) * (G t * C)) fun k => a • e k).symm
      conv_lhs => rw [h1]
      simp only [map_sum, map_smul, (R t).act]
    exact (hD.differentiableAt (hVo.mem_nhds htV)).differentiableWithinAt
  · have h := logdet_psh (H := fun t => (R t).Hm) (u := fun t => Matrix.of fun i => u i t) hU (hper e) hK
      (fun t _ => posDef_Hm (R t)) he (MS.of_diff hU fun i j => differentiableOn_pi.1 (hu i) j) hli
    have e1 : (fun t => Real.log ((R t).gram fun i => u i t).det.re) = fun t =>
        Real.log ((Matrix.of fun i => u i t) * (R t).Hm * (Matrix.of fun i => u i t)ᴴ).det.re := by
      funext t
      rw [← Matrix.det_transpose]
      congr 3
      ext a b
      rw [mul_entry]
      rfl
    rw [e1]
    exact h
end LevelTowerAlt
