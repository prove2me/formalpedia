-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_not_flat_pull_9b3711d08152
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:48:17.229814+00:00
-- url     : https://prove2.me/submissions/91e17fd3-99c6-416e-8c97-60dbd93ca043

import Mathlib
import Definitions.hex_94.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_HasStrictFDerivAtEquiv
import Definitions.hex_96.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsBlockGenFinite
import Definitions.hex_1a.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ProjectionPullbackZeroSetNull
import Theorems.hex_2e.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_orbit_subsingleton_9efc238797e0
import Theorems.hex_19.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Inter_IntersectionWithSection_pullW_mem_fibre_7d7b4129c1ac
import Theorems.hex_97.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_fzero_null_7276513a7f86
import Theorems.hex_57.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackPushforward_holds_isOpen_chart_ne_ce897c4f4dc7
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_c6.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_exists_infinite_fibre
import Theorems.hex_61.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_fibreFinite
import Theorems.hex_bb.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isOpen_chart_notB
import Theorems.hex_08.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_sameOrbit_of_segre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M
  Topology Filter Set
open GroundTheory.Heights₂.Heights.Inter.pullbackPushforward_holds
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {P' J' : Ideal (MRing ι')} {n : ℕ} (R : AnLogRes P' J' n) {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')}
namespace GroundTheory.Heights₂.Heights.Inter.pullbackPushforward_holds
theorem _root_.solution (hGen : BlockGenFinite.Statement) (hv : IsBlockMap κ v)
    (hP' : IsArithVar P' (n + 1)) (hP : IsArithVar (imageZ v P') (n + 1))
    (Φ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (hΦ : IsGoodProj (imageZ v P') Φ)
    (j : Fin R.A.n) {O : Set (Fin n → ℂ)} (hO : IsOpen O) (hOt : O ⊆ (R.A.chart j).target)
    (hne : O.Nonempty) (h0 : ∀ u ∈ O, Φ (segre (pullPt R v ((R.A.chart j).symm u))) 0 ≠ 0)
    (han : AnalyticOnNhd ℂ (pullQ R v Φ ∘ (R.A.chart j).symm) O)
    (hdet : ∀ u ∈ O, LinearMap.det (fderiv ℂ (pullQ R v Φ ∘ (R.A.chart j).symm) u :
      (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = 0) : False := by
  classical
  obtain ⟨f, a, hf, hfP, hfin⟩ := hGen K ι K' ι' κ v P' n hv hP' hP
  set O' := O ∩ ((R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' {x | R.lift x x ∉ mcPts J'}) ∩
    ((R.A.chart j).target ∩
      (R.A.chart j).symm ⁻¹' {x | eval (R.lift x x) (map (Int.castRingHom ℂ) f) ≠ 0}) with hO'def
  have hO' : IsOpen O' := (hO.inter (isOpen_chart_notB R j)).inter (isOpen_chart_ne R hf j)
  have hne' : O'.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hsub : O ⊆ ((R.A.chart j).target ∩ (R.A.chart j).symm ⁻¹' {x | R.lift x x ∈ mcPts J'}) ∪
        ((R.A.chart j).target ∩
          (R.A.chart j).symm ⁻¹' {x | eval (R.lift x x) (map (Int.castRingHom ℂ) f) = 0}) := by
      intro u hu
      by_cases hB : R.lift ((R.A.chart j).symm u) ((R.A.chart j).symm u) ∈ mcPts J'
      · exact Or.inl ⟨hOt hu, hB⟩
      by_cases hF : eval (R.lift ((R.A.chart j).symm u) ((R.A.chart j).symm u))
          (map (Int.castRingHom ℂ) f) = 0
      · exact Or.inr ⟨hOt hu, hF⟩
      have : u ∈ O' := ⟨⟨hu, hOt hu, hB⟩, hOt hu, hF⟩
      rw [h] at this
      exact absurd this (Set.notMem_empty u)
    exact (hO.measure_pos volume hne).ne'
      (measure_mono_null hsub (measure_union_null (R.null j) (fzero_null R hP' hf hfP j)))
  obtain ⟨y, hy⟩ := exists_infinite_fibre hO' hne' (han.mono fun u hu => hu.1.1)
    (fun u hu => hdet u hu.1.1)
  have hSinf : ((R.A.chart j).symm '' (O' ∩ (pullQ R v Φ ∘ (R.A.chart j).symm) ⁻¹' {y})).Infinite :=
    Set.Infinite.image ((R.A.chart j).symm.injOn.mono fun u hu => hu.1.1.2.1) hy
  have hF := fibreFinite K ι (imageZ v P') n Φ hP hΦ y
  choose! uw huw using fun w (hw : w ∈ fibre (imageZ v P') Φ y) => hw
  choose T hT using fun w => hfin (uw w)
  refine hSinf ((hF.biUnion fun w _ => (T w).finite_toSet.biUnion fun t _ =>
    (orbit_subsingleton R t).finite).subset ?_)
  rintro _ ⟨u, ⟨huO', hqu⟩, rfl⟩
  set x := (R.A.chart j).symm u
  have hxB : R.lift x x ∉ mcPts J' := huO'.1.2.2
  have hxf : eval (R.lift x x) (map (Int.castRingHom ℂ) f) ≠ 0 := huO'.2.2
  have h0x : Φ (segre (pullPt R v x)) 0 ≠ 0 := h0 u huO'.1.1
  have hqx : pullQ R v Φ x = y := hqu
  have hw := IntersectionWithSection.pullW_mem_fibre hv hP R Φ h0x
  rw [hqx] at hw
  obtain ⟨hu1, hu2, -⟩ := huw _ hw
  have hso : SameOrbit (pullPt R v x) (uw (pullW R v Φ x)) :=
    sameOrbit_of_segre hu1.1 (Φ (segre (pullPt R v x)) 0) h0x
      (by rw [hu2]; simp [pullW, smul_smul, mul_inv_cancel₀ h0x])
  obtain ⟨t, ht, hxt⟩ := hT (pullW R v Φ x) (R.lift x x) (R.mem x x (R.mem_U x)) hxf hso
  exact Set.mem_biUnion hw (Set.mem_biUnion (Finset.mem_coe.mpr ht) ⟨hxB, hxt⟩)
end GroundTheory.Heights₂.Heights.Inter.pullbackPushforward_holds
