-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_exists_sheet_of_det_ne_zero_55f2e126b7a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:05:53.814713+00:00
-- url     : https://prove2.me/submissions/d2f3940a-750d-4fa9-b852-4186a241cf34

import Mathlib
import Definitions.hex_4d.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartChangeSheetNull
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_dc.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartChangeSheetNull
import Theorems.hex_ef.hex_34.Thm_P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_continuous_linEval_13845884ca6a
import Theorems.hex_24.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_isOpen_dom_549a0417f2fe
import Theorems.hex_96.hex_87.Thm_P2M_GroundTheory_Heights__Heights_ChartChangeSheetNull_differentiableOn_tau_0f4afe44c18d
import Theorems.hex_b2.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_analyticOnNhd_of_differentiableOn_d56f1b066651
import Theorems.hex_23.hex_31.Thm_P2M_GroundTheory_Heights__Heights_SheetOnlyNull_analyticOnNhd_det_jacC_ddf5e32b96d3
import Theorems.hex_98.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_SheetOnlyNull_analyticOnNhd_of_differentiableOn_e92ad055eb8b
import Theorems.hex_1b.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_SheetOnlyNull_injective_iff_det_ne_zero_4dda9d931b27
import Theorems.hex_41.hex_70.Thm_ReciprocityTheory_AnForm_A_det_jacC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
noncomputable section
open GroundTheory.Heights₂.Heights.ChartChangeSheetNull
variable {n d : ℕ}
namespace GroundTheory.Heights₂.Heights.ChartChangeSheetNull
theorem _root_.solution {J J' : Ideal (MvPolynomial (Fin n) ℂ)}
    {A A' : Matrix (Fin d) (Fin n) ℂ} {u u' : Fin n → ℂ} {U U' : Set (Fin n → ℂ)}
    {Φ Ψ : (Fin n → ℂ) → Fin n → ℂ} (hU : IsOpen U) (hU' : IsOpen U')
    (hUsub' : zeroSet J' \ {x | linEval u' x = 0} ⊆ U')
    (hΦ : DifferentiableOn ℂ Φ U') (hΨ : DifferentiableOn ℂ Ψ U)
    (hΦm : Set.MapsTo Φ (zeroSet J' \ {x | linEval u' x = 0}) (zeroSet J \ {x | linEval u x = 0}))
    (hΨm : Set.MapsTo Ψ (zeroSet J \ {x | linEval u x = 0}) (zeroSet J' \ {x | linEval u' x = 0}))
    (hΨΦ : ∀ x ∈ zeroSet J' \ {x | linEval u' x = 0}, Ψ (Φ x) = x)
    (hΦΨ : ∀ x ∈ zeroSet J \ {x | linEval u x = 0}, Φ (Ψ x) = x)
    {x : Fin n → ℂ} (hxu : linEval u x ≠ 0) (hxU : x ∈ U) {s : (Fin d → ℂ) → Fin n → ℂ}
    (hs : IsSheetAt J A x s)
    (hdet : (ReciprocityTheory.AnForm.A.jacC (fun w => A' *ᵥ Ψ (s w)) (A *ᵥ x)).det ≠ 0) :
    ∃ s', IsSheetAt J' A' (Ψ x) s' := by
  obtain ⟨Us, hUs, hyU, hsd, hsx, hsec, V, hV, hVs⟩ := hs
  have hxZ : x ∈ zeroSet J := hsx ▸ (hsec _ hyU).2
  set D := Us ∩ s ⁻¹' (U ∩ {x | linEval u x ≠ 0}) with hDdef
  have hD : IsOpen D := isOpen_dom u hUs hsd hU
  have hyD : A *ᵥ x ∈ D := ⟨hyU, by simp only [Set.mem_preimage, hsx]; exact ⟨hxU, hxu⟩⟩
  set F : (Fin d → ℂ) → Fin d → ℂ := fun w => A' *ᵥ Ψ (s w) with hFdef
  have hFd : DifferentiableOn ℂ F D := differentiableOn_tau u A' hsd hΨ
  have hΨsd : DifferentiableOn ℂ (fun w => Ψ (s w)) D :=
    hΨ.comp (hsd.mono Set.inter_subset_left) fun _ hy => hy.2.1
  have hFa := SheetOnlyNull.analyticOnNhd_of_differentiableOn hD hFd
  set G : Set (Fin d → ℂ) := D ∩ (fun w => (ReciprocityTheory.AnForm.A.jacC F w).det) ⁻¹' {0}ᶜ with hGdef
  have hG : IsOpen G := (SheetOnlyNull.analyticOnNhd_det_jacC hD hFd).continuousOn
    |>.isOpen_inter_preimage hD isOpen_compl_singleton
  have hinj : ∀ w, (ReciprocityTheory.AnForm.A.jacC F w).det ≠ 0 → Function.Injective (fderiv ℂ F w) :=
    fun w hw => (SheetOnlyNull.injective_iff_det_ne_zero _).2 (by rwa [← ReciprocityTheory.AnForm.A.det_jacC])
  have hequiv : ∀ w ∈ G, ∃ e : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ),
      HasStrictFDerivAt F (e : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) w := by
    intro w hw
    refine ⟨(LinearEquiv.ofInjectiveEndo _ (hinj w hw.2)).toContinuousLinearEquiv, ?_⟩
    exact (hFa w hw.1).hasStrictFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  obtain ⟨e, he⟩ := hequiv _ ⟨hyD, hdet⟩
  set φ := he.toOpenPartialHomeomorph F with hφdef
  have hφ : ∀ w, φ w = F w := fun w => by rw [hφdef, HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
  have hysrc : A *ᵥ x ∈ φ.source := he.mem_toOpenPartialHomeomorph_source
  have hFx : F (A *ᵥ x) = A' *ᵥ Ψ x := by simp only [hFdef, hsx]
  have hsym : φ.symm (A' *ᵥ Ψ x) = A *ᵥ x := by rw [← hFx, ← hφ, φ.left_inv hysrc]
  have hP : Ψ x ∈ zeroSet J' \ {x | linEval u' x = 0} := hΨm ⟨hxZ, hxu⟩
  have hΦc : ContinuousAt Φ (Ψ x) := (hΦ.differentiableAt (hU'.mem_nhds (hUsub' hP))).continuousAt
  have hΦP : Φ (Ψ x) = x := hΦΨ x ⟨hxZ, hxu⟩
  refine ⟨fun z => Ψ (s (φ.symm z)), φ.target ∩ φ.symm ⁻¹' G, φ.isOpen_inter_preimage_symm hG,
    ⟨by rw [← hFx, ← hφ]; exact φ.map_source hysrc, by rw [Set.mem_preimage, hsym]; exact ⟨hyD, hdet⟩⟩,
    ?_, by simp only [hsym, hsx], fun z hz => ⟨?_, (hΨm ⟨(hsec _ hz.2.1.1).2, hz.2.1.2.2⟩).1⟩, ?_⟩
  · intro z ⟨hzT, hzG⟩
    obtain ⟨e', he'⟩ := hequiv _ hzG
    have hsymd : HasFDerivAt φ.symm _ z :=
      φ.hasFDerivAt_symm hzT (f' := e') (by
        have : (φ : (Fin d → ℂ) → Fin d → ℂ) = F := funext hφ
        rw [this]; exact he'.hasFDerivAt)
    exact ((hΨsd.differentiableAt (hD.mem_nhds hzG.1)).comp z
      hsymd.differentiableAt).differentiableWithinAt
  · show F (φ.symm z) = z
    rw [← hφ, φ.right_inv hz.1]
  · have hAc : Continuous fun z : Fin n → ℂ => A *ᵥ z := by fun_prop
    have hnx : V ∩ (fun z => A *ᵥ z) ⁻¹' (φ.source ∩ D) ∈ 𝓝 x :=
      inter_mem hV (((φ.open_source.inter hD).preimage hAc).mem_nhds ⟨hysrc, hyD⟩)
    refine ⟨{z | linEval u' z ≠ 0} ∩ Φ ⁻¹' (V ∩ (fun z => A *ᵥ z) ⁻¹' (φ.source ∩ D)),
      inter_mem ((isOpen_ne_fun (continuous_linEval u') continuous_const).mem_nhds hP.2)
        (hΦc.preimage_mem_nhds (by rw [hΦP]; exact hnx)), ?_⟩
    rintro x'' ⟨hx''Z, hx''u, hx''V, hx''src, hx''D⟩ -
    have hx''P : x'' ∈ zeroSet J' \ {x | linEval u' x = 0} := ⟨hx''Z, hx''u⟩
    have hx'' : Φ x'' = s (A *ᵥ Φ x'') := hVs _ ⟨(hΦm hx''P).1, hx''V⟩ hx''D.1
    have hA' : A' *ᵥ x'' = φ (A *ᵥ Φ x'') := by
      rw [hφ, hFdef]
      show A' *ᵥ x'' = A' *ᵥ Ψ (s (A *ᵥ Φ x''))
      rw [← hx'', hΨΦ x'' hx''P]
    show x'' = Ψ (s (φ.symm (A' *ᵥ x'')))
    rw [hA', φ.left_inv hx''src, ← hx'', hΨΦ x'' hx''P]
end GroundTheory.Heights₂.Heights.ChartChangeSheetNull
