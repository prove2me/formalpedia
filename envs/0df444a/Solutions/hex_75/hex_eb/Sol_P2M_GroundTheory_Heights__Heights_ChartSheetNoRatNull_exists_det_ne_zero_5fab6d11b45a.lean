-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_exists_det_ne_zero_5fab6d11b45a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:29:54.179275+00:00
-- url     : https://prove2.me/submissions/3cf979e8-8bd6-407b-bc99-8aa933feaf6d

import Mathlib
import Definitions.hex_70.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartSheetNoRatNull
import Definitions.hex_33.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCriticalFibreInfinite
import Definitions.hex_14.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetOnlyNull
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_f2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PBadSetSmaller
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_be.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartSheetNoRatNull
import Theorems.hex_54.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_ChartSheetNoRatNull_differentiableOn_ratMap_comp_fa0942df9e17
import Theorems.hex_78.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_BadSetSmaller_proof_2a2d0eb10d77
import Theorems.hex_09.hex_18.Thm_P2M_GroundTheory_Heights__Heights_CriticalFibreInfinite_proof_85acac545b44
import Theorems.hex_2f.hex_62.Thm_P2M_GroundTheory_Heights__Heights_DiscriminantSheetCover_proof_5b441a837aef
import Theorems.hex_9e.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_ImplicitCurve_proof_a85e02a226ac
import Theorems.hex_23.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_HolomorphicFibreInfinite_proof_2a14330f99ea
import Theorems.hex_3b.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_MassFinite_proof_4c24bb7a8627
import Theorems.hex_3a.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_NullSmaller_proof_15fa22cfb07c
import Theorems.hex_73.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_ProjectionFormula_proof_7125d6e08770
import Theorems.hex_e6.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Regular_RiemannExtensionSlices_proof_5560ddb795d4
import Theorems.hex_c7.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_SheetAreaCompare_proof_7fe9fae1c792
import Theorems.hex_1b.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_SheetOnlyNull_injective_iff_det_ne_zero_4dda9d931b27
import Theorems.hex_ea.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_SheetOnlyNull_proof_03186e126e60
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_81.hex_52.Thm_P2M_GroundTheory_Heights__Heights_ZeroLocusDimH_proof_0dafe800e45e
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
open GroundTheory.Heights₂.Heights.ChartSheetNoRatNull
variable {n d : ℕ}
namespace GroundTheory.Heights₂.Heights.ChartSheetNoRatNull
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin d) (Fin n) ℂ}
    {p : Fin d → MvPolynomial (Fin n) ℂ} {q : MvPolynomial (Fin n) ℂ}
    (hfin : ∀ y, (RatChart.ratFibre J p q y).Finite) {U : Set (Fin d → ℂ)} {s : (Fin d → ℂ) → Fin n → ℂ}
    (hsd : DifferentiableOn ℂ s U) (hsec : ∀ y ∈ U, A *ᵥ s y = y ∧ s y ∈ zeroSet J)
    {W₀ : Set (Fin d → ℂ)} (hW₀ : IsOpen W₀) (hW₀D : W₀ ⊆ U ∩ s ⁻¹' {x | eval x q ≠ 0})
    (hne : W₀.Nonempty) :
    ∃ w ∈ W₀, (ReciprocityTheory.AnForm.A.jacC (fun w => RatChart.ratMap p q (s w)) w).det ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨y, hy⟩ := CriticalFibreInfinite.proof d d W₀ (fun w => RatChart.ratMap p q (s w)) hW₀ hne
    ((differentiableOn_ratMap_comp p q hsd).mono hW₀D)
    (fun t ht hinj => (SheetOnlyNull.injective_iff_det_ne_zero _).1 hinj
      (by rw [← ReciprocityTheory.AnForm.A.det_jacC]; exact hall t ht))
  refine hy (Set.Finite.of_finite_image (f := s) ((hfin y).subset ?_) ?_)
  · rintro _ ⟨t, ⟨htW, hty⟩, rfl⟩
    exact ⟨(hsec t (hW₀D htW).1).2, (hW₀D htW).2, hty⟩
  · intro a ha b hb hab
    rw [← (hsec a (hW₀D ha.1).1).1, ← (hsec b (hW₀D hb.1).1).1]
    exact congrArg _ hab
end GroundTheory.Heights₂.Heights.ChartSheetNoRatNull
