-- Prove2me | solution 1 for GlobalTheory.Published.DbarCompleteKaehler.exists_holo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:15:50.767881+00:00
-- url     : https://prove2.me/submissions/4f70c755-da5f-4a08-a0e8-bd205bc38c9f

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
import Theorems.hex_2f.hex_af.Thm_GlobalTheory_L2Kaehler_dbar_symm
import Theorems.hex_ce.hex_da.Thm_GlobalTheory_L2Kaehler_isForm_dbar
import Theorems.hex_7d.hex_39.Thm_GlobalTheory_L2Kaehler_isDbarClosed_dbar
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_f6.hex_01.Thm_ReciprocityTheory_L2DbarEstimates_Y_clm_smul_decomp
import Theorems.hex_e3.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Y_sum_wdb_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Published
open MeasureTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.L2Kaehler
open scoped ENNReal
namespace GlobalTheory.Published
namespace DbarCompleteKaehler
theorem _root_.solution (hP : DbarCompleteKaehler)
    {n : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {ι La : Type} [AddCommGroup La]
    (A : WeightedAtlas n Y ι La) (H : ι → Y → Matrix (Fin n) (Fin n) ℂ)
    (la : La) (ps : Y → ℝ) (ε : ℝ) (F₀ : ι → Y → ℂ)
    (hK : IsKaehler A H) (hc : IsComplete A H) (hps : A.SmoothFn ps) (hε : 0 < ε)
    (hcurv : ∀ i y, y ∈ (A.chart i).source → ∀ ξ : Fin n → ℂ,
      ε * herm (H i y) ξ ≤ A.leviAt i (fun x => A.ph la i x + ps x) y ξ)
    (hF : A.IsSSec (A.kap + la) F₀)
    (hfin : ∫⁻ y, ENNReal.ofReal (formNsq A H la (dbar A F₀) y * Real.exp (-ps y)) ∂A.mu < ⊤) :
    ∃ F : ι → Y → ℂ, A.IsSec (A.kap + la) F ∧
      ∫⁻ y, ENNReal.ofReal (A.nsq (A.kap + la) (F₀ - F) y * Real.exp (-ps y)) ∂A.mu ≤
        ENNReal.ofReal ε⁻¹ *
          ∫⁻ y, ENNReal.ofReal (formNsq A H la (dbar A F₀) y * Real.exp (-ps y)) ∂A.mu := by
  obtain ⟨u, hu, hdu, hb⟩ := hP n Y ι La A H la ps ε _ hK hc hps hε hcurv (isForm_dbar A hF)
    (isDbarClosed_dbar A hF) hfin
  refine ⟨F₀ - u, ⟨fun i w hw => ?_, fun i j y _ hi hj => ?_⟩, by rwa [sub_sub_cancel]⟩
  · have hn := (A.chart i).open_target.mem_nhds hw.1
    have h1 : DifferentiableAt ℝ (F₀ i ∘ (A.chart i).symm) w :=
      ((hF.1 i).contDiffAt hn).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (u i ∘ (A.chart i).symm) w :=
      ((hu.1 i).contDiffAt hn).differentiableAt (by simp)
    have h3 : ∀ ζ : V n, dbv (fderiv ℝ (F₀ i ∘ (A.chart i).symm) w) ζ =
        dbv (fderiv ℝ (u i ∘ (A.chart i).symm) w) ζ := fun ζ => by
      rw [← sum_wdb_eq, ← sum_wdb_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← dbar_symm A F₀ i k w hw.1, ← dbar_symm A u i k w hw.1,
        hdu i _ ((A.chart i).map_target hw.1)]
    have h4 := h1.hasFDerivAt.sub h2.hasFDerivAt
    set D := fderiv ℝ (F₀ i ∘ (A.chart i).symm) w - fderiv ℝ (u i ∘ (A.chart i).symm) w with hD
    have hI : ∀ ζ : V n, D (Complex.I • ζ) = Complex.I * D ζ := fun ζ => by
      have := h3 ζ
      simp only [dbv] at this
      simp only [hD, ContinuousLinearMap.sub_apply]
      linear_combination (-2 * Complex.I) * this +
        (fderiv ℝ (F₀ i ∘ (A.chart i).symm) w (Complex.I • ζ) -
          fderiv ℝ (u i ∘ (A.chart i).symm) w (Complex.I • ζ)) * Complex.I_sq
    let L : V n →L[ℂ] ℂ :=
      { toFun := D, map_add' := D.map_add
        map_smul' := fun c ζ => by
          rw [clm_smul_decomp, hI, RingHom.id_apply, smul_eq_mul]
          conv_rhs => rw [← Complex.re_add_im c]
          ring
        cont := D.cont }
    exact (hasFDerivAt_of_restrictScalars ℝ (f' := L) h4 (by ext; rfl)).differentiableAt
      |>.differentiableWithinAt
  · simp only [Pi.sub_apply]
    rw [hF.2 i j y hi hj, hu.2 i j y hi hj, mul_sub]
end DbarCompleteKaehler
end GlobalTheory.Published
