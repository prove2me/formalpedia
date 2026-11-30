-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_patchMap_analyticAt_db543869e380
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:57:04.006837+00:00
-- url     : https://prove2.me/submissions/e4358351-03e6-4ebf-8eb7-d9ea15008540

import Mathlib
import Definitions.hex_ab.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsSheetChartHolo
import Definitions.hex_24.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PSheetChartHolo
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
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData)
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M (IsCompatChart)
open GroundTheory.Heights₂.Heights.LowerBoundFree.SheetChartHolo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.SheetChartHolo
theorem _root_.solution {P : Ideal (MRing ι)} {n : ℕ} (M : CxModel P n)
    (Q : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (ψ : OpenPartialHomeomorph M.Xc (Fin n → ℂ)) (hψ : IsCompatChart M.atlas ψ) (U : Set M.Xc)
    (s : M.Xc → (Σ k, ι k) → ℂ) (hsh : ∀ p, M.atlas.HoloOn U fun y => s y p) {ξ : Fin n → ℂ}
    (hξ : ξ ∈ ψ.target) (hU : ψ.symm ξ ∈ U) (h0 : Q (segre (s (ψ.symm ξ))) 0 ≠ 0) :
    AnalyticAt ℂ (patchMap Q ψ s) ξ := by
  classical
  have hcoord : ∀ p, AnalyticAt ℂ (fun ξ' => s (ψ.symm ξ') p) ξ := by
    intro p
    obtain ⟨i, hi⟩ := M.atlas.cover (ψ.symm ξ)
    have hg : AnalyticAt ℂ ((fun y => s y p) ∘ (M.atlas.chart i).symm)
        (M.atlas.chart i (ψ.symm ξ)) :=
      hsh p i _ ⟨(M.atlas.chart i).map_source hi, by
        rw [Set.mem_preimage, (M.atlas.chart i).left_inv hi]; exact hU⟩
    have hh : AnalyticAt ℂ (M.atlas.chart i ∘ ψ.symm) ξ := (hψ i).2 ξ ⟨hξ, hi⟩
    refine (AnalyticAt.comp (g := (fun y => s y p) ∘ (M.atlas.chart i).symm)
      (f := M.atlas.chart i ∘ ψ.symm) hg hh).congr ?_
    have hev : ∀ᶠ ξ' in 𝓝 ξ, ψ.symm ξ' ∈ (M.atlas.chart i).source :=
      (ψ.continuousAt_symm hξ).preimage_mem_nhds ((M.atlas.chart i).open_source.mem_nhds hi)
    filter_upwards [hev] with ξ' h'
    simp [Function.comp_def, (M.atlas.chart i).left_inv h']
  have hseg : AnalyticAt ℂ (fun ξ' => segre (s (ψ.symm ξ'))) ξ :=
    AnalyticAt.pi fun m => Finset.univ.analyticAt_fun_prod fun k _ => hcoord ⟨k, m k⟩
  have hQa : AnalyticAt ℂ (fun ξ' => Q (segre (s (ψ.symm ξ')))) ξ :=
    ((LinearMap.toContinuousLinearMap Q).analyticAt _).comp hseg
  have hQm : ∀ m, AnalyticAt ℂ (fun ξ' => Q (segre (s (ψ.symm ξ'))) m) ξ := fun m =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) m).analyticAt _).comp hQa
  exact AnalyticAt.pi fun i => (hQm i.succ).div (hQm 0) h0
end GroundTheory.Heights₂.Heights.LowerBoundFree.SheetChartHolo
