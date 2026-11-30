-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StokesOffDiscriminant_maDens_sheet_finset_sum_03406651b0c2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:05:46.585139+00:00
-- url     : https://prove2.me/submissions/01b17e32-f3f1-407e-a040-8ad346a0430a

import Mathlib
import Definitions.hex_73.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StStokesOffDiscriminant
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_0a.hex_18.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_HessCRestrictThm
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_b5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StokesOffDiscriminantWindow
import Theorems.hex_af.hex_76.Thm_P2M_GroundTheory_Heights__Heights_StokesOffDiscriminant_maDens_cons_finset_sum_ef4be4692c40
import Theorems.hex_e3.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_StokesOffDiscriminant_fam_comp_6096efaf6c1c
import Theorems.hex_54.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_StokesOffDiscriminant_contDiffAt_comp_sheet_2341a309fa24
import Theorems.hex_88.hex_1e.Thm_ReciprocityTheory_AnForm_M_PLAux_maDens_congr_germ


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
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.StokesOffDiscriminant
variable {n D : ℕ}
namespace GroundTheory.Heights₂.Heights.StokesOffDiscriminant
theorem _root_.solution {ι : Type*} (t : Finset ι) {J : Ideal (MvPolynomial (Fin n) ℂ)}
    {A : Matrix (Fin (D + 1)) (Fin n) ℂ} (F : (Fin n → ℂ) → ℝ) (f : ι → (Fin n → ℂ) → ℝ)
    (φ : Fin D → (Fin n → ℂ) → ℝ) {x : Fin n → ℂ} {s : (Fin (D + 1) → ℂ) → Fin n → ℂ}
    (hs : IsSheetAt J A x s) (hsum : ∀ z ∈ zeroSet J, F z = ∑ i ∈ t, f i z)
    (hf : ∀ i ∈ t, SmoothNear (zeroSet J) (f i)) :
    ReciprocityTheory.AnForm.maDens (fun k => vecCons F φ k ∘ s) (A *ᵥ x) =
      ∑ i ∈ t, ReciprocityTheory.AnForm.maDens (fun k => vecCons (f i) φ k ∘ s) (A *ᵥ x) := by
  simp only [fam_comp]
  rw [ReciprocityTheory.AnForm.M.PLAux.maDens_congr_germ
    (ψ := Fin.cons (fun w => ∑ i ∈ t, (f i ∘ s) w) (fun k => φ k ∘ s)) ?_]
  · exact maDens_cons_finset_sum t (fun i => f i ∘ s) _ _ fun i hi => contDiffAt_comp_sheet (hf i hi) hs
  · intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Fin.cons_zero]
      obtain ⟨V, hV, hxV, -, -, hsec, -⟩ := hs
      filter_upwards [hV.mem_nhds hxV] with w hw
      exact hsum _ (hsec w hw).2
    · simp only [Fin.cons_succ]
      exact EventuallyEq.rfl
end GroundTheory.Heights₂.Heights.StokesOffDiscriminant
