-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StokesOffDiscriminant_maDens_cons_finset_sum_ef4be4692c40
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:01:30.360824+00:00
-- url     : https://prove2.me/submissions/1a3099bd-7270-4485-bda2-a255c0026175

import Mathlib
import Definitions.hex_73.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StStokesOffDiscriminant
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_0a.hex_18.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_HessCRestrictThm
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_b5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StokesOffDiscriminantWindow
import Theorems.hex_1c.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_StokesOffDiscriminant_maDens_cons_add_84a6f63f8f9d
import Theorems.hex_49.hex_bc.Thm_ReciprocityTheory_AnForm_M_PLAux_maDens_cons_eq_zero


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
theorem _root_.solution {m : ℕ} {ι : Type*} (t : Finset ι)
    (g : ι → (Fin (m + 1) → ℂ) → ℝ) (φ : Fin m → (Fin (m + 1) → ℂ) → ℝ) (z : Fin (m + 1) → ℂ)
    (hg : ∀ i ∈ t, ContDiffAt ℝ 2 (g i) z) :
    ReciprocityTheory.AnForm.maDens (Fin.cons (fun w => ∑ i ∈ t, g i w) φ) z =
      ∑ i ∈ t, ReciprocityTheory.AnForm.maDens (Fin.cons (g i) φ) z := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ReciprocityTheory.AnForm.M.PLAux.maDens_cons_eq_zero EventuallyEq.rfl
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [maDens_cons_add (g a) (fun w => ∑ i ∈ t, g i w) φ z (hg a (Finset.mem_insert_self a t))
      (ContDiffAt.sum fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]
end GroundTheory.Heights₂.Heights.StokesOffDiscriminant
