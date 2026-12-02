-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_den_conj_0f620ca98785
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:42:01.789164+00:00
-- url     : https://prove2.me/submissions/d88b5a6c-a30f-42e2-918d-b5a9c21ee572

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_ad.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_EvalConeConj
import Theorems.hex_ea.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_evalCone_conj_b3d7dd3e049d
import Theorems.hex_81.hex_70.Thm_P2M_GroundTheory_Heights__Heights_vectorL2Norm_conj_a383f706a1f4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
theorem _root_.solution {P : ArithVariety n} {D : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData P} (G : ChartForms D) (Γ : GenSystem P)
    (z : Cone n ℂ) : den G Γ (fun k i ↦ starRingEnd ℂ (z k i)) = den G Γ z := by
  simp only [den, evalCone_conj, Complex.norm_conj]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [show (fun j ↦ starRingEnd ℂ (z k j)) = fun j ↦ starRingEnd ℂ (z k j) from rfl, vectorL2Norm_conj]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
