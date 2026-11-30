-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_det_gramVec_sum_3539d07d5851
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:02:42.80486+00:00
-- url     : https://prove2.me/submissions/bbdb90b0-a96e-4937-bf66-b8522b9763f8

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
import Definitions.hex_8d.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightsNormal
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
import Theorems.hex_25.hex_96.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_gramVec_sum_71285ded1c14
import Theorems.hex_e1.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_quotGram_eq_3e822b34ac23

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree Metric
open ReciprocityTheory.AnForm.A (IsPsh)
open scoped Matrix ComplexOrder
variable {k : ℕ}
variable {ρ m : Type} [Fintype ρ] [Fintype m]
namespace GroundTheory.Heights₂.Heights.NineStatements
theorem _root_.solution [DecidableEq ρ] [DecidableEq m] (v : ρ → Fin k → ℂ) (u : m → Fin k → ℂ) (hv : IsUnit (gramVec v).det) :
    (gramVec (Sum.elim v u)).det = (gramVec v).det * (quotGram v u).det := by
  let _ := Matrix.invertibleOfIsUnitDet _ hv
  rw [gramVec_sum, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, quotGram_eq v u hv]
end GroundTheory.Heights₂.Heights.NineStatements
