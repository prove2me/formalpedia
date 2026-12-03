-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.gp_sv_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:59:58.398961+00:00
-- url     : https://prove2.me/submissions/76669f7e-99ea-48c7-acaa-35e945e076dc

import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution {M : DSModel V S} {τ : D.what₂.Tau} {ι : Type*} (s : Finset ι) (c : ι → ℂ) (x : ι → M.H τ)
    (hx : ∀ i, SmoothVec (lieAt V τ) (M.rep τ) (x i)) :
    SmoothVec (lieAt V τ) (M.rep τ) (∑ i ∈ s, c i • x i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty]
    exact gp_sv_zero
  · intro a s ha ih
    rw [Finset.sum_insert ha]
    exact gp_sv_add (gp_sv_smul _ (hx a)) ih
end Formalism.IndefR.SchurOrthogonalityAlt
