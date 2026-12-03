-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.gp_dRep_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:24:11.715021+00:00
-- url     : https://prove2.me/submissions/ea7e7053-3461-427b-9896-bc124050b834

import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Theorems.hex_e5.hex_0e.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_lie_conj
import Theorems.hex_12.hex_74.Thm_Formalism_IndefR_SchurOrthogonalityAlt_rep_mul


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
theorem _root_.solution (M : DSModel V S) (τ : D.what₂.Tau) {g g' : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hg : g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) (hgg' : g * g' = 1)
    {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ) {x : M.H τ}
    (hx : SmoothVec (lieAt V τ) (M.rep τ) x) :
    dRep (M.rep τ) X (M.rep τ g x) = M.rep τ g (dRep (M.rep τ) (g' * X * g) x) := by
  have hY := gp_lie_conj hg hgg' hX
  have hu : IsUnit g' := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse hgg')
  have hinv : g'⁻¹ = g := Matrix.inv_eq_left_inv hgg'
  have hexp : ∀ t : ℝ, NormedSpace.exp (t • X) * g = g * NormedSpace.exp (t • (g' * X * g)) := by
    intro t
    have h1 := Matrix.exp_conj g' (t • X) hu
    rw [hinv] at h1
    have h2 : g' * (t • X) * g = t • (g' * X * g) := by rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [h2] at h1
    rw [h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgg', Matrix.one_mul]
  have e : (fun t : ℝ => M.rep τ (NormedSpace.exp (t • X)) (M.rep τ g x)) =
      fun t : ℝ => M.rep τ g (M.rep τ (NormedSpace.exp (t • (g' * X * g))) x) := by
    funext t
    rw [← ContinuousLinearMap.comp_apply, ← rep_mul M τ (gp_exp_mem τ hX t) hg, hexp t,
      rep_mul M τ hg (gp_exp_mem τ hY t), ContinuousLinearMap.comp_apply]
  unfold dRep
  rw [e]
  exact (((M.rep τ g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (gp_sv_diffAt hx hY).hasDerivAt).deriv
end Formalism.IndefR.SchurOrthogonalityAlt
