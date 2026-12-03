-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.gp_sv_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:06:26.08068+00:00
-- url     : https://prove2.me/submissions/6da7e583-8c95-4663-b4dc-7148d089d830

import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
theorem _root_.solution {M : DSModel V S} {τ : D.what₂.Tau} {w : M.H τ} (hw : w ∈ M.sm τ) :
    SmoothVec (lieAt V τ) (M.rep τ) w := by
  have hw' : w ∈ Submodule.span ℂ {w | SmoothVec (lieAt V τ) (M.rep τ) w} := hw
  clear hw
  induction hw' using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact gp_sv_zero
  | add x y _ _ hx hy => exact gp_sv_add hx hy
  | smul c x _ hx => exact gp_sv_smul c hx
end Formalism.IndefR.SchurOrthogonalityAlt
