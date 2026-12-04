-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.mat_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:14:58.790419+00:00
-- url     : https://prove2.me/submissions/6f65fd27-6980-469c-bbd7-08f1ca934470

import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b0.hex_65.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution {m n : ℕ} {M N : Matrix (Fin m) (Fin n) (AE D)} (h1 : ∀ τ, M.map (cmpAt D τ) = N.map (cmpAt D τ))
    (h2 : M.map (finPart D) = N.map (finPart D)) : M = N := by
  ext i j
  exact ae_ext' (fun τ => congrFun (congrFun (h1 τ) i) j) (congrFun (congrFun h2 i) j)
end Formalism.L2.Fam.ThC
