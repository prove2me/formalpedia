-- Prove2me | solution 2 for PositivityTheory.RgUd.T.Desc.SLF.continuous_aevalM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:50:18.042402+00:00
-- url     : https://prove2.me/submissions/9f1851d9-278a-4e56-b8c3-cac28aa153cf

import Definitions.hex_20.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_ContinuousCj
import Definitions.hex_2f.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_T2SpaceCentralizerGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLF
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
theorem solution (P : k[X]) : Continuous fun x : Matrix (Fin n) (Fin n) k => aeval x P := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
