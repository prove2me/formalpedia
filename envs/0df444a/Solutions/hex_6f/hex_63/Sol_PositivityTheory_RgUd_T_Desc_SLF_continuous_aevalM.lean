-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.SLF.continuous_aevalM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:58:59.938945+00:00
-- url     : https://prove2.me/submissions/d99cca0b-1d61-4def-a694-6e8af4015a0f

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
namespace PositivityTheory.RgUd.T.Desc.SLF
theorem _root_.solution (P : k[X]) : Continuous fun x : Matrix (Fin n) (Fin n) k => aeval x P := by
  have : T2Space k := t2k
  simp_rw [aeval_eq_sum_range]
  exact continuous_finsetSum _ fun i _ => (continuous_pow i).const_smul (P.coeff i)
end PositivityTheory.RgUd.T.Desc.SLF
