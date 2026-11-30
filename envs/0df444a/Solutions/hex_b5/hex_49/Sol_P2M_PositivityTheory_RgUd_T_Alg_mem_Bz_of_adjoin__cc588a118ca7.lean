-- Prove2me | solution 1 for P2M_PositivityTheory_RgUd_T_Alg_mem_Bz_of_adjoin__cc588a118ca7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:10:47.80124+00:00
-- url     : https://prove2.me/submissions/c791ef9d-8cae-4d7f-9208-43a043a73d0c

import Definitions.hex_75.hex_77.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_NilpotentTraces_TrNil
import Definitions.hex_17.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_CoefficientTraces_TraceAllHolds
import Definitions.hex_53.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_LinearConjugation_ToLinAlgEquivEq
import Definitions.hex_ac.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_RestrictionHomomorphisms_ResHomApply
import Definitions.hex_37.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_MemBzOfAdjoin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Alg
open PositivityTheory.RgUd.T
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
namespace PositivityTheory.RgUd.T.Alg
theorem _root_.solution {n : ℕ} {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)} {x s : Matrix (Fin n) (Fin n) k}
    (hx : x ∈ Bz Z) (hs : s ∈ Algebra.adjoin k {x}) : s ∈ Bz Z := by
  intro a ha
  exact (Algebra.commute_of_mem_adjoin_singleton_of_commute hs (hx a ha)).eq
end PositivityTheory.RgUd.T.Alg
