-- Prove2me | solution 1 for PositivityTheory.Xgn.KernelRankAlgebraic.mem_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:40:22.802837+00:00
-- url     : https://prove2.me/submissions/2a358a92-74fe-4d72-b7fc-54f9d344ef75

import Mathlib
import Definitions.hex_2b.hex_27.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_JordanBasisNilpotent
import Definitions.hex_c9.hex_d0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankAlgebraicBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelRankAlgebraic
namespace PositivityTheory.Xgn.KernelRankAlgebraic
theorem _root_.solution {k A M : Type} [Field k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M]
    [Module A M] [IsScalarTower k A M] (t : A) (α : k) (v : M) :
    v ∈ Module.End.maxGenEigenspace (Algebra.lsmul k k M t) α ↔
      ∃ n : ℕ, (t - algebraMap k A α) ^ n • v = 0 := by
  rw [Module.End.mem_maxGenEigenspace]
  have : (Algebra.lsmul k k M t : Module.End k M) - α • 1 =
      Algebra.lsmul k k M (t - algebraMap k A α) := by
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  simp only [this, ← map_pow, Algebra.lsmul_coe]
end PositivityTheory.Xgn.KernelRankAlgebraic
