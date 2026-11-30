-- Prove2me | solution 1 for PositivityTheory.Xgn.KernelRankAlgebraic.mapsTo_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:54:56.192218+00:00
-- url     : https://prove2.me/submissions/6b1bab47-a46f-41ce-869a-758bd57cde4d

import Mathlib
import Definitions.hex_2b.hex_27.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_JordanBasisNilpotent
import Definitions.hex_c9.hex_d0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankAlgebraicBound
import Theorems.hex_b8.hex_9b.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_mem_G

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
    [Module A M] [IsScalarTower k A M] (t π : A) (α : k) :
    ∀ v ∈ Module.End.maxGenEigenspace (Algebra.lsmul k k M t) α,
      (Algebra.lsmul k k M π : Module.End k M) v ∈
        Module.End.maxGenEigenspace (Algebra.lsmul k k M t) α := by
  intro v hv
  rw [mem_G] at hv ⊢
  obtain ⟨n, hn⟩ := hv
  refine ⟨n, ?_⟩
  rw [Algebra.lsmul_coe, smul_comm, hn, smul_zero]
end PositivityTheory.Xgn.KernelRankAlgebraic
