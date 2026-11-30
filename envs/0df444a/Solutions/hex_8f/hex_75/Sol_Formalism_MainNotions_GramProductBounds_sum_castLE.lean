-- Prove2me | solution 1 for Formalism.MainNotions.GramProductBounds.sum_castLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:56:05.410213+00:00
-- url     : https://prove2.me/submissions/a3e89b9e-73f4-476b-8eda-2bbb96816ac9

import Definitions.hex_6a.hex_c0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_InertPrimesSquareNormOfGeneral
import Definitions.hex_ea.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductBounds
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.GramProductBounds
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K]
namespace Formalism.MainNotions.GramProductBounds
theorem _root_.solution {n l : ℕ} (hl : l ≤ n) (g : Fin n → K) (hg : ∀ k : Fin n, l ≤ k.val → g k = 0) :
    ∑ k, g k = ∑ k' : Fin l, g (Fin.castLE hl k') := by
  symm
  rw [show (∑ k' : Fin l, g (Fin.castLE hl k')) = ∑ k ∈ Finset.univ.map (Fin.castLEEmb hl), g k by
    rw [Finset.sum_map]; rfl]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  apply hg
  by_contra h
  push Not at h
  exact hk (Finset.mem_map.2 ⟨⟨k.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
end Formalism.MainNotions.GramProductBounds
