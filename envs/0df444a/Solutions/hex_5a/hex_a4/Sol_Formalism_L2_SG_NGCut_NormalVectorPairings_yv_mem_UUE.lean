-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.NormalVectorPairings.yv_mem_UUE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:11:26.06638+00:00
-- url     : https://prove2.me/submissions/08b73eea-b93a-4e75-bf9a-1e0484a1d0a7

import Mathlib
import Definitions.hex_79.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorEqPointMinor
import Definitions.hex_38.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_YvMemUUE
import Theorems.hex_5f.hex_1e.Thm_P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_X__le_UUE_0b6f2168374f
import Theorems.hex_d2.hex_78.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_z_mem_UUE
import Theorems.hex_d8.hex_31.Thm_P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_z__mem_UUE_8600afa1fa63

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module
open Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
theorem _root_.solution (Λ : Submodule (NumberField.RingOfIntegers E) S.V) (hΛ : Submodule.IsLattice E Λ)
    (F : LFlag S r T) (F' : LFlag S r T') (hL : IsLift Λ F) (hL' : IsLift Λ F') :
    yv F.fl F'.fl ∈ UUE Λ F F' := by
  have hf : ∀ b, F'.fl.fvec b ∈ UUE Λ F F' := by
    intro b
    refine Fin.lastCases ?_ (fun i => ?_) b
    · rw [Formalism.MainNotions.S.FlagG.fvec, Fin.snoc_last]
      exact z'_mem_UUE Λ hΛ F F' hL hL'
    · rw [Formalism.MainNotions.S.FlagG.fvec, Fin.snoc_castSucc]
      exact X'_le_UUE Λ hΛ F F' hL hL' (Submodule.subset_span ⟨i, rfl⟩)
  unfold yv omp
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (hf b))) (Submodule.smul_mem _ _ (z_mem_UUE Λ hΛ F F' hL hL'))
end Formalism.L2.SG.NGCut.NormalVectorPairings
