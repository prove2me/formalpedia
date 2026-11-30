-- Prove2me | solution 1 for GlobalTheory.LoopV.Cong.isAutLam_of_mapsTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:37:39.567636+00:00
-- url     : https://prove2.me/submissions/5945b5d2-bbbc-45c5-a7b9-4ae26afc43a4

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetFromBlocksSingle
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_7f.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLattice
import Definitions.hex_b3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CongruenceStabUFromIntegralUnipotentIsometry
import Theorems.hex_8e.hex_97.Thm_GlobalTheory_LoopV_Cong_mem_unimod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cong
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace GlobalTheory.LoopV.Cong
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} (hΛ : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ)
    {n : S.V ≃ₗ[E] S.V} (hn : n ∈ Formalism.HermitianLatticesTheory.isom S.hT) (h : ∀ x ∈ Λ, n x ∈ Λ) : IsAutLam S Λ n := by
  have hiso : ∀ a b, S.hT (n a) (n b) = S.hT a b := hn
  refine ⟨hn, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact h y hy
  · intro x hx
    refine Submodule.mem_map.mpr ⟨n.symm x, ?_, n.apply_symm_apply x⟩
    rw [mem_unimod hΛ]
    intro y hy
    rw [← hiso, LinearEquiv.apply_symm_apply]
    exact (mem_unimod hΛ x).1 hx (n y) (h y hy)
end GlobalTheory.LoopV.Cong
