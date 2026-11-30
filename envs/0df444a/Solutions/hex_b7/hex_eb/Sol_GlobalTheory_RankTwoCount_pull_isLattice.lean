-- Prove2me | solution 1 for GlobalTheory.RankTwoCount.pull_isLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:45:02.348361+00:00
-- url     : https://prove2.me/submissions/ca99a2a9-dade-4427-9419-e28d3da11266

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_3c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassNumberLeMinkowskiCount
import Definitions.hex_60.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootDiscrGeThreeHalvesOfIsTotallyComplexStatement
import Definitions.hex_c3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnimodularPlaneSplitAlongVectorStatement
import Definitions.hex_25.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardUnimodularGluingsTwoLinesLeStatement
import Definitions.hex_ff.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardRealGeneratedIdealsLeStatement
import Definitions.hex_e9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsShortVectorUnimodularHermitianLatticeRankTStatement
import Definitions.hex_44.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardRankOneHermitianLatticeClassesLeStatement
import Definitions.hex_00.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankTwoDefiniteUnimodularHermitianClassBound
import Theorems.hex_24.hex_2a.Thm_GlobalTheory_RankTwoCount_mem_pull
import Theorems.hex_29.hex_c7.Thm_GlobalTheory_RankTwoCount_mulVec_inv_cancel
import Theorems.hex_e1.hex_b2.Thm_GlobalTheory_RankTwoCount_inv_mulVec_cancel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.RankTwoCount
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.RankTwoCount
theorem _root_.solution {r : ℕ} (γ : GL (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E))
    (h : Submodule.IsLattice E Λ) : Submodule.IsLattice E (pull γ Λ) := by
  have hm : pull γ Λ = Λ.map ((Matrix.mulVecLin
      ((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E)).restrictScalars (𝓞 E)) := by
    ext y
    rw [mem_pull, Submodule.mem_map]
    constructor
    · intro hy
      exact ⟨_, hy, inv_mulVec_cancel γ y⟩
    · rintro ⟨x, hx, rfl⟩
      change (γ : Matrix (Fin r) (Fin r) E) *ᵥ (((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E) *ᵥ x) ∈ Λ
      rwa [mulVec_inv_cancel]
  refine ⟨hm ▸ h.fg.map _, ?_⟩
  rw [eq_top_iff]
  intro y _
  have hy : (γ : Matrix (Fin r) (Fin r) E) *ᵥ y ∈ Submodule.span E (Λ : Set (Fin r → E)) := by
    rw [h.span_eq_top]; trivial
  have := Submodule.mem_map_of_mem (f := Matrix.mulVecLin
      ((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E)) hy
  rw [Submodule.map_span, Matrix.mulVecLin_apply, inv_mulVec_cancel] at this
  rw [hm]
  exact this
end GlobalTheory.RankTwoCount
