-- Prove2me | solution 1 for GlobalTheory.LoopC.FrCount.symm_mem_X_mapFlag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:29:53.086281+00:00
-- url     : https://prove2.me/submissions/f00b4c2e-c555-4fcb-ba5c-6a9bf1955d02

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardExactGramIntegralFrameClassesLeStatement
import Definitions.hex_df.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsExactGramFrameInTermClassStatement
import Definitions.hex_17.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameFixingIsometrySplitRowLatticeStatement
import Definitions.hex_d0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameTermCountSublatticeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrCount
open GlobalTheory.LoopC.FrEqv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace GlobalTheory.LoopC.FrCount
theorem _root_.solution (n : S.V ≃ₗ[E] S.V) (hn : n ∈ Formalism.HermitianLatticesTheory.isom S.hT) (G : LFlag S r T') {y : S.V}
    (hy : y ∈ Xsp (mapFlag n hn G)) : n.symm y ∈ Xsp G := by
  have : Xsp (mapFlag n hn G) ≤ (Xsp G).comap (n.symm : S.V →ₗ[E] S.V) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    change n.symm (n (G.fl.e a)) ∈ Xsp G
    rw [n.symm_apply_apply]
    exact Submodule.subset_span ⟨a, rfl⟩
  exact this hy
end GlobalTheory.LoopC.FrCount
