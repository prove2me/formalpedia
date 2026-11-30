-- Prove2me | solution 1 for GlobalTheory.LoopC.RowSplit.exists_chg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:01:25.801739+00:00
-- url     : https://prove2.me/submissions/d19bc6cb-567d-48a2-8797-8f8f81439278

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_09.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameFixingIsometrySplitRowLattice
import Theorems.hex_f7.hex_b5.Thm_GlobalTheory_LoopC_RowSplit_chg_isom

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowSplit
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
namespace GlobalTheory.LoopC.RowSplit
theorem _root_.solution {e f f' : Fin r → S.V} (h : IsHyp e f) (h' : IsHyp e f') :
    ∃ n : S.V ≃ₗ[E] S.V, n ∈ Formalism.HermitianLatticesTheory.isom S.hT ∧ ∀ v, n v = chg e f f' v := by
  have hi : Function.Injective (chg e f f') := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine S.nondeg.2 x fun y => ?_
    rw [← chg_isom h h', hx, map_zero]
  exact ⟨LinearEquiv.ofInjectiveEndo _ hi, fun x y => chg_isom h h' x y, fun v => rfl⟩
end GlobalTheory.LoopC.RowSplit
