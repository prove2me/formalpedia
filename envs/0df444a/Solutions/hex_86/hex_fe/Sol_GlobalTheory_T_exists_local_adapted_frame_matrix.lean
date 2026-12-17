-- Prove2me | solution 1 for GlobalTheory.T.exists_local_adapted_frame_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:17:36.519726+00:00
-- url     : https://prove2.me/submissions/ba04282f-33f9-450f-8547-0d157a085cb4

import Mathlib
import Definitions.hex_2d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalAdaptedFrameMatrix
import Mathlib
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFramePullbackSections
import Definitions.hex_90.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalAdaptedFrameMatrixStatement
import Theorems.hex_fc.hex_2f.Thm_GlobalTheory_FlagOverField_exists_adFrame_near
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagCell GlobalTheory.FlagConnect GlobalTheory.CovTest GlobalTheory.FlagOverField
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (Y : Var F) (ι : Type) [Fintype ι] (r : ι → ℕ) (E : ι → (Sp F).Modules) (e : ∀ a, Fin (r a) → Γ(E a, ⊤)) (fl : ∀ a, Vert.Flag ((Scheme.Modules.pullback Y.str).obj (E a)) (r a)), (∀ a, IsVB (E a) (r a)) → (∀ a, IsFrame (e a)) → ∀ y : Y.X, ∃ (U : Y.X.Opens) (A : Mat r Y.Fn), y ∈ U ∧ ∀ z ∈ U, AdFrame e fl z A := by
  first | exact @GlobalTheory.FlagOverField.exists_adFrame_near | exact GlobalTheory.FlagOverField.exists_adFrame_near | (intros; apply GlobalTheory.FlagOverField.exists_adFrame_near <;> assumption)
end _root_.GlobalTheory.T
