-- Prove2me | solution 1 for GlobalTheory.TateMatrices.val_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T17:03:30.861917+00:00
-- url     : https://prove2.me/submissions/f44e4ef8-0aec-40b1-8740-d4a5231a4627

import Mathlib
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_75.hex_83.Def_ReciprocityTheory_DualLattices_CharR
import Definitions.hex_8c.hex_72.Def_ReciprocityTheory_DualLattices_SubMemSpan
import Definitions.hex_ac.hex_67.Def_ReciprocityTheory_DualLattices_ThmAAll
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_db.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsTateMatricesLink
import Theorems.hex_6d.hex_44.Thm_GlobalTheory_TateMatrices_val_natCast_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Matrix ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Be2
noncomputable section
open GlobalTheory
open GlobalTheory.TateMatrices
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.TateMatrices
theorem _root_.solution {Γ : Type} [AddCommGroup Γ] (a b : ZMod p) (x : Γ) (hx : p • x = 0) :
    (a + b).val • x = a.val • x + b.val • x := by
  rw [← add_nsmul, ← val_natCast_smul p (a.val + b.val) x hx]
  simp
end GlobalTheory.TateMatrices
