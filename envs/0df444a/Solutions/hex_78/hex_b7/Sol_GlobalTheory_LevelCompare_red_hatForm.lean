-- Prove2me | solution 1 for GlobalTheory.LevelCompare.red_hatForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:02:28.369817+00:00
-- url     : https://prove2.me/submissions/7c4ccf18-4e38-449e-bfdc-617310e40bba

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_28.hex_54.Thm_GlobalTheory_LevelCompare_mem_mulSub
import Theorems.hex_c3.hex_03.Thm_GlobalTheory_LevelCompare_hatForm_tmul
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
namespace GlobalTheory.LevelCompare
theorem _root_.solution {n : ℕ+} {x y : Lhat D} {a b : D.La} (hx : x - 1 ⊗ₜ a ∈ mulSub D n)
    (hy : y - 1 ⊗ₜ b ∈ mulSub D n) : Zhat.red n (hatForm D x y) = (D.EF a b : ℤ) := by
  obtain ⟨u, hu⟩ := mem_mulSub.1 hx
  obtain ⟨v, hv⟩ := mem_mulSub.1 hy
  rw [sub_eq_iff_eq_add] at hu hv
  rw [hu, hv]
  simp [hatForm_tmul]
end GlobalTheory.LevelCompare
