-- Prove2me | solution 1 for GlobalTheory.LevelCompare.exists_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:49:39.946249+00:00
-- url     : https://prove2.me/submissions/cfd1bf0c-506c-47e7-a45a-b01aa54b93ab

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_a8.hex_6a.Thm_GlobalTheory_LevelCompare_exists_eq_mul
import Theorems.hex_28.hex_54.Thm_GlobalTheory_LevelCompare_mem_mulSub
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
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
theorem _root_.solution {n : ℕ} (hn : 0 < n) (x : Lhat D) : ∃ a : D.La, x - 1 ⊗ₜ a ∈ mulSub D n := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul z a =>
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Zhat.red ⟨n, hn⟩ z)
    obtain ⟨w, hw⟩ := exists_eq_mul (n := ⟨n, hn⟩) (z := z - k) (by rw [map_sub, map_intCast, hk, sub_self])
    refine ⟨k • a, mem_mulSub.2 ⟨w ⊗ₜ a, ?_⟩⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, ← TensorProduct.smul_tmul, ← TensorProduct.sub_tmul, zsmul_one, hw]
    rfl
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    convert Submodule.add_mem _ ha hb using 1
    rw [TensorProduct.tmul_add]; abel
end GlobalTheory.LevelCompare
