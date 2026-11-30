-- Prove2me | solution 1 for GlobalTheory.LevelCompare.IsSimil.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:42:34.711799+00:00
-- url     : https://prove2.me/submissions/c0694ca4-8452-4369-980b-e4d0bfb141d9

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_c3.hex_03.Thm_GlobalTheory_LevelCompare_hatForm_tmul
import Theorems.hex_f0.hex_b5.Thm_GlobalTheory_SimAlg_exists_form_eq_one
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
namespace IsSimil
theorem _root_.solution (hpq : 1 ≤ D.p + D.q) {u : Lhat D ≃ₗ[Zhat] Lhat D} {ν ν' : Zhatˣ} (h : IsSimil u ν)
    (h' : IsSimil u ν') : ν = ν' := by
  obtain ⟨a, b, hab⟩ := SimAlg.exists_form_eq_one hpq
  have := (h.2 (1 ⊗ₜ a) (1 ⊗ₜ b)).symm.trans (h'.2 _ _)
  rw [hatForm_tmul, hab] at this
  exact Units.ext (by simpa using this)
end IsSimil
end GlobalTheory.LevelCompare
