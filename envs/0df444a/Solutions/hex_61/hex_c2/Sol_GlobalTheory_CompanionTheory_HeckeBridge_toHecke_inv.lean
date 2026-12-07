-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeBridge.toHecke_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:53.355843+00:00
-- url     : https://prove2.me/submissions/9e87600c-ae98-40d2-926c-8c9eae76ee09

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_32.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousIdeleCircle
import Theorems.hex_fa.hex_88.Thm_GlobalTheory_CompanionTheory_HeckeBridge_coe_toIdele
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds GlobalTheory.HeckeEps
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeBridge
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CompanionTheory.HeckeBridge
theorem _root_.solution (χ : HChar E) (hu : IsUnitary χ) (hu' : IsUnitary χ⁻¹) : toHecke χ⁻¹ hu' = (toHecke χ hu)⁻¹ := by
  ext c
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  show (((toHecke χ⁻¹ hu').toIdele x : Circle) : ℂ) = ((((toHecke χ hu).toIdele x)⁻¹ : Circle) : ℂ)
  rw [coe_toIdele, Circle.coe_inv, coe_toIdele]
  exact Units.val_inv_eq_inv_val (χ.1 x)
end GlobalTheory.CompanionTheory.HeckeBridge
