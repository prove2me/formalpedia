-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechZero.zeroEquiv_eq_equivZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:35:57.458022+00:00
-- url     : https://prove2.me/submissions/97bf292d-00a5-4f1b-ae29-97c4971fc829

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_64.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechH0PullCompat
import Theorems.hex_a9.hex_58.Thm_P2M_GlobalTheory_SheafLES_equivZero_mk__f9955a9468d8
import Theorems.hex_2d.hex_2e.Thm_P2M_GlobalTheory_SiteCoh_zeroEquiv_mk__3c6a869cada8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechZero
namespace GlobalTheory.CompanionTheory.CechZero
theorem _root_.solution {X : TopCat.{0}} (F : AbSheaf X) (W : Opens X) (x : Sheaf.H'.{0} F 0 W) :
    GlobalTheory.SiteCoh.zeroEquiv F W x = GlobalTheory.SheafLES.equivZero.{0} F W x := by
  obtain ⟨φ, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).surjective x
  rw [GlobalTheory.SheafLES.equivZero_mk₀]
  exact GlobalTheory.SiteCoh.zeroEquiv_mk₀ F W φ
end GlobalTheory.CompanionTheory.CechZero
