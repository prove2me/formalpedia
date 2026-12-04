-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OmBridge.toOm_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:09:09.305054+00:00
-- url     : https://prove2.me/submissions/1251d04f-db23-4e65-bf63-523da828bab2

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_d4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormsToCechSmul
import Theorems.hex_3b.hex_9f.Thm_GlobalTheory_CompanionTheory_OmBridge_algebraMap_sec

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OmBridge
open GlobalTheory.HodgeCoh GlobalTheory.CechDR
variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
namespace GlobalTheory.CompanionTheory.OmBridge
theorem _root_.solution (a : ℕ) (W : X.Opens) (r : K) (x : OmU q W a) :
    letI := algΓ q
    CrystallineSemistableComparison.Om.Cech.toOm q a W (r • x) =
      (smulAbRingHom (Omega q a) (algebraMap K Γ(X, ⊤) r)).hom.app (op W) (CrystallineSemistableComparison.Om.Cech.toOm q a W x) := by
  letI := algΓ q
  rw [← algebraMap_smul (Sec q W) r x]
  have h := ((toOmega q a).app (op W)).hom.map_smul (algebraMap K (Sec q W) r) x
  refine h.trans ?_
  rw [algebraMap_sec q W r]
  rfl
end GlobalTheory.CompanionTheory.OmBridge
