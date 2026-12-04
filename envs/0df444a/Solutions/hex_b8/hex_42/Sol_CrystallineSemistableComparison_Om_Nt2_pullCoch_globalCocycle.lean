-- Prove2me | solution 1 for CrystallineSemistableComparison.Om.Nt2.pullCoch_globalCocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:08:10.238802+00:00
-- url     : https://prove2.me/submissions/f2c6886a-bace-4cd8-b0d4-5236aac2cdd3

import Mathlib
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
import Definitions.hex_77.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafPullConnectingCompatStatement
import Definitions.hex_f0.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechShortExactPullCompatStatement
import Definitions.hex_b0.hex_31.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_ZeroOne
import Theorems.hex_95.hex_b0.Thm_GlobalTheory_QCoh_res_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Nt2
open GroundTheory.Arith.SchemeCoh GlobalTheory.SheafPull CrystallineSemistableComparison.Om.Cech
namespace CrystallineSemistableComparison.Om.Nt2
theorem _root_.solution {X Y : TopCat.{0}} (f : X ⟶ Y) {P : (Opens Y)ᵒᵖ ⥤ AddCommGrpCat.{0}}
    {Q : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{0}} (φ : P ⟶ (Opens.map f).op ⋙ Q) {κ ι : Type} (V : κ → Opens Y)
    (U : ι → Opens X) (τ : ι → κ) (hτ : ∀ i, U i ≤ (Opens.map f).obj (V (τ i))) (s : P.obj (op ⊤)) :
    pullCoch f φ V U τ hτ 0 (globalCocycle P V s).1 =
      (globalCocycle Q U (GroundTheory.Arith.SchemeCoh.res Q (top_le_map f) (φ.app (op ⊤) s))).1 := by
  funext j
  change GroundTheory.Arith.SchemeCoh.res Q _ (φ.app _ (GroundTheory.Arith.SchemeCoh.res P _ s)) =
    GroundTheory.Arith.SchemeCoh.res Q _ (GroundTheory.Arith.SchemeCoh.res Q _ (φ.app (op ⊤) s))
  rw [app_res_map, GroundTheory.Arith.SchemeCoh.res_res, GroundTheory.Arith.SchemeCoh.res_res]
end CrystallineSemistableComparison.Om.Nt2
