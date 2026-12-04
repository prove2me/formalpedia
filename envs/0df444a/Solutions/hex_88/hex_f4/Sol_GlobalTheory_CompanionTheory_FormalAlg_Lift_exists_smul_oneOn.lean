-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_smul_oneOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:49:56.313535+00:00
-- url     : https://prove2.me/submissions/27d7f24f-cfab-4fe9-8a84-9543f1e297f6

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_9f.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningAffinePreimageStatement
import Definitions.hex_58.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechCoverCompatible
import Definitions.hex_a6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechRestrictionCommutesStatement
import Definitions.hex_0f.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningTwistedSectionTransition
import Definitions.hex_41.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftClosedEmbedding
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution {X : Scheme.{0}} {N : LB X} (hN : N.IsLB) {a : ℤ} (h : a = 0) (V : X.Opens)
    (x : SecOn (pw N a) V) : ∃ c : Γ(X, V), c • oneOn N h V = x := by
  subst h
  obtain ⟨c, hc⟩ := GlobalTheory.LB.exists_fun_of_cover (fun k => V ⊓ N.U k) (fun k => inf_le_left)
    (GlobalTheory.LB.le_iSup_inf hN.cover V) (fun k => GlobalTheory.LB.coord x k) (fun k l => by
      have := GlobalTheory.LB.coord_rel x k l (W := (V ⊓ N.U k) ⊓ (V ⊓ N.U l)) inf_le_left inf_le_right
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
      rw [show (AbLaw.pw N 0).g k l = N.g k l ^ (0 : ℤ) from rfl, zpow_zero, Units.val_one] at this
      erw [map_one, one_mul] at this
      exact this)
  refine ⟨c, GlobalTheory.LB.sec_ext fun k => ?_⟩
  rw [GlobalTheory.LB.coord_smul]
  erw [hc k]
  exact mul_one _
end GlobalTheory.CompanionTheory.FormalAlg.Lift
