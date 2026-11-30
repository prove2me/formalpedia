-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_fn_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:37:28.65107+00:00
-- url     : https://prove2.me/submissions/5257a862-dbb3-47cc-b175-135e52745dff

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_4f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpens
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
import Theorems.hex_ed.hex_00.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_le_iSup_inf_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
variable {X : Scheme.{0}} {N : LB X}
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution (hN : N.IsLB) {a : ℤ} (ha : a = 0) {W : X.Opens} (x : SecOn (pw N a) W) :
    ∃ g : Γ(X, W), ∀ i : N.ι,
      (GlobalTheory.LB.coord (L := pw N a) x i : Γ(X, W ⊓ N.U i)) = rs X inf_le_left g := by
  subst ha
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf (fun i => W ⊓ N.U i) W
    (fun i => homOfLE inf_le_left) (le_iSup_inf_chart hN W)
    (fun i => (GlobalTheory.LB.coord (L := pw N 0) x i : Γ(X, W ⊓ N.U i))) (fun i j => by
      have hij : (W ⊓ N.U i) ⊓ (W ⊓ N.U j) ≤ N.U i ⊓ N.U j := inf_le_inf inf_le_right inf_le_right
      have e := GlobalTheory.LB.coord_rel (L := pw N 0) x i j (W := (W ⊓ N.U i) ⊓ (W ⊓ N.U j)) inf_le_left
        inf_le_right hij
      have e1 : (((pw N 0).g i j : Γ(X, (pw N 0).U i ⊓ (pw N 0).U j)ˣ) : Γ(X, (pw N 0).U i ⊓ (pw N 0).U j)) = 1 := by
        show ((N.g i j ^ (0 : ℤ) : Γ(X, N.U i ⊓ N.U j)ˣ) : Γ(X, N.U i ⊓ N.U j)) = 1
        rw [zpow_zero, Units.val_one]
      erw [e1, map_one, one_mul] at e
      exact e)
  exact ⟨g, fun i => (hg i).symm⟩
end GlobalTheory.CompanionTheory.FormalAlg.Lift
