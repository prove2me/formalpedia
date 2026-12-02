-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.theta_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:43:11.043143+00:00
-- url     : https://prove2.me/submissions/1ab0e044-7fde-4c73-82c6-3d8a9851ab34

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
import Theorems.hex_3a.hex_0c.Thm_GlobalTheory_CompanionTheory_TowFlat_theta_thetaE
import Theorems.hex_60.hex_11.Thm_GlobalTheory_CompanionTheory_TowFlat_ses_flat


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
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls GlobalTheory.CompanionTheory.LsRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowFlat
variable {W : Type} [CommRing W]
variable (l : ℕ) (Kt : ℕ → Cx.{1} W) (ψ : ∀ n, Cx.Hom (Kt n) (quo l (Kt (n + 1)) n) (RingHom.id W))
variable {l Kt ψ}
namespace GlobalTheory.CompanionTheory.TowFlat
theorem _root_.solution (hF : ∀ c, FlatL l c (Kt c)) (hq : ∀ m b (h : b ≤ m) j, Function.Bijective ((qred l (ψ m) h).mapH j))
    (j a b c : ℕ) (hc : a + b = c) (x : (Kt b).H j) :
    theta l Kt ψ (j + 1) (le_left hc) (deltaG hF hq j a b c hc x) =
      cn (ses_flat (hF c) hc (le_left hc) (fun i => (hF c i).1)) j (theta l Kt ψ j (le_right hc) x) :=
  theta_thetaE hF hq (j + 1) (le_left hc) _
end GlobalTheory.CompanionTheory.TowFlat
