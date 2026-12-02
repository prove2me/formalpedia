-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.redg_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:59:26.644008+00:00
-- url     : https://prove2.me/submissions/2b7a7489-684b-4cd0-8721-45a02fb7d93a

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
import Theorems.hex_9b.hex_5f.Thm_GlobalTheory_CompanionTheory_TowFlat_redg_prj_H
import Theorems.hex_50.hex_8d.Thm_GlobalTheory_CompanionTheory_TowFlat_qred_prj_H
import Theorems.hex_0d.hex_bf.Thm_GlobalTheory_CompanionTheory_TowFlat_redg_self_H
import Theorems.hex_e5.hex_d5.Thm_GlobalTheory_CompanionTheory_TowFlat_redg_tr_H
import Theorems.hex_7a.hex_f6.Thm_GlobalTheory_CompanionTheory_TowFlat_tr_first_H
import Theorems.hex_87.hex_b0.Thm_GlobalTheory_CompanionTheory_TowFlat_theta_apply
import Theorems.hex_ee.hex_04.Thm_GlobalTheory_CompanionTheory_TowFlat_psi_r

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
variable (hψ : ∀ n j, Function.Bijective ((ψ n).mapH j))
namespace GlobalTheory.CompanionTheory.TowFlat
theorem _root_.solution (j a c : ℕ) (h : a + 1 ≤ c) (h' : a ≤ c) (y : (Kt (a + 1)).H j) :
    (redg l (Kt c) (Nat.le_succ a)).mapH j (theta l Kt ψ j h y) =
      theta l Kt ψ j h' ((tsys l Kt ψ hψ j).r a y) := by
  rw [theta_apply, theta_apply, redg_tr_H l Kt ψ (Nat.le_succ a) (le_refl (a + 1)) h j, redg_prj_H,
    ← tr_first_H l Kt ψ (Nat.le_succ a) h h' j, qred_prj_H, redg_self_H, psi_r]
end GlobalTheory.CompanionTheory.TowFlat
