-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.rho_selfT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:57:55.451485+00:00
-- url     : https://prove2.me/submissions/4522465c-6283-4bfa-810a-192185f3fd53

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
import Theorems.hex_95.hex_1d.Thm_GlobalTheory_CompanionTheory_TowFlat_theta_self
import Theorems.hex_bf.hex_b6.Thm_GlobalTheory_CompanionTheory_TowFlat_theta_rho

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
theorem _root_.solution (hF : ∀ c, FlatL l c (Kt c)) (hq : ∀ m b (h : b ≤ m) j, Function.Bijective ((qred l (ψ m) h).mapH j))
    (j c : ℕ) (x : (Kt c).H j) : rhoT hF hq j c c x = x := by
  apply (theta_bij hF hq j (le_refl c)).1
  rw [theta_rho hF hq j (le_refl c), theta_self]
end GlobalTheory.CompanionTheory.TowFlat
