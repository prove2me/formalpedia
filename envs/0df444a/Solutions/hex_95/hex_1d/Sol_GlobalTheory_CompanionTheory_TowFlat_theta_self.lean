-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.theta_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:40:03.017199+00:00
-- url     : https://prove2.me/submissions/9d351636-73e4-4c0d-ac67-ad5d9ded759d

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
import Theorems.hex_33.hex_6c.Thm_GlobalTheory_CompanionTheory_LsRho_mapH_eq_self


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
namespace GlobalTheory.CompanionTheory.TowFlat
theorem _root_.solution (j c : ℕ) (x : (Kt c).H j) :
    theta l Kt ψ j (le_refl c) x = (prj l (Kt c) c).mapH j x :=
  mapH_eq_self _ j (tr_self_f l Kt ψ (le_refl c) j) _
end GlobalTheory.CompanionTheory.TowFlat
