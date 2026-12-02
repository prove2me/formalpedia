-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.tr_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:40:07.386516+00:00
-- url     : https://prove2.me/submissions/24804802-a496-41c7-b97f-163a0ba77c79

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower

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
theorem _root_.solution {a c : ℕ} (hb : a ≤ a + 1) (h : a + 1 ≤ c) (h' : a ≤ c) (i : ℕ) (x : (quo l (Kt a) a).X i) :
    (tr l Kt ψ hb h).f i ((qred l (ψ a) (le_refl a)).f i x) = (tr l Kt ψ (le_refl a) h').f i x := by
  induction c, h using Nat.le_induction with
  | base =>
    rw [tr_self_f, tr_succ_f l Kt ψ (le_refl a) (le_refl a), tr_self_f]
  | succ c hc ih =>
    rw [tr_succ_f l Kt ψ hb hc, tr_succ_f l Kt ψ (le_refl a) (hb.trans hc), ih (hb.trans hc)]
end GlobalTheory.CompanionTheory.TowFlat
