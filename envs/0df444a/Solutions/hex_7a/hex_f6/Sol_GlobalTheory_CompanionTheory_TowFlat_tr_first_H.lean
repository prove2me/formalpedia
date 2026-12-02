-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.tr_first_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:42:52.393229+00:00
-- url     : https://prove2.me/submissions/d2089990-d7b4-4bac-986d-8c33e0c66a49

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
import Theorems.hex_aa.hex_fc.Thm_GlobalTheory_CompanionTheory_TowFlat_tr_first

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
theorem _root_.solution {a c : ℕ} (hb : a ≤ a + 1) (h : a + 1 ≤ c) (h' : a ≤ c) (j : ℕ) (v : (quo l (Kt a) a).H j) :
    (tr l Kt ψ hb h).mapH j ((qred l (ψ a) (le_refl a)).mapH j v) = (tr l Kt ψ (le_refl a) h').mapH j v := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact congrArg Submodule.Quotient.mk (Subtype.ext (tr_first l Kt ψ hb h h' j z.1))
end GlobalTheory.CompanionTheory.TowFlat
