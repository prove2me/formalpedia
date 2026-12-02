-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.redg_qred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:40:59.784195+00:00
-- url     : https://prove2.me/submissions/0ab1f8ee-543c-4abc-b1fe-24de9c72a9f8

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
variable {l : ℕ}
namespace GlobalTheory.CompanionTheory.TowFlat
theorem _root_.solution {K L : Cx.{1} W} {c : ℕ} (f : Cx.Hom K (quo l L c) (RingHom.id W)) {b b' : ℕ} (hbb : b ≤ b')
    (hb : b' ≤ c) (i : ℕ) (x : (quo l K b').X i) :
    (redg l L hbb).f i ((qred l f hb).f i x) = (qred l f (hbb.trans hb)).f i ((redg l K hbb).f i x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨t, ht⟩ := Submodule.Quotient.mk_surjective _ (f.f i y)
  change (redg l L hbb).f i ((redg l L hb).f i (f.f i y)) = (redg l L (hbb.trans hb)).f i (f.f i y)
  rw [← ht]
  rfl
end GlobalTheory.CompanionTheory.TowFlat
