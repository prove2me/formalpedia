-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowFlat.nug_qred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:39:36.111422+00:00
-- url     : https://prove2.me/submissions/7300d411-e1fd-4e64-bd8e-ad6ede7dc34b

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
import Theorems.hex_32.hex_76.Thm_GlobalTheory_CompanionTheory_TowFlat_mulc_mk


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
theorem _root_.solution {K L : Cx.{1} W} {c a : ℕ} (f : Cx.Hom K (quo l L c) (RingHom.id W)) (h : a ≤ c)
    (hk : ∀ i (x : K.X i), ((l : W) ^ c) • x = 0) (i : ℕ) (x : (quo l K a).X i) :
    (nug l L h).f i ((qred l f h).f i x) = f.f i ((mulc l K h hk).f i x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [mulc_mk, map_smul]
  change (nug l L h).f i ((redg l L h).f i (f.f i y)) = _
  obtain ⟨t, ht⟩ := Submodule.Quotient.mk_surjective _ (f.f i y)
  rw [← ht]
  rfl
end GlobalTheory.CompanionTheory.TowFlat
