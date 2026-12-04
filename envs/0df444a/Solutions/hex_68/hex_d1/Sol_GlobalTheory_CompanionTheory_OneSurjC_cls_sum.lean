-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.cls_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:42:54.527374+00:00
-- url     : https://prove2.me/submissions/40a591bf-3645-4a47-8248-0fac62007c2e

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem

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
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.OneSurjC
theorem _root_.solution {C : Cx.{w} R} {a : ℕ} {κ : Type} [Fintype κ] (c : κ → ℤ) (v : κ → C.X a) (hv : ∀ k, C.d a (v k) = 0)
    (h : C.d a (∑ k, c k • v k) = 0) : C.cls (∑ k, c k • v k) h = ∑ k, c k • C.cls (v k) (hv k) := by
  have e : (⟨∑ k, c k • v k, h⟩ : C.Z a) = ∑ k, c k • (⟨v k, hv k⟩ : C.Z a) := by
    apply Subtype.ext
    simp
  unfold Cx.cls
  rw [e]
  change Submodule.mkQ _ _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => map_zsmul _ _ _
end GlobalTheory.CompanionTheory.OneSurjC
