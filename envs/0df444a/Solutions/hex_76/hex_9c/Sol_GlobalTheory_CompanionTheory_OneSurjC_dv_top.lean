-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.dv_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:40:28.126848+00:00
-- url     : https://prove2.me/submissions/aecf924b-abc9-4f70-83e4-c38298444355

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
import Theorems.hex_bb.hex_8d.Thm_GlobalTheory_CompanionTheory_OneSurjC_Pv_zero
import Theorems.hex_4b.hex_60.Thm_GlobalTheory_CompanionTheory_OneSurjC_Vn_zero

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
variable {K : DCx.{w} R}
namespace GlobalTheory.CompanionTheory.OneSurjC
theorem _root_.solution {t : ℕ} {y : ∀ p q, K.X p q} (hD : K.D y = 0) (hs : Vn K (t + 1) y) (p : ℕ) : K.dv p t (y p t) = 0 := by
  have h := congrFun (congrFun hD p) (t + 1)
  rw [K.D_apply] at h
  have h1 : K.Dh y p (t + 1) = 0 := by
    cases p with
    | zero => rfl
    | succ p =>
      change K.dh p (t + 1) (y p (t + 1)) = 0
      rw [hs _ _ le_rfl, map_zero]
  rw [h1, zero_add] at h
  have h2 : (-1 : ℤ) ^ p • K.dv p t (y p t) = 0 := h
  have h3 := congrArg (fun v => (-1 : ℤ) ^ p • v) h2
  simpa [smul_smul, ← mul_pow] using h3
end GlobalTheory.CompanionTheory.OneSurjC
