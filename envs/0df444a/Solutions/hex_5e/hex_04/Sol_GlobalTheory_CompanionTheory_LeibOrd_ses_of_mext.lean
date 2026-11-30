-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.ses_of_mext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:13.880727+00:00
-- url     : https://prove2.me/submissions/23d22f19-4105-47b9-876c-8b7cf95d4201

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_00.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicExtensionExact
import Theorems.hex_3e.hex_45.Thm_GlobalTheory_CompanionTheory_LeibOrd_ses_of_subQuot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd
namespace GlobalTheory.CompanionTheory.LeibOrd
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n : ℕ) (A B C : MRep k n) : MExt A B C → Ses A.ρ B.ρ C.ρ := by
  rintro ⟨S, ⟨e₁⟩, ⟨e₂⟩⟩
  exact ses_of_subQuot S e₁ e₂
end GlobalTheory.CompanionTheory.LeibOrd
