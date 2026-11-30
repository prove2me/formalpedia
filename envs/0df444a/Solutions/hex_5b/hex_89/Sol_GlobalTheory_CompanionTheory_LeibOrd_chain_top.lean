-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.chain_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:29:40.004068+00:00
-- url     : https://prove2.me/submissions/9814d8b7-9858-4f4d-ba89-91ec7796c54e

import Mathlib
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_d9.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPsiMinusExactStatement
import Definitions.hex_f4.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPhiMinusExactStatement
import Definitions.hex_51.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPhiMinusStatement
import Definitions.hex_29.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinusStatement
import Definitions.hex_db.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothSmInd
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Theorems.hex_34.hex_e1.Thm_GlobalTheory_CompanionTheory_LeibOrd_ses_right
import Theorems.hex_57.hex_6d.Thm_GlobalTheory_CompanionTheory_LeibOrd_equiv_of_ses_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {R R' : ℕ → GRep k n → Prop} {Z Z' : ℕ → Prop}
namespace GlobalTheory.CompanionTheory.LeibOrd
theorem _root_.solution {a b : ℕ} {X Y C : GRep k n} (hs : Ses Y.ρ X.ρ C.ρ) (ht : Top R Z a C)
    (hc : Chain R Z (a + 1) b Y) : Chain R Z a b X := by
  rcases ht with ⟨A, hR, ⟨e⟩⟩ | ⟨hZ, h0⟩
  · exact Chain.step hR (ses_right e hs) hc
  · exact Chain.skip hZ (equiv_of_ses_zero hs) hc
end GlobalTheory.CompanionTheory.LeibOrd
