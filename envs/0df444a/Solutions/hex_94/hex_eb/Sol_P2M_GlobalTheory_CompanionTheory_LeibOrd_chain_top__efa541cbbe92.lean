-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_LeibOrd_chain_top__efa541cbbe92
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:50:18.938334+00:00
-- url     : https://prove2.me/submissions/c8c0366c-f8fa-4ae2-80b3-c295e972dbe5

import Mathlib
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_d9.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPsiMinusExactStatement
import Definitions.hex_f4.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPhiMinusExactStatement
import Definitions.hex_51.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPhiMinusStatement
import Definitions.hex_29.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinusStatement
import Definitions.hex_db.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothSmInd
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Theorems.hex_37.hex_2d.Thm_GlobalTheory_CompanionTheory_LeibOrd_ses_zero_left
import Theorems.hex_3e.hex_df.Thm_GlobalTheory_CompanionTheory_LeibOrd_chain_zero
import Theorems.hex_5b.hex_89.Thm_GlobalTheory_CompanionTheory_LeibOrd_chain_top
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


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
theorem _root_.solution {a : ℕ} {X : GRep k n} (ht : Top R Z a X) (d : ℕ) (hZ : ∀ c, a + 1 ≤ c → c < a + 1 + d → Z c) :
    Chain R Z a (a + 1 + d) X := by
  obtain ⟨e⟩ : Nonempty (X.ρ.Equiv X.ρ) := ⟨Representation.Equiv.refl _⟩
  exact chain_top (Y := zeroG n) (ses_zero_left e) ht (chain_zero inferInstance d _ hZ)
end GlobalTheory.CompanionTheory.LeibOrd
