-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.Chain.tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:27:54.046279+00:00
-- url     : https://prove2.me/submissions/1642bcbd-3054-498d-975d-0fa68f89136c

import Mathlib
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_d9.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPsiMinusExactStatement
import Definitions.hex_f4.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPhiMinusExactStatement
import Definitions.hex_51.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPhiMinusStatement
import Definitions.hex_29.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinusStatement
import Definitions.hex_db.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothSmInd
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Theorems.hex_9e.hex_31.Thm_GlobalTheory_CompanionTheory_LeibOrd_ses_twist
import Theorems.hex_09.hex_63.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_refl
import Theorems.hex_05.hex_a1.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_tw
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
namespace Chain
theorem _root_.solution {a b : ℕ} {X : GRep k n} (s : ℝ) (h : Chain R Z a b X) :
    Chain (fun c A' => ∃ A, R c A ∧ GIso A' (A.tw s)) Z a b (X.tw s) := by
  induction h with
  | nil a X hs => exact Chain.nil _ _ hs
  | step h hs _ ih => exact Chain.step ⟨_, h, giso_refl _⟩ (ses_twist _ hs) ih
  | skip h he _ ih => exact Chain.skip h (giso_tw s he) ih
end Chain
end GlobalTheory.CompanionTheory.LeibOrd
