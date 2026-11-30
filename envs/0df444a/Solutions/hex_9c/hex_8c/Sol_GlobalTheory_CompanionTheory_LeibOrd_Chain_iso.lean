-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.Chain.iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:27:38.096994+00:00
-- url     : https://prove2.me/submissions/a9122b0c-003a-4a26-95d2-f5bcc22e7e55

import Mathlib
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_d9.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPsiMinusExactStatement
import Definitions.hex_f4.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicPhiMinusExactStatement
import Definitions.hex_51.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPhiMinusStatement
import Definitions.hex_29.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothPsiMinusStatement
import Definitions.hex_db.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothSmInd
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Theorems.hex_c9.hex_f3.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_trans
import Theorems.hex_61.hex_c7.Thm_GlobalTheory_CompanionTheory_LeibOrd_ses_mid
import Theorems.hex_d5.hex_38.Thm_GlobalTheory_CompanionTheory_LeibOrd_subsingleton_of_giso
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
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
theorem _root_.solution {a b : ℕ} {X X' : GRep k n} (h : Chain R Z a b X) (e : GIso X X') : Chain R Z a b X' := by
  cases h with
  | nil a X hs => exact Chain.nil _ _ (subsingleton_of_giso e)
  | step hR hs hc => obtain ⟨e⟩ := e; exact Chain.step hR (ses_mid e hs) hc
  | skip hZ he hc => exact Chain.skip hZ (giso_trans he e) hc
end Chain
end GlobalTheory.CompanionTheory.LeibOrd
