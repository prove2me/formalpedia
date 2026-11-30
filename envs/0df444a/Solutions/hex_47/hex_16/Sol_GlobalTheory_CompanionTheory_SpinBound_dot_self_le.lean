-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SpinBound.dot_self_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:48:31.289139+00:00
-- url     : https://prove2.me/submissions/24f3fa74-3779-49d7-97ce-ee45f66d925e

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ExpansionTerms
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealCompression
import Definitions.hex_5a.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignAntisymmetric
import Definitions.hex_50.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestTermLemmaReal
import Theorems.hex_3d.hex_31.Thm_GlobalTheory_CompanionTheory_SpinBound_supp_perm
import Theorems.hex_64.hex_61.Thm_GlobalTheory_CompanionTheory_SpinBound_dot_antitone
import Theorems.hex_42.hex_4e.Thm_GlobalTheory_CompanionTheory_SpinBound_domC_anti
import Theorems.hex_f0.hex_c8.Thm_GlobalTheory_CompanionTheory_SpinBound_dot_sq_le
import Theorems.hex_eb.hex_11.Thm_GlobalTheory_CompanionTheory_RealMult_Short_d_perm
import Theorems.hex_7b.hex_62.Thm_GlobalTheory_CompanionTheory_RealMult_Short_d_self_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SpinBound
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (dot)
open GlobalTheory.CompanionTheory.RealMult.Short
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.SpinBound
theorem _root_.solution (x : Fin n → ℝ) (hx : ∀ g, dot x g ≤ supp g) :
    dot x x ≤ dot (rhoV n) (rhoV n) := by
  have h1 := hx x
  have e1 : domC x = x ∘ Tuple.sort (fun a => -x a) := rfl
  have h2 : supp x = dot (domC x) (rhoV n) := by
    rw [dot_antitone _ (domC_anti x), e1, supp_perm]
  have h3 : dot (domC x) (domC x) = dot x x := by
    rw [e1, d_perm]
  have h4 := dot_sq_le (domC x) (rhoV n)
  rw [h3, ← h2] at h4
  have h5 := d_self_nonneg x
  have h6 := d_self_nonneg (rhoV n)
  by_contra hlt
  have hlt' := not_le.1 hlt
  nlinarith
end GlobalTheory.CompanionTheory.SpinBound
