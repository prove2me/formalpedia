-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.mem_of_mon_spans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:11:31.374845+00:00
-- url     : https://prove2.me/submissions/d344f709-5153-44d0-9e26-0f3551a9def7

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan
import Theorems.hex_93.hex_e1.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_mem_of_mons
import Theorems.hex_32.hex_27.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_form_multi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
theorem _root_.solution (S : Finset (Fin d)) {a : ℕ} (q₀ : Prop) (q : Fin a → Prop) (hq : q₀ ∨ ∃ k, q k)
    (y₀ : R0 K n d S) (h₀ : y₀ ∈ MonS K n S q₀) (y : Fin a → R0 K n d S)
    (hy : ∀ i, y i ∈ Submodule.span K (MonS K n S (q i))) :
    omMap (incl le_top) a (form K y₀ y) ∈ goodSpan K n d S a := by
  have hle : (cone S : AddSubmonoid (Gam n d)) ≤ ⊤ := le_top
  have h := form_multi (K := K) (A := R0 K n d S) (N := Om K (Lr K n d) a) (omMap (incl hle) a)
    (goodSpan K n d S a) y₀ (fun i => MonS K n S (q i)) (fun x hx => mem_of_mons S q₀ q hq y₀ h₀ x hx) y
  exact h hy
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
