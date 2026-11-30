-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.mem_of_spans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:13:00.472505+00:00
-- url     : https://prove2.me/submissions/caa9a47a-fbc8-4837-bb6f-a68cd6fb91b7

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan
import Theorems.hex_a6.hex_6e.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_mem_of_mon_spans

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
    (y₀ : R0 K n d S) (h₀ : y₀ ∈ Submodule.span K (MonS K n S q₀)) (y : Fin a → R0 K n d S)
    (hy : ∀ i, y i ∈ Submodule.span K (MonS K n S (q i))) :
    omMap (incl le_top) a (form K y₀ y) ∈ goodSpan K n d S a := by
  induction h₀ using Submodule.span_induction with
  | mem y₀ h₀ =>
    exact mem_of_mon_spans S q₀ q hq y₀ h₀ y hy
  | zero =>
    have h1 : form K (0 : R0 K n d S) y = 0 := by unfold form; rw [zero_smul]
    rw [h1, map_zero]
    exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    have h1 : form K (u + v) y = form K u y + form K v y := by unfold form; rw [add_smul]
    rw [h1, map_add]
    exact Submodule.add_mem _ hu hv
  | smul c u _ hu =>
    have h1 : form K (c • u) y = c • form K u y := by unfold form; rw [smul_assoc]
    rw [h1, map_smul]
    exact Submodule.smul_mem _ _ hu
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
