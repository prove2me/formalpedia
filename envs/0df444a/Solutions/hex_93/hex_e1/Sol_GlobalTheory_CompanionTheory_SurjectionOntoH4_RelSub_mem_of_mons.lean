-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.mem_of_mons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:09:50.796534+00:00
-- url     : https://prove2.me/submissions/ab3b296f-24dc-42c5-8e43-721735058158

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan
import Theorems.hex_92.hex_52.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_form_mon_mem
import Theorems.hex_89.hex_aa.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_incl_mon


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
    (y₀ : R0 K n d S) (h₀ : y₀ ∈ MonS K n S q₀) (y : Fin a → R0 K n d S) (hy : ∀ i, y i ∈ MonS K n S (q i)) :
    omMap (incl le_top) a (form K y₀ y) ∈ goodSpan K n d S a := by
  obtain ⟨c₀, hc₀, hq₀, rfl⟩ := h₀
  choose c hc hqc hy' using hy
  obtain rfl : y = fun i => mon K (c i) (hc i) := funext hy'
  rw [omMap_form]
  simp only [incl_mon]
  refine form_mon_mem S c₀ c hc₀ hc ?_
  rcases hq with h | ⟨k, h⟩
  · exact Or.inl (hq₀ h)
  · exact Or.inr ⟨k, hqc k h⟩
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
