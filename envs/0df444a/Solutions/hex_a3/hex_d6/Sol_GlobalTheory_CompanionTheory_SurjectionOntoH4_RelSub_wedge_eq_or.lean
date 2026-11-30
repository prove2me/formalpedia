-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.wedge_eq_or
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:57:36.966267+00:00
-- url     : https://prove2.me/submissions/698afc95-a59b-4de7-acab-f8b1e3cb6d30

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan
import Theorems.hex_5c.hex_47.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_enumD_surj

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
theorem _root_.solution {a : ℕ} (f : Fin a → E n d) (D : {D : Finset (E n d) // D.card = a})
    (hf : Function.Injective f) (hD : ∀ i, f i ∈ D.1) :
    wedge (K := K) f = wedge (enumD D) ∨ wedge (K := K) f = -wedge (enumD D) := by
  have hex : ∀ i, ∃ j, enumD D j = f i := fun i => enumD_surj D _ (hD i)
  choose τ hτ using hex
  have hinj : Function.Injective τ := fun i j h => hf (by rw [← hτ, ← hτ, h])
  let σ : Equiv.Perm (Fin a) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
  have h1 : wedge (K := K) f = Equiv.Perm.sign σ • wedge (K := K) (enumD D) := by
    have h2 : (fun i => dl (K := K) (f i)) = (fun i => dl (K := K) (enumD D i)) ∘ σ := by
      funext i
      simp only [Function.comp_apply]
      rw [← hτ i]
      rfl
    unfold wedge
    rw [h2]
    exact AlternatingMap.map_perm _ _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · left; rw [h1, h, one_smul]
  · right; rw [h1, h, Units.neg_smul, one_smul]
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
