-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.ratE_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:30:50.945148+00:00
-- url     : https://prove2.me/submissions/32dabc17-0b0e-42ce-90c3-02ab82815211

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Theorems.hex_19.hex_dd.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_tdeg_oneE_inr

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
variable (n d : ℕ)
variable {n d}
variable (K : Type) [Field K]
variable {K}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4
theorem _root_.solution {S : Finset (Fin d)} {k : Fin d} (hk : k ∈ S) (j : Fin d) : ratE k j ∈ (cone S : AddSubmonoid (Gam n d)) := by
  refine ⟨fun l => by simp [ratE, oneE], fun j' hj' => ?_, ?_⟩
  · have hne : j' ≠ k := fun h => hj' (h ▸ hk)
    simp only [ratE, oneE, Pi.sub_apply, Pi.single_apply, Sum.inr.injEq, if_neg hne, sub_zero]
    split_ifs <;> simp
  · have h1 := tdeg_add (ratE k j : Gam n d) (oneE (Sum.inr k))
    have h2 : (ratE k j : Gam n d) + oneE (Sum.inr k) = oneE (Sum.inr j) := by simp [ratE]
    rw [h2, tdeg_oneE_inr, tdeg_oneE_inr] at h1
    linarith
end GlobalTheory.CompanionTheory.SurjectionOntoH4
