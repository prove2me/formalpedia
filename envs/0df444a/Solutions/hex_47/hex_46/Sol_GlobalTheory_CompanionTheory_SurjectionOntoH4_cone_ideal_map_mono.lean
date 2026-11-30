-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.cone_ideal_map_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:36:23.852427+00:00
-- url     : https://prove2.me/submissions/f8f73ff1-6aa2-4116-92b3-b0b637c17587

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Theorems.hex_89.hex_aa.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_incl_mon
import Theorems.hex_86.hex_4a.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_mon_mul
import Theorems.hex_82.hex_7f.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_ratE_mem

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
theorem _root_.solution {S T : Finset (Fin d)} (h : S ⊆ T) (x : R0 K n d S) (hx : x ∈ I0 n K S) : incl (cone_mono h) x ∈ I0 n K T := by
  have hle : I0 n K S ≤ (I0 n K T).comap (incl (cone_mono h)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change incl (cone_mono h) _ ∈ I0 n K T
    rw [incl_mon]
    by_cases hT : T = ∅
    · exact Ideal.subset_span ⟨k, Or.inl hT, rfl⟩
    by_cases hkT : k ∈ T
    · exact Ideal.subset_span ⟨k, Or.inr hkT, rfl⟩
    · obtain ⟨k', hk'⟩ := Finset.nonempty_iff_ne_empty.2 hT
      have e : (oneE (Sum.inr k) : Gam n d) = oneE (Sum.inr k') + ratE k' k := by simp [ratE]
      have hm : mon K (oneE (Sum.inr k) : Gam n d) (cone_mono h (oneE_mem S _)) =
          mon K (oneE (Sum.inr k')) (oneE_mem T _) * mon K (ratE k' k) (ratE_mem hk' k) := by
        rw [mon_mul]; simp only [e]
      rw [hm]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨k', Or.inr hk', rfl⟩)
  exact hle hx
end GlobalTheory.CompanionTheory.SurjectionOntoH4
