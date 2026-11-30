-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.Away.isLocalization_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:00:40.072243+00:00
-- url     : https://prove2.me/submissions/5d420546-bd5a-46e9-9767-3b6e34b0db46

import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMulPowEqIncl
import Theorems.hex_dd.hex_4b.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_Away_incl_injective
import Theorems.hex_45.hex_69.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_Away_exists_mul_pow_eq_incl
import Theorems.hex_89.hex_aa.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_incl_mon
import Theorems.hex_86.hex_4a.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_mon_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.Away
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.Away
theorem _root_.solution : ∀ {K : Type} [Field K] {n d : ℕ} {M M' : AddSubmonoid (Gam n d)} (h : M ≤ M') (c : Gam n d) (hc : c ∈ M), -c ∈ M' → (∀ g ∈ M', ∃ N : ℕ, g + N • c ∈ M) → letI := (incl (K := K) h).toRingHom.toAlgebra; IsLocalization.Away (mon K c hc) (Rg K M') := by
  intro K _ n d M M' h c hc hneg hg
  letI := (incl (K := K) h).toRingHom.toAlgebra
  have hal : ∀ x, algebraMap (Rg K M) (Rg K M') x = incl h x := fun _ => rfl
  have hu : IsUnit (incl h (mon K c hc)) := by
    rw [incl_mon]
    refine IsUnit.of_mul_eq_one (mon K (-c) hneg) ?_
    rw [mon_mul]
    simp only [mon, add_neg_cancel]
    rfl
  refine (isLocalization_iff _ _).2 ⟨?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
  · rintro ⟨_, N, rfl⟩
    rw [hal, map_pow]
    exact hu.pow N
  · obtain ⟨N, a, ha⟩ := exists_mul_pow_eq_incl h c hc hg z
    exact ⟨(a, ⟨mon K c hc ^ N, N, rfl⟩), ha⟩
  · rw [incl_injective h hxy]
end GlobalTheory.CompanionTheory.SurjectionOntoH4.Away
