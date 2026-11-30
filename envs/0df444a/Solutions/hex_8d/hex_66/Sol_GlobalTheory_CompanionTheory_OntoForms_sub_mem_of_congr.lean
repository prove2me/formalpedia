-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoForms.sub_mem_of_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:45:40.207954+00:00
-- url     : https://prove2.me/submissions/76cde8e6-5de2-47ad-ac21-d0454ce4ac49

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoForms
open exteriorPower
namespace GlobalTheory.CompanionTheory.OntoForms
theorem _root_.solution {R M X ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup X] [Module R X] [DecidableEq ι] (m : MultilinearMap R (fun _ : ι => M) X)
    (P : Submodule R X) (L : Submodule R M) (hP : ∀ v k, v k ∈ L → m v ∈ P) (U : Finset ι) :
    ∀ u u', (∀ k, k ∉ U → u k = u' k) → (∀ k, u k - u' k ∈ L) → m u - m u' ∈ P := by
  induction U using Finset.induction_on with
  | empty =>
    intro u u' h1 _
    have : u = u' := funext fun k => h1 k (by simp)
    simp [this]
  | insert i U hi ih =>
    intro u u' h1 h2
    have e : m u - m (Function.update u i (u' i)) = m (Function.update u i (u i - u' i)) := by
      rw [MultilinearMap.map_update_sub, Function.update_eq_self]
    have a1 : m u - m (Function.update u i (u' i)) ∈ P := by
      rw [e]; exact hP _ i (by simpa using h2 i)
    have a2 : m (Function.update u i (u' i)) - m u' ∈ P := by
      refine ih _ _ (fun k hk => ?_) (fun k => ?_)
      · by_cases hki : k = i
        · subst hki; simp
        · rw [Function.update_of_ne hki]; exact h1 k (by simp [hki, hk])
      · by_cases hki : k = i
        · subst hki; simp
        · rw [Function.update_of_ne hki]; exact h2 k
    simpa using P.add_mem a1 a2
end GlobalTheory.CompanionTheory.OntoForms
