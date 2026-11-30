-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoForms.mem_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:45:44.250131+00:00
-- url     : https://prove2.me/submissions/c2e76f06-b77a-412b-928f-7a929f4a16a0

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
theorem _root_.solution {R M X ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup X]
    [Module R X] [DecidableEq ι] (m : MultilinearMap R (fun _ : ι => M) X) (P : Submodule R X)
    (S : ι → Set M) (U : Finset ι) (hS : ∀ i ∈ U, Submodule.span R (S i) = ⊤)
    (h : ∀ v, (∀ j, v j ∈ S j) → m v ∈ P) :
    ∀ v, (∀ j, j ∉ U → v j ∈ S j) → m v ∈ P := by
  induction U using Finset.induction_on with
  | empty => intro v hv; exact h v fun j => hv j (by simp)
  | insert i U hi ih =>
    intro v hv
    have ih' := ih (fun j hj => hS j (Finset.mem_insert_of_mem hj))
    have hle : Submodule.span R (S i) ≤ P.comap (m.toLinearMap v i) := by
      rw [Submodule.span_le]
      intro x hx
      refine ih' _ fun j hj => ?_
      by_cases hji : j = i
      · subst hji; simpa using hx
      · rw [Function.update_of_ne hji]; exact hv j (by simp [hji, hj])
    have h3 : v i ∈ P.comap (m.toLinearMap v i) :=
      hle (by rw [hS i (Finset.mem_insert_self _ _)]; trivial)
    simpa using h3
end GlobalTheory.CompanionTheory.OntoForms
