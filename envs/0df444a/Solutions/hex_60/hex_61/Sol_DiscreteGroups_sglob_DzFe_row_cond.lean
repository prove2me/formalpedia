-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.row_cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:28:31.434401+00:00
-- url     : https://prove2.me/submissions/3ccca3d1-be63-4bf3-ab28-f0771663765c

import Mathlib
import Definitions.hex_c4.hex_9a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCut
import Definitions.hex_60.hex_79.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeSv
import Definitions.hex_07.hex_b3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeOrth
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
import Theorems.hex_47.hex_54.Thm_DiscreteGroups_sglob_DzFe_um_mul_apply_row

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
variable (ψ₀ : AddChar (ZMod g) Circle) (τ : FDRep ℂ (Gn g (m + 1)))
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution (y : Mt g (m + 1)) (N : SIdx m → ZMod g) (j : ℕ) :
    (∀ i : JIdx m j, (y * Um N) 0 i.1 = 0) ↔ ∀ i : Fin (m + 1), (i : ℕ) ≤ j → y 0 i = 0 := by
  constructor
  · intro h
    suffices H : ∀ k : ℕ, ∀ i : Fin (m + 1), (i : ℕ) = k → (i : ℕ) ≤ j → y 0 i = 0 from
      fun i hi => H _ i rfl hi
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik hij
      have hl : ∀ l, l < i → y 0 l = 0 := fun l hl => by
        have hl' : (l : ℕ) < i := hl
        exact ih l.val (by omega) l rfl (by omega)
      rw [← um_mul_apply_row y N i hl]
      exact h ⟨i, hij⟩
  · intro h i
    have hl : ∀ l, l < i.1 → y 0 l = 0 := fun l hl => by
      have hl' : (l : ℕ) < i.1 := hl
      have := i.2
      exact h l (by omega)
    rw [um_mul_apply_row y N i.1 hl]
    exact h i.1 i.2
end DiscreteGroups.sglob.DzFe
