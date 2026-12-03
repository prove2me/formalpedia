-- Prove2me | solution 1 for CrystallineSemistableComparison.B.cl_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:06:55.613009+00:00
-- url     : https://prove2.me/submissions/4f9e087e-17d4-4e81-9465-d459f7ea6b66

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
variable {R : Type} [CommRing R] {A : Type} [CommRing A]
namespace CrystallineSemistableComparison.B
theorem _root_.solution {X : Type w} [AddCommGroup X] [Module R X] (ρS : A →+* Module.End R X) {m : ℕ} (f : Fin m → A)
    (T : Finset (Fin m)) (h : ∀ k ∈ T, Function.Bijective (ρS (f k))) (n : ℕ) :
    Function.Bijective (ρS ((∏ k ∈ T, f k) ^ n)) := by
  have hm : ∀ a b, Function.Bijective (ρS a) → Function.Bijective (ρS b) → Function.Bijective (ρS (a * b)) := by
    intro a b ha hb
    have e : ⇑(ρS (a * b)) = ρS a ∘ ρS b := by
      funext x; rw [map_mul, Module.End.mul_apply]; rfl
    rw [e]; exact ha.comp hb
  have h1 : Function.Bijective (ρS 1) := by rw [map_one]; exact Function.bijective_id
  have hp : Function.Bijective (ρS (∏ k ∈ T, f k)) := by
    induction T using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact h1
    | insert a T ha ih =>
      rw [Finset.prod_insert ha]
      exact hm _ _ (h a (Finset.mem_insert_self _ _)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
  induction n with
  | zero => rw [pow_zero]; exact h1
  | succ n ih => rw [pow_succ]; exact hm _ _ ih hp
end CrystallineSemistableComparison.B
