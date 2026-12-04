-- Prove2me | solution 1 for CrystallineSemistableComparison.B.cl_mem_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:04:04.327483+00:00
-- url     : https://prove2.me/submissions/930749b4-a28a-47a7-ad26-c3a5469211b6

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
theorem _root_.solution {X : Type w} [AddCommGroup X] [Module R X] (act : A →+* Module.End R X) (V : Submodule R X)
    (hV : ∀ a, ∀ v ∈ V, act a v ∈ V) {m : ℕ} (f : Fin m → A) (hf : Ideal.span (Set.range f) = ⊤) (z : X)
    (h : ∀ k, ∃ n : ℕ, act (f k ^ n) z ∈ V) : z ∈ V := by
  choose n hn using h
  let I : Ideal A :=
    { carrier := {a | act a z ∈ V}
      add_mem' := fun {a b} ha hb => by
        change act (a + b) z ∈ V
        rw [map_add, LinearMap.add_apply]; exact V.add_mem ha hb
      zero_mem' := by
        change act 0 z ∈ V
        rw [map_zero, LinearMap.zero_apply]; exact V.zero_mem
      smul_mem' := fun c a ha => by
        change act (c * a) z ∈ V
        rw [map_mul, Module.End.mul_apply]; exact hV _ _ ha }
  have hI : Ideal.span ((fun a => a ^ (∑ k, n k)) '' Set.range f) ≤ I := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    have e : f k ^ (∑ k, n k) = f k ^ (∑ k, n k - n k) * f k ^ n k := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))]
    change act (f k ^ (∑ k, n k)) z ∈ V
    rw [e, map_mul, Module.End.mul_apply]
    exact hV _ _ (hn k)
  rw [Ideal.span_pow_eq_top _ hf] at hI
  have h1 : (1 : A) ∈ I := hI Submodule.mem_top
  have h2 : act 1 z ∈ V := h1
  simpa using h2
end CrystallineSemistableComparison.B
