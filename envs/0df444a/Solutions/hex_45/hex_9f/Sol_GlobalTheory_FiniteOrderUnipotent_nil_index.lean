-- Prove2me | solution 1 for GlobalTheory.FiniteOrderUnipotent.nil_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:42:09.560863+00:00
-- url     : https://prove2.me/submissions/7ebe9150-9db0-4821-a03b-4dfa22d25b90

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId
import Theorems.hex_c2.hex_04.Thm_GlobalTheory_FiniteOrderUnipotent_end_mul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FiniteOrderUnipotent
open Finset
variable {A : Type} [AddCommGroup A]
namespace GlobalTheory.FiniteOrderUnipotent
theorem _root_.solution {g r : ℕ} (hg : g.Prime) (T : Finset A) (hT : T.card ≤ g ^ r)
    (hTA : ∀ x : A, g • x = 0 → x ∈ T) (N : AddMonoid.End A) (m : ℕ)
    (hm : ∀ x : A, g • x = 0 → (N ^ m) x = 0) : ∀ x : A, g • x = 0 → (N ^ r) x = 0 := by
  haveI := Fact.mk hg
  let S : AddSubgroup A :=
    { carrier := {x | g • x = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [smul_add, ha, hb, add_zero]
      zero_mem' := smul_zero _
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        rw [smul_neg, ha, neg_zero] }
  have hS : ∀ x : A, x ∈ S ↔ g • x = 0 := fun x => Iff.rfl
  obtain ⟨_⟩ : Nonempty (Module (ZMod g) S) := ⟨AddCommGroup.zmodModule (fun x => Subtype.ext (by
    simpa using (hS x.1).mp x.2))⟩
  haveI : Finite S := Finite.of_injective (fun x : S => (⟨x.1, hTA x.1 ((hS x.1).mp x.2)⟩ : T))
    (by intro a b h; apply Subtype.ext; simpa using congrArg Subtype.val h)
  haveI : Module.Finite (ZMod g) S := Module.Finite.of_finite
  have hcard : Nat.card S ≤ g ^ r := by
    have := Nat.card_le_card_of_injective (fun x : S => (⟨x.1, hTA x.1 ((hS x.1).mp x.2)⟩ : T))
      (by intro a b h; apply Subtype.ext; simpa using congrArg Subtype.val h)
    rw [Nat.card_eq_fintype_card (α := T), Fintype.card_coe] at this
    exact this.trans hT
  have hc2 : Nat.card S = g ^ Module.finrank (ZMod g) S := by
    have := @Module.natCard_eq_pow_finrank (ZMod g) S _ _ _ _
    rw [this, Nat.card_zmod]
  rw [hc2] at hcard
  have hle : Module.finrank (ZMod g) S ≤ r := (Nat.pow_le_pow_iff_right hg.one_lt).mp hcard
  let f : S →+ S :=
    { toFun := fun x => ⟨N x.1, by
        rw [hS, ← map_nsmul, (hS x.1).mp x.2, map_zero]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  let fl : S →ₗ[ZMod g] S := f.toZModLinearMap g
  have hpow : ∀ (i : ℕ) (x : S), ((fl ^ i) x : A) = (N ^ i) x.1 := by
    intro i
    induction i with
    | zero => intro x; rfl
    | succ i ih =>
      intro x
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, end_mul_apply]
      rfl
  have hnil : IsNilpotent fl := ⟨m, LinearMap.ext fun x => Subtype.ext (by
    rw [hpow]; exact hm _ ((hS x.1).mp x.2))⟩
  have hfin : fl ^ Module.finrank (ZMod g) S = 0 := by
    have h := LinearMap.aeval_self_charpoly fl
    rw [hnil.charpoly_eq_X_pow_finrank, Polynomial.aeval_X_pow] at h
    exact h
  have hr : fl ^ r = 0 := pow_eq_zero_of_le hle hfin
  intro x hx
  have := hpow r ⟨x, (hS x).mpr hx⟩
  rw [hr] at this
  exact this.symm
end GlobalTheory.FiniteOrderUnipotent
