-- Prove2me | solution 1 for MoserTardos.pProb_forall_of_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:08:44.580063+00:00
-- url     : https://prove2.me/submissions/30b638e0-6f87-420d-ba0f-8c4bda062088

module
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
public import Theorems.hex_7c.hex_fb.Thm_MoserTardos_pE_mul_of_split
public import Theorems.hex_8a.hex_1a.Thm_MoserTardos_Pseudorandom_pE_const
public import Theorems.hex_c0.hex_be.Thm_MoserTardos_Pseudorandom_pProb_eq_pE


set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
variable {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] {Q : κ → α → ℝ}
open Classical
namespace MoserTardos
theorem _root_.solution (hQ : IsPMF Q) {V : Type*} (S : Finset V) (C : V → Finset κ)
    (hC : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → Disjoint (C v) (C w)) (A : V → (κ → α) → Prop)
    (hA : ∀ v T T', (∀ k ∈ C v, T k = T' k) → (A v T ↔ A v T')) :
    pProb Q (fun T => ∀ v ∈ S, A v T) = ∏ v ∈ S, pProb Q (A v) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, _root_.Pseudorandom.pProb_eq_pE _ (fun _ => 1) (fun _ _ => rfl) (fun _ h => absurd (by simp) h),
      _root_.Pseudorandom.pE_const hQ]
  | insert a S ha ih =>
    rw [prod_insert ha, ← ih fun v hv w hw => hC v (mem_insert_of_mem hv) w (mem_insert_of_mem hw)]
    have hsplit := pE_mul_of_split hQ (· ∈ C a) (fun T => if A a T then (1 : ℝ) else 0)
      (fun T => if ∀ v ∈ S, A v T then (1 : ℝ) else 0)
      (fun T T' h => by simp only [hA a T T' h])
      (fun T T' h => by
        have : (∀ v ∈ S, A v T) ↔ (∀ v ∈ S, A v T') := forall₂_congr fun v hv =>
          hA v T T' fun k hk => h k fun hka =>
            disjoint_left.1 (hC a (mem_insert_self a S) v (mem_insert_of_mem hv)
              (fun hav => ha (hav ▸ hv))) hka hk
        simp only [this])
    rw [_root_.Pseudorandom.pProb_eq_pE _ (fun T => (if A a T then (1 : ℝ) else 0) *
        (if ∀ v ∈ S, A v T then (1 : ℝ) else 0)), hsplit,
      ← _root_.Pseudorandom.pProb_eq_pE (A a) _ (fun T h => if_pos h) (fun T h => if_neg h),
      ← _root_.Pseudorandom.pProb_eq_pE (fun T => ∀ v ∈ S, A v T) _ (fun T h => if_pos h) (fun T h => if_neg h)]
    · intro T h
      rw [if_pos (h a (mem_insert_self a S)), if_pos fun v hv => h v (mem_insert_of_mem hv),
        mul_one]
    · intro T h
      by_cases h1 : A a T
      · rw [if_pos h1, one_mul, if_neg]
        intro h2
        exact h fun v hv => (mem_insert.1 hv).elim (fun e => e ▸ h1) (h2 v)
      · rw [if_neg h1, zero_mul]
end MoserTardos
