-- Prove2me | solution 1 for P06PlateauTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T19:29:46.56736+00:00
-- url     : https://prove2.me/submissions/07c68a95-2893-4fa6-9971-80eaf8e9e08c

import Definitions.hex_62.hex_3d.Def_P06Plateau

namespace P06Plateau
open Module Submodule
variable {K ι κ : Type} [Field K] [Fintype ι] (a : ι → κ → RatFunc K)

private theorem finiteCut (t : ℕ) : Module.Finite K (cut a t) := by
  haveI : Module.Finite K (span K (Set.range a)) :=
    Module.Finite.span_of_finite K (Set.finite_range a)
  induction t with
  | zero => rw [cut]; infer_instance
  | succ t ih =>
    letI := ih
    rw [cut]
    infer_instance

private theorem growing : Monotone (cut a) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => rw [cut]; exact bot_le
  | succ n ih =>
    change span K (Set.range a) ⊔ (cut a n).map (shift K κ) ≤
      span K (Set.range a) ⊔ (cut a (n+1)).map (shift K κ)
    exact sup_le_sup_left (Submodule.map_mono ih) _

private theorem plus_jump (t : ℕ) : dimAt a (t+1) = dimAt a t + jump a t := by
  haveI := finiteCut a (t+1)
  have h : dimAt a t ≤ dimAt a (t+1) := Submodule.finrank_mono (growing a (Nat.le_succ _))
  exact (Nat.add_sub_of_le h).symm

private theorem difference (t : ℕ) :
    jump a t + finrank K ↥(span K (Set.range a) ⊓ (cut a t).map (shift K κ)) =
    finrank K (span K (Set.range a)) := by
  haveI := finiteCut a t
  haveI : Module.Finite K (span K (Set.range a)) :=
    Module.Finite.span_of_finite K (Set.finite_range a)
  have inj : Function.Injective (shift K κ) :=
    smul_right_injective (κ → RatFunc K) (RatFunc.X_ne_zero (K := K))
  have e := (Submodule.equivMapOfInjective (shift K κ) inj (cut a t)).finrank_eq
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (span K (Set.range a)) ((cut a t).map (shift K κ))
  rw [← e] at h
  change dimAt a (t+1) + _ = _ + dimAt a t at h
  rw [plus_jump] at h
  omega

private theorem declining : Antitone (jump a) := by
  intro s t hst
  haveI : Module.Finite K (span K (Set.range a)) :=
    Module.Finite.span_of_finite K (Set.finite_range a)
  have inc : span K (Set.range a) ⊓ (cut a s).map (shift K κ) ≤
      span K (Set.range a) ⊓ (cut a t).map (shift K κ) :=
    inf_le_inf le_rfl (Submodule.map_mono (growing a hst))
  have h := Submodule.finrank_mono inc
  have h₁ := difference a s
  have h₂ := difference a t
  omega

private theorem free_powers (K : Type) [Field K] :
    LinearIndependent K (fun n : ℕ => (RatFunc.X : RatFunc K)^n) := by
  let e := Polynomial.aeval (R := K) (RatFunc.X : RatFunc K)
  have he : Function.Injective e := transcendental_iff_injective.mp RatFunc.transcendental_X
  have h := (Polynomial.basisMonomials K).linearIndependent.map' e.toLinearMap
    (LinearMap.ker_eq_bot.mpr he)
  simpa only [Polynomial.coe_basisMonomials, Function.comp_def, AlgHom.toLinearMap_apply,
    Polynomial.monomial_one_right_eq_X_pow, map_pow, e, Polynomial.aeval_X] using h

private theorem free_grid {J : Type} [Fintype J] {v : J → κ → RatFunc K}
    (h : LinearIndependent (RatFunc K) v) (n : ℕ) :
    LinearIndependent K (fun z : J × Fin n => (RatFunc.X : RatFunc K)^z.2.val • v z.1) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc z
  have hsum : ∑ j, (∑ i : Fin n, c (j,i) • (RatFunc.X : RatFunc K)^i.val) • v j = 0 := by
    rw [Fintype.sum_prod_type] at hc
    simp only [Finset.sum_smul, smul_assoc]
    exact hc
  have hz := Fintype.linearIndependent_iff.mp h _ hsum z.1
  have hp := (free_powers K).comp (fun i : Fin n => i.val) Fin.val_injective
  exact Fintype.linearIndependent_iff.mp hp (fun i => c (z.1,i)) hz z.2

private theorem shifted_mem (i : ι) {n j : ℕ} (hj : j < n) :
    (RatFunc.X : RatFunc K)^j • a i ∈ cut a n := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero, one_smul]
    apply growing a (show 1 ≤ n by omega)
    rw [cut]
    exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i))
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [cut, pow_succ', mul_smul]
      exact Submodule.mem_sup_right ⟨_, ih (Nat.lt_of_succ_lt_succ hj), rfl⟩

private theorem size_floor (n : ℕ) : fieldRank a * n ≤ dimAt a n := by
  classical
  obtain ⟨J,f,hf,hspan,hli⟩ := exists_linearIndependent' (RatFunc K) a
  letI : Fintype J := Fintype.ofInjective f hf
  let w (z : J × Fin n) := (RatFunc.X : RatFunc K)^z.2.val • a (f z.1)
  have hli' : LinearIndependent K w := free_grid hli n
  have hs : span K (Set.range w) ≤ cut a n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact shifted_mem a _ z.2.isLt
  haveI := finiteCut a n
  have hl := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hli', Fintype.card_prod, Fintype.card_fin] at hl
  unfold fieldRank
  rw [← hspan, finrank_span_eq_card hli]
  exact hl

private theorem floor_jump (t : ℕ) : fieldRank a ≤ jump a t := by
  have htail (n : ℕ) : dimAt a (t+n) ≤ dimAt a t + n * jump a t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc, plus_jump, Nat.succ_mul, ← Nat.add_assoc]
      exact Nat.add_le_add ih (declining a (Nat.le_add_right t n))
  by_contra! bad
  let n := dimAt a t + 1
  have h₁ := (size_floor a (t+n)).trans (htail n)
  have h₂ := Nat.mul_le_mul_right n (show jump a t + 1 ≤ fieldRank a from bad)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (jump a t) n] at h₂
  rw [Nat.mul_add] at h₁
  omega
end P06Plateau

open P06Plateau
theorem solution : ∀ {K ι κ : Type} [Field K] [Fintype ι] (a : ι → κ → RatFunc K),
    Antitone (P06Plateau.jump a) ∧
    (∀ t, P06Plateau.fieldRank a ≤ P06Plateau.jump a t) ∧
    ∀ t, P06Plateau.jump a t = P06Plateau.fieldRank a →
      ∀ u, t ≤ u → P06Plateau.jump a u = P06Plateau.fieldRank a ∧
        P06Plateau.dimAt a u = P06Plateau.dimAt a t + (u - t) * P06Plateau.fieldRank a := by
  intro K ι κ _ _ a
  refine ⟨declining a, floor_jump a, ?_⟩
  intro t ht
  have level (u : ℕ) (hu : t ≤ u) : jump a u = fieldRank a :=
    le_antisymm ((declining a hu).trans_eq ht) (floor_jump a u)
  intro u hu
  refine ⟨level u hu, ?_⟩
  induction u, hu using Nat.le_induction with
  | base => simp
  | succ u hu ih =>
    rw [plus_jump,level u hu,ih,show u + 1 - t = u - t + 1 by omega, Nat.succ_mul,Nat.add_assoc]
