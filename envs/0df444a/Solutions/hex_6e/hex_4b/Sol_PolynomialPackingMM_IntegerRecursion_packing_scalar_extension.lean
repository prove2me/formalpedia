-- Prove2me | solution 1 for PolynomialPackingMM.IntegerRecursion.packing_scalar_extension
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:45:29.303262+00:00
-- url     : https://prove2.me/submissions/84e4c2e8-a291-4828-bf11-ba9f291f315a

import Definitions.hex_bf.hex_92.Def_PolynomialPackingMM_IntegerRecursion_Packing

open PolynomialPackingMM.IntegerRecursion
open scoped BigOperators

namespace P2M_6e4baee1

lemma rl_mul (a b : ℚ) : rationalLaurent a * rationalLaurent b = rationalLaurent (a * b) := by
  unfold rationalLaurent
  rw [AddMonoidAlgebra.single_mul_single, add_zero]

lemma rl_add (a b : ℚ) : rationalLaurent a + rationalLaurent b = rationalLaurent (a + b) := by
  unfold rationalLaurent
  rw [AddMonoidAlgebra.single_add]

lemma rl_zero : rationalLaurent 0 = 0 := by
  unfold rationalLaurent; exact AddMonoidAlgebra.single_zero _

lemma rl_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    rationalLaurent (∑ i ∈ s, f i) = ∑ i ∈ s, rationalLaurent (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rl_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← rl_add, ih]

lemma rl_coeff_zero (a : ℚ) : (rationalLaurent a).coeff 0 = a := by
  simp [rationalLaurent]

lemma rl_injective : Function.Injective rationalLaurent := by
  intro a b h
  have := congrArg (fun x : Laurent => x.coeff 0) h
  simpa [rl_coeff_zero] using this

lemma rl_of_rational {x : Laurent} (hx : IsRationalLaurent x) :
    rationalLaurent (x.coeff 0) = x := by
  ext k
  by_cases hk : k = 0
  · subst hk; simp [rationalLaurent]
  · rw [hx k hk]; simp [rationalLaurent, hk]

lemma sum_comm22 {X Y A B M : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [AddCommMonoid M] (g : X → Y → A → B → M) :
    ∑ x, ∑ y, ∑ a, ∑ b, g x y a b = ∑ a, ∑ b, ∑ x, ∑ y, g x y a b := by
  calc ∑ x, ∑ y, ∑ a, ∑ b, g x y a b = ∑ x, ∑ a, ∑ b, ∑ y, g x y a b := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ a, ∑ b, ∑ x, ∑ y, g x y a b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)

lemma sum_comm3 {X Y Z M : Type*} [AddCommMonoid M] (s : Finset X) (t : Finset Y)
    (u : Finset Z) (f : X → Y → Z → M) :
    ∑ x ∈ s, ∑ y ∈ t, ∑ z ∈ u, f x y z = ∑ z ∈ u, ∑ x ∈ s, ∑ y ∈ t, f x y z := by
  calc ∑ x ∈ s, ∑ y ∈ t, ∑ z ∈ u, f x y z = ∑ x ∈ s, ∑ z ∈ u, ∑ y ∈ t, f x y z :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ z ∈ u, ∑ x ∈ s, ∑ y ∈ t, f x y z := Finset.sum_comm

end P2M_6e4baee1

open P2M_6e4baee1

theorem solution :
  (∀ (T S : Tasks) (D : PackingData T S), D.Valid .exact →
    ∀ (F : Type) [Field F] [CharZero F]
      (A : LeftIndex T → F) (B : RightIndex T → F),
      (fun o => ∑ c : OutputIndex S, ((D.decode o c).coeff 0 : F) *
        selectedEvaluation S
          (fun x => ∑ a, ((D.left x a).coeff 0 : F) * A a)
          (fun y => ∑ b, ((D.right y b).coeff 0 : F) * B b) c) =
        selectedEvaluation T A B) ∧
  (∀ (T S : Tasks) (D : SLPackingData T S), D.Valid .exact →
    ∀ (F : Type) [Field F] [CharZero F]
      (A : Key → F) (B : RightIndex T → F),
      (fun o => ∑ c : OutputIndex S, ((D.decode o c).coeff 0 : F) *
        selectedEvaluation S (fun x => A x.2.val)
          (fun y => ∑ b, ((D.right y b).coeff 0 : F) * B b) c) =
        selectedEvaluation T (fun a => A a.2.val) B) ∧
  (∀ (T : Tasks) (r : ℕ) (D : BilinearData T r), D.Valid .exact →
    ∀ (F : Type) [Field F] [CharZero F]
      (A : LeftIndex T → F) (B : RightIndex T → F),
      (fun o => ∑ ν : Fin r,
        (∑ a, ((D.left ν a).coeff 0 : F) * A a) *
        (∑ b, ((D.right ν b).coeff 0 : F) * B b) * ((D.weight o ν).coeff 0 : F)) =
        selectedEvaluation T A B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T S D hV F _ _ A B
    obtain ⟨hl, hr, hd, hc⟩ := hV
    have key : ∀ o a b, ∑ c, ∑ x, ∑ y, (D.decode o c).coeff 0 * targetCoefficient S c x y *
        (D.left x a).coeff 0 * (D.right y b).coeff 0 = targetCoefficient T o a b := by
      intro o a b
      apply rl_injective
      rw [← hc o a b, PackingData.coefficient]
      simp only [rl_sum, ← rl_mul, rl_of_rational (hl _ _), rl_of_rational (hr _ _),
        rl_of_rational (hd _ _)]
    funext o
    simp only [selectedEvaluation]
    rw [show (∑ a, ∑ b, (targetCoefficient T o a b : F) * A a * B b) = ∑ a, ∑ b, ∑ c, ∑ x, ∑ y,
        ((D.decode o c).coeff 0 : F) * (targetCoefficient S c x y : F) *
        ((D.left x a).coeff 0 : F) * ((D.right y b).coeff 0 : F) * A a * B b from ?_]
    · calc _ = ∑ c, ∑ a, ∑ b, ∑ x, ∑ y, ((D.decode o c).coeff 0 : F) *
            (targetCoefficient S c x y : F) * ((D.left x a).coeff 0 : F) *
            ((D.right y b).coeff 0 : F) * A a * B b := by
            refine Finset.sum_congr rfl (fun c _ => ?_)
            rw [← sum_comm22, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            ring
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [← key o a b]
      push_cast
      simp only [Finset.sum_mul]
  · intro T S D hV F _ _ A B
    obtain ⟨_, hr, hd, hc⟩ := hV
    have key : ∀ o (κ : Key) b, ∑ c, ∑ y, (D.decode o c).coeff 0 * sameLeftTarget S c κ y *
        (D.right y b).coeff 0 = sameLeftTarget T o κ b := by
      intro o κ b
      apply rl_injective
      rw [← hc o κ b, SLPackingData.coefficient]
      simp only [rl_sum, ← rl_mul, rl_of_rational (hr _ _), rl_of_rational (hd _ _)]
    classical
    let K : Finset Key := (Finset.univ.image (fun x : LeftIndex S => x.2.val)) ∪
      (Finset.univ.image (fun x : LeftIndex T => x.2.val))
    have hKS : ∀ x : LeftIndex S, x.2.val ∈ K := fun x =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    have hKT : ∀ x : LeftIndex T, x.2.val ∈ K := fun x =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
    have gen : ∀ (U : Tasks) (_ : ∀ x : LeftIndex U, x.2.val ∈ K) (o : OutputIndex U)
        (G : RightIndex U → F),
        ∑ a, ∑ b, (targetCoefficient U o a b : F) * A a.2.val * G b =
          ∑ κ ∈ K, ∑ b, (sameLeftTarget U o κ b : F) * A κ * G b := by
      intro U hU o G
      have e1 : ∀ a : LeftIndex U, ∑ b, (targetCoefficient U o a b : F) * A a.2.val * G b =
          ∑ κ ∈ K, if a.2.val = κ then ∑ b, (targetCoefficient U o a b : F) * A κ * G b
            else 0 := by
        intro a
        rw [Finset.sum_ite_eq, if_pos (hU a)]
      rw [Finset.sum_congr rfl (fun a _ => e1 a), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun κ _ => ?_)
      simp only [sameLeftTarget, Rat.cast_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      split_ifs <;> simp
    funext o
    simp only [selectedEvaluation]
    rw [gen T hKT o B]
    have hL : ∀ c, ∑ x, ∑ y, (targetCoefficient S c x y : F) * A x.2.val *
        (∑ b, ((D.right y b).coeff 0 : F) * B b) = ∑ κ ∈ K, ∑ y,
        (sameLeftTarget S c κ y : F) * A κ * (∑ b, ((D.right y b).coeff 0 : F) * B b) :=
      fun c => gen S hKS c _
    simp only [hL]
    calc _ = ∑ κ ∈ K, ∑ b, ∑ c, ∑ y, ((D.decode o c).coeff 0 : F) *
          (sameLeftTarget S c κ y : F) * ((D.right y b).coeff 0 : F) * A κ * B b := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun κ _ => ?_)
          rw [sum_comm3]
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl
            (fun c _ => Finset.sum_congr rfl (fun y _ => ?_)))
          ring
      _ = _ := by
          refine Finset.sum_congr rfl (fun κ _ => Finset.sum_congr rfl (fun b _ => ?_))
          rw [← key o κ b]
          push_cast
          simp only [Finset.sum_mul]
  · intro T r D hV F _ _ A B
    obtain ⟨hl, hr, hw, hc⟩ := hV
    have key : ∀ o a b, ∑ ν, (D.left ν a).coeff 0 * (D.right ν b).coeff 0 *
        (D.weight o ν).coeff 0 = targetCoefficient T o a b := by
      intro o a b
      apply rl_injective
      rw [← hc o a b, BilinearData.coefficient]
      simp only [rl_sum, ← rl_mul, rl_of_rational (hl _ _), rl_of_rational (hr _ _),
        rl_of_rational (hw _ _)]
    funext o
    simp only [selectedEvaluation]
    rw [show (∑ a, ∑ b, (targetCoefficient T o a b : F) * A a * B b) = ∑ a, ∑ b, ∑ ν,
        ((D.left ν a).coeff 0 : F) * ((D.right ν b).coeff 0 : F) *
        ((D.weight o ν).coeff 0 : F) * A a * B b from ?_]
    · calc _ = ∑ ν, ∑ a, ∑ b, ((D.left ν a).coeff 0 : F) * ((D.right ν b).coeff 0 : F) *
            ((D.weight o ν).coeff 0 : F) * A a * B b := by
            refine Finset.sum_congr rfl (fun ν _ => ?_)
            rw [Finset.sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun b _ => ?_)
            ring
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [← key o a b]
      push_cast
      simp only [Finset.sum_mul]
