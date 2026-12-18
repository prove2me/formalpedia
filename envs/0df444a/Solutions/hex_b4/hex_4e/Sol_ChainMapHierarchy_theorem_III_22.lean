-- Prove2me | solution 1 for ChainMapHierarchy.theorem_III_22
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:46:17.96613+00:00
-- url     : https://prove2.me/submissions/7753eb90-1de9-4856-9cc8-12c53b94f10e

import Mathlib
import Definitions.hex_86.hex_b8.Def_ChainMapHierarchy_ChainGates

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open BasedComplex

namespace CM22

lemma ihom_bd_apply' (X Y : F2Complex) (x : X.ι) (y : Y.ι) (p : X.ι × Y.ι) :
    (ihom X Y).bd ((x, y) : X.ι × Y.ι) p =
      (if x = p.1 then Y.bd y p.2 else 0) + (if y = p.2 then X.bd p.1 x else 0) := by
  obtain ⟨p1, p2⟩ := p
  simp only [ihom, homBd, elemMap, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  · by_cases hx : x = p1
    · rw [if_pos hx, Finset.sum_eq_single p2]
      · simp [hx]
      · intro m _ hm
        simp [hm]
      · simp
    · rw [if_neg hx]
      exact Finset.sum_eq_zero (fun m _ => by simp [hx])
  · by_cases hy : y = p2
    · rw [if_pos hy, Finset.sum_eq_single p1]
      · simp [hy]
      · intro m _ hm
        simp [hm]
      · simp
    · rw [if_neg hy]
      exact Finset.sum_eq_zero (fun m _ => by simp [hy])


/-! ### Product cochains on the iterated chain map complex -/

/-- The product `x ↦ ∏_j a_j(x_j)` of cochains of the legs. -/
def prodT (n : ℕ) (C : Fin (n + 1) → F2Complex) (a : ∀ j, (C j).ι → ZMod 2) :
    (iterHom n C).ι → ZMod 2 :=
  fun x => ∏ j, a j (tupleOf n C x j)

lemma tupleOf_last (n : ℕ) (C : Fin (n + 2) → F2Complex) (x : (iterHom (n + 1) C).ι) :
    tupleOf (n + 1) C x (Fin.last (n + 1)) = x.1 := by
  rw [tupleOf.eq_2]
  exact Fin.lastCases_last (motive := fun j => (C j).ι)

lemma tupleOf_castSucc (n : ℕ) (C : Fin (n + 2) → F2Complex) (x : (iterHom (n + 1) C).ι)
    (i : Fin (n + 1)) :
    tupleOf (n + 1) C x i.castSucc = tupleOf n (fun j => C j.castSucc) x.2 i := by
  rw [tupleOf.eq_2]
  exact Fin.lastCases_castSucc (motive := fun j => (C j).ι) i

lemma tupleOf_zero (C : Fin 1 → F2Complex) (x : (iterHom 0 C).ι) : tupleOf 0 C x 0 = x := rfl

lemma prodT_zero (C : Fin 1 → F2Complex) (a : ∀ j, (C j).ι → ZMod 2) (x : (iterHom 0 C).ι) :
    prodT 0 C a x = a 0 x := by
  show ∏ j : Fin 1, a j (tupleOf 0 C x j) = a 0 x
  rw [Fin.prod_univ_one]
  rfl

lemma prodT_succ (n : ℕ) (C : Fin (n + 2) → F2Complex) (a : ∀ j, (C j).ι → ZMod 2)
    (x : (iterHom (n + 1) C).ι) :
    prodT (n + 1) C a x =
      prodT n (fun j => C j.castSucc) (fun i => a i.castSucc) x.2 * a (Fin.last (n + 1)) x.1 := by
  simp only [prodT]
  rw [Fin.prod_univ_castSucc]
  simp only [tupleOf_castSucc, tupleOf_last]

lemma update_cs {n : ℕ} {β : Fin (n + 2) → Type} (a : ∀ j, β j) (i : Fin (n + 1))
    (v : β i.castSucc) :
    (fun k : Fin (n + 1) => Function.update a i.castSucc v k.castSucc) =
      Function.update (fun k : Fin (n + 1) => a k.castSucc) i v := by
  funext k
  by_cases h : k = i
  · subst h
    simp
  · rw [Function.update_of_ne (fun h' => h (Fin.castSucc_injective _ h')), Function.update_of_ne h]

lemma update_cs_last {n : ℕ} {β : Fin (n + 2) → Type} (a : ∀ j, β j) (i : Fin (n + 1))
    (v : β i.castSucc) : Function.update a i.castSucc v (Fin.last (n + 1)) = a (Fin.last (n + 1)) :=
  Function.update_of_ne (Fin.castSucc_ne_last i).symm _ _

lemma update_last_cs {n : ℕ} {β : Fin (n + 2) → Type} (a : ∀ j, β j) (v : β (Fin.last (n + 1))) :
    (fun k : Fin (n + 1) => Function.update a (Fin.last (n + 1)) v k.castSucc) =
      fun k : Fin (n + 1) => a k.castSucc := by
  funext k
  exact Function.update_of_ne (Fin.castSucc_ne_last k) _ _

lemma sum_iterHom_succ (n : ℕ) (C : Fin (n + 2) → F2Complex)
    (g : (iterHom (n + 1) C).ι → ZMod 2) :
    ∑ p : (iterHom (n + 1) C).ι, g p =
      ∑ x : (C (Fin.last (n + 1))).dual.ι, ∑ y : (iterHom n fun j => C j.castSucc).ι,
        g ((x, y) : (iterHom (n + 1) C).ι) :=
  Fintype.sum_prod_type g

/-- Matrix entries as a plain function. -/
def bdE (X : F2Complex) (a b : X.ι) : ZMod 2 := X.bd a b

lemma iterHom_bdE_succ (n : ℕ) (C : Fin (n + 2) → F2Complex) (x : (C (Fin.last (n + 1))).dual.ι)
    (y : (iterHom n fun j => C j.castSucc).ι) (p : (iterHom (n + 1) C).ι) :
    bdE (iterHom (n + 1) C) ((x, y) : (iterHom (n + 1) C).ι) p =
      (if x = p.1 then bdE (iterHom n fun j => C j.castSucc) y p.2 else 0) +
        (if y = p.2 then bdE (C (Fin.last (n + 1))) x p.1 else 0) :=
  ihom_bd_apply' (C (Fin.last (n + 1))).dual (iterHom n fun j => C j.castSucc) x y p

lemma iterHom_bdE_succ' (n : ℕ) (C : Fin (n + 2) → F2Complex) (p q : (iterHom (n + 1) C).ι) :
    bdE (iterHom (n + 1) C) p q =
      (if p.1 = q.1 then bdE (iterHom n fun j => C j.castSucc) p.2 q.2 else 0) +
        (if p.2 = q.2 then bdE (C (Fin.last (n + 1))) p.1 q.1 else 0) :=
  ihom_bd_apply' (C (Fin.last (n + 1))).dual (iterHom n fun j => C j.castSucc) p.1 p.2 q

lemma iterHom_bd_succ (n : ℕ) (C : Fin (n + 2) → F2Complex) (x : (C (Fin.last (n + 1))).dual.ι)
    (y : (iterHom n fun j => C j.castSucc).ι) (p : (iterHom (n + 1) C).ι) :
    (iterHom (n + 1) C).bd ((x, y) : (iterHom (n + 1) C).ι) p =
      (if x = p.1 then (iterHom n fun j => C j.castSucc).bd y p.2 else 0) +
        (if y = p.2 then (C (Fin.last (n + 1))).bd x p.1 else 0) :=
  ihom_bd_apply' (C (Fin.last (n + 1))).dual (iterHom n fun j => C j.castSucc) x y p

/-- The Leibniz rule for product cochains: `d(⊗ a_j) = Σ_j ⊗(…, d a_j, …)`. -/
lemma cobd_prodT : ∀ (n : ℕ) (C : Fin (n + 1) → F2Complex) (a : ∀ j, (C j).ι → ZMod 2),
    (iterHom n C).cobdMap (prodT n C a) =
      ∑ j, prodT n C (Function.update a j ((C j).cobdMap (a j))) := by
  intro n
  induction n with
  | zero =>
    intro C a
    funext x
    rw [Fin.sum_univ_one, prodT_zero, Function.update_self]
    have h0 : prodT 0 C a = a 0 := funext (prodT_zero C a)
    rw [h0]
    rfl
  | succ n ih =>
    intro C a
    funext q
    have hih : ∑ y, bdE (iterHom n fun j => C j.castSucc) y q.2 *
          prodT n (fun j => C j.castSucc) (fun i => a i.castSucc) y =
        ∑ i, prodT n (fun j => C j.castSucc)
          (Function.update (fun i => a i.castSucc) i ((C i.castSucc).cobdMap (a i.castSucc))) q.2 := by
      rw [← Finset.sum_apply]
      exact congrFun (ih (fun j => C j.castSucc) (fun i => a i.castSucc)) q.2
    have hlast : ((C (Fin.last (n + 1))).cobdMap (a (Fin.last (n + 1)))) q.1 =
        ∑ x : (C (Fin.last (n + 1))).dual.ι, bdE (C (Fin.last (n + 1))) x q.1 *
          a (Fin.last (n + 1)) x := rfl
    have hL : (iterHom (n + 1) C).cobdMap (prodT (n + 1) C a) q =
        ∑ x : (C (Fin.last (n + 1))).dual.ι, ∑ y : (iterHom n fun j => C j.castSucc).ι,
          ((if x = q.1 then bdE (iterHom n fun j => C j.castSucc) y q.2 else 0) +
            (if y = q.2 then bdE (C (Fin.last (n + 1))) x q.1 else 0)) *
            (prodT n (fun j => C j.castSucc) (fun i => a i.castSucc) y * a (Fin.last (n + 1)) x) := by
      have h1 : (iterHom (n + 1) C).cobdMap (prodT (n + 1) C a) q =
          ∑ p : (iterHom (n + 1) C).ι,
            ((if p.1 = q.1 then bdE (iterHom n fun j => C j.castSucc) p.2 q.2 else 0) +
              (if p.2 = q.2 then bdE (C (Fin.last (n + 1))) p.1 q.1 else 0)) *
              (prodT n (fun j => C j.castSucc) (fun i => a i.castSucc) p.2 *
                a (Fin.last (n + 1)) p.1) := by
        show ∑ p : (iterHom (n + 1) C).ι, bdE (iterHom (n + 1) C) p q * prodT (n + 1) C a p = _
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [iterHom_bdE_succ', prodT_succ]
      rw [h1]
      exact Fintype.sum_prod_type _
    have hR : (∑ j, prodT (n + 1) C (Function.update a j ((C j).cobdMap (a j)))) q =
        (∑ i, prodT n (fun j => C j.castSucc)
          (Function.update (fun i => a i.castSucc) i ((C i.castSucc).cobdMap (a i.castSucc))) q.2) *
            a (Fin.last (n + 1)) q.1 +
        prodT n (fun j => C j.castSucc) (fun i => a i.castSucc) q.2 *
          ((C (Fin.last (n + 1))).cobdMap (a (Fin.last (n + 1)))) q.1 := by
      rw [Finset.sum_apply, Fin.sum_univ_castSucc]
      simp only [prodT_succ, update_cs, update_cs_last, update_last_cs, Function.update_self,
        Finset.sum_mul]
    rw [hL, hR, hlast]
    generalize q.1 = x' at hih ⊢
    generalize q.2 = y' at hih ⊢
    simp only [← hih, add_mul, Finset.sum_add_distrib]
    have e1 : ∑ x : (C (Fin.last (n + 1))).dual.ι, ∑ y : (iterHom n fun j => C j.castSucc).ι,
        (if x = x' then bdE (iterHom n fun j => C j.castSucc) y y' else 0) *
          (prodT n (fun j => C j.castSucc) (fun i => a i.castSucc) y * a (Fin.last (n + 1)) x) =
        (∑ y, bdE (iterHom n fun j => C j.castSucc) y y' *
          prodT n (fun j => C j.castSucc) (fun i => a i.castSucc) y) * a (Fin.last (n + 1)) x' := by
      refine (Finset.sum_eq_single x' (fun b _ hb => Finset.sum_eq_zero (fun y _ => ?_))
        (fun h => absurd (Finset.mem_univ x') h)).trans ?_
      · simp only [if_neg hb, zero_mul]
      · simp only [if_pos, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        ring
    have e2 : ∑ x : (C (Fin.last (n + 1))).dual.ι, ∑ y : (iterHom n fun j => C j.castSucc).ι,
        (if y = y' then bdE (C (Fin.last (n + 1))) x x' else 0) *
          (prodT n (fun j => C j.castSucc) (fun i => a i.castSucc) y * a (Fin.last (n + 1)) x) =
        prodT n (fun j => C j.castSucc) (fun i => a i.castSucc) y' *
          ∑ x : (C (Fin.last (n + 1))).dual.ι, bdE (C (Fin.last (n + 1))) x x' *
            a (Fin.last (n + 1)) x := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      refine (Finset.sum_eq_single y' (fun b _ hb => ?_)
        (fun h => absurd (Finset.mem_univ y') h)).trans ?_
      · simp only [if_neg hb, zero_mul]
      · simp only [if_pos]
        ring
    rw [e1, e2]


/-- The Leibniz rule for product chains: `∂(⊗ c_j) = Σ_j ⊗(…, ∂ c_j, …)`. -/
lemma bd_prodT : ∀ (n : ℕ) (C : Fin (n + 1) → F2Complex) (a : ∀ j, (C j).ι → ZMod 2),
    (iterHom n C).bdMap (prodT n C a) =
      ∑ j, prodT n C (Function.update a j ((C j).bdMap (a j))) := by
  intro n
  induction n with
  | zero =>
    intro C a
    funext x
    rw [Fin.sum_univ_one, prodT_zero, Function.update_self]
    have h0 : prodT 0 C a = a 0 := funext (prodT_zero C a)
    rw [h0]
    rfl
  | succ n ih =>
    intro C a
    funext q
    have hih : ∑ y, bdE (iterHom n fun j => C j.castSucc) q.2 y *
          prodT n (fun j => C j.castSucc) (fun i => a i.castSucc) y =
        ∑ i, prodT n (fun j => C j.castSucc)
          (Function.update (fun i => a i.castSucc) i ((C i.castSucc).bdMap (a i.castSucc))) q.2 := by
      rw [← Finset.sum_apply]
      exact congrFun (ih (fun j => C j.castSucc) (fun i => a i.castSucc)) q.2
    have hlast : ((C (Fin.last (n + 1))).bdMap (a (Fin.last (n + 1)))) q.1 =
        ∑ x : (C (Fin.last (n + 1))).dual.ι, bdE (C (Fin.last (n + 1))) q.1 x *
          a (Fin.last (n + 1)) x := rfl
    have hL : (iterHom (n + 1) C).bdMap (prodT (n + 1) C a) q =
        ∑ x : (C (Fin.last (n + 1))).dual.ι, ∑ y : (iterHom n fun j => C j.castSucc).ι,
          ((if q.1 = x then bdE (iterHom n fun j => C j.castSucc) q.2 y else 0) +
            (if q.2 = y then bdE (C (Fin.last (n + 1))) q.1 x else 0)) *
            (prodT n (fun j => C j.castSucc) (fun i => a i.castSucc) y * a (Fin.last (n + 1)) x) := by
      have h1 : (iterHom (n + 1) C).bdMap (prodT (n + 1) C a) q =
          ∑ p : (iterHom (n + 1) C).ι,
            ((if q.1 = p.1 then bdE (iterHom n fun j => C j.castSucc) q.2 p.2 else 0) +
              (if q.2 = p.2 then bdE (C (Fin.last (n + 1))) q.1 p.1 else 0)) *
              (prodT n (fun j => C j.castSucc) (fun i => a i.castSucc) p.2 *
                a (Fin.last (n + 1)) p.1) := by
        show ∑ p : (iterHom (n + 1) C).ι, bdE (iterHom (n + 1) C) q p * prodT (n + 1) C a p = _
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [iterHom_bdE_succ', prodT_succ]
      rw [h1]
      exact Fintype.sum_prod_type _
    have hR : (∑ j, prodT (n + 1) C (Function.update a j ((C j).bdMap (a j)))) q =
        (∑ i, prodT n (fun j => C j.castSucc)
          (Function.update (fun i => a i.castSucc) i ((C i.castSucc).bdMap (a i.castSucc))) q.2) *
            a (Fin.last (n + 1)) q.1 +
        prodT n (fun j => C j.castSucc) (fun i => a i.castSucc) q.2 *
          ((C (Fin.last (n + 1))).bdMap (a (Fin.last (n + 1)))) q.1 := by
      rw [Finset.sum_apply, Fin.sum_univ_castSucc]
      simp only [prodT_succ, update_cs, update_cs_last, update_last_cs, Function.update_self,
        Finset.sum_mul]
    rw [hL, hR, hlast]
    generalize q.1 = x' at hih ⊢
    generalize q.2 = y' at hih ⊢
    simp only [← hih, add_mul, Finset.sum_add_distrib]
    have e1 : ∑ x : (C (Fin.last (n + 1))).dual.ι, ∑ y : (iterHom n fun j => C j.castSucc).ι,
        (if x' = x then bdE (iterHom n fun j => C j.castSucc) y' y else 0) *
          (prodT n (fun j => C j.castSucc) (fun i => a i.castSucc) y * a (Fin.last (n + 1)) x) =
        (∑ y, bdE (iterHom n fun j => C j.castSucc) y' y *
          prodT n (fun j => C j.castSucc) (fun i => a i.castSucc) y) * a (Fin.last (n + 1)) x' := by
      refine (Finset.sum_eq_single x' (fun b _ hb => Finset.sum_eq_zero (fun y _ => ?_))
        (fun h => absurd (Finset.mem_univ x') h)).trans ?_
      · simp only [if_neg (Ne.symm hb), zero_mul]
      · simp only [if_pos, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        ring
    have e2 : ∑ x : (C (Fin.last (n + 1))).dual.ι, ∑ y : (iterHom n fun j => C j.castSucc).ι,
        (if y' = y then bdE (C (Fin.last (n + 1))) x' x else 0) *
          (prodT n (fun j => C j.castSucc) (fun i => a i.castSucc) y * a (Fin.last (n + 1)) x) =
        prodT n (fun j => C j.castSucc) (fun i => a i.castSucc) y' *
          ∑ x : (C (Fin.last (n + 1))).dual.ι, bdE (C (Fin.last (n + 1))) x' x *
            a (Fin.last (n + 1)) x := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      refine (Finset.sum_eq_single y' (fun b _ hb => ?_)
        (fun h => absurd (Finset.mem_univ y') h)).trans ?_
      · simp only [if_neg (Ne.symm hb), zero_mul]
      · simp only [if_pos]
        ring
    rw [e1, e2]

/-! ### Multilinear forms of chains -/

lemma prodT_update (n : ℕ) (C : Fin (n + 1) → F2Complex) (a : ∀ j, (C j).ι → ZMod 2)
    (j : Fin (n + 1)) (w : (C j).ι → ZMod 2) (x : (iterHom n C).ι) :
    prodT n C (Function.update a j w) x =
      w (tupleOf n C x j) * ∏ i ∈ Finset.univ.erase j, a i (tupleOf n C x i) := by
  simp only [prodT]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma prodT_update_add (n : ℕ) (C : Fin (n + 1) → F2Complex) (a : ∀ j, (C j).ι → ZMod 2)
    (j : Fin (n + 1)) (u v : (C j).ι → ZMod 2) :
    prodT n C (Function.update a j (u + v)) =
      prodT n C (Function.update a j u) + prodT n C (Function.update a j v) := by
  funext x
  simp only [Pi.add_apply, prodT_update]
  ring

lemma prodT_update_zero (n : ℕ) (C : Fin (n + 1) → F2Complex) (a : ∀ j, (C j).ι → ZMod 2)
    (j : Fin (n + 1)) : prodT n C (Function.update a j 0) = 0 := by
  funext x
  simp only [prodT_update, Pi.zero_apply, zero_mul]

lemma prodT_update_cobd (n : ℕ) (C : Fin (n + 1) → F2Complex) (a : ∀ j, (C j).ι → ZMod 2)
    (j : Fin (n + 1)) (ha : ∀ i, i ≠ j → (C i).cobdMap (a i) = 0) (w : (C j).ι → ZMod 2) :
    prodT n C (Function.update a j ((C j).cobdMap w)) =
      (iterHom n C).cobdMap (prodT n C (Function.update a j w)) := by
  rw [cobd_prodT, Finset.sum_eq_single j]
  · rw [Function.update_idem, Function.update_self]
  · intro i _ hij
    rw [Function.update_of_ne hij, ha i hij, prodT_update_zero]
  · simp

lemma pair_bd_cobd (X : F2Complex) (f B : X.ι → ZMod 2) :
    X.pair f (X.cobdMap B) = X.pair (X.bdMap f) B := by
  simp only [pair, cobdMap, bdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  ring

/-- The multilinear form `T_f(a_1, …, a_ℓ) = Σ_x f(x) ∏_j a_j(x_j)`. -/
def Tf (n : ℕ) (C : Fin (n + 1) → F2Complex) (f : (iterHom n C).ι → ZMod 2)
    (a : ∀ j, (C j).ι → ZMod 2) : ZMod 2 :=
  (iterHom n C).pair f (prodT n C a)

lemma Tf_step (n : ℕ) (C : Fin (n + 1) → F2Complex) (f : (iterHom n C).ι → ZMod 2)
    (hf : (iterHom n C).bdMap f = 0) (a : ∀ j, (C j).ι → ZMod 2)
    (ha : ∀ i, (C i).cobdMap (a i) = 0) (j : Fin (n + 1)) (w : (C j).ι → ZMod 2) :
    Tf n C f (Function.update a j (a j + (C j).cobdMap w)) = Tf n C f a := by
  unfold Tf
  rw [prodT_update_add, Function.update_eq_self,
    prodT_update_cobd n C a j (fun i _ => ha i) w]
  simp only [pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have : (iterHom n C).pair f ((iterHom n C).cobdMap (prodT n C (Function.update a j w))) = 0 := by
    rw [pair_bd_cobd, hf]
    simp [pair]
  simp only [pair] at this
  rw [this, add_zero]

lemma Tf_class (n : ℕ) (C : Fin (n + 1) → F2Complex) (f : (iterHom n C).ι → ZMod 2)
    (hf : (iterHom n C).bdMap f = 0) (a b : ∀ j, (C j).ι → ZMod 2)
    (ha : ∀ i, (C i).cobdMap (a i) = 0) (hb : ∀ i, (C i).cobdMap (b i) = 0)
    (hab : ∀ i, ∃ w, b i = a i + (C i).cobdMap w) : Tf n C f b = Tf n C f a := by
  have key : ∀ S : Finset (Fin (n + 1)),
      Tf n C f (fun i => if i ∈ S then b i else a i) = Tf n C f a := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      obtain ⟨w, hw⟩ := hab j
      have e : (fun i => if i ∈ insert j S then b i else a i) =
          Function.update (fun i => if i ∈ S then b i else a i) j
            ((fun i => if i ∈ S then b i else a i) j + (C j).cobdMap w) := by
        funext i
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self, if_pos (Finset.mem_insert_self _ _)]
          simp only [if_neg hj]
          exact hw
        · rw [Function.update_of_ne hij]
          simp only [Finset.mem_insert, hij, false_or]
      rw [e, Tf_step n C f hf _ _ j w, ih]
      intro i
      by_cases hi : i ∈ S
      · simp only [if_pos hi]
        exact hb i
      · simp only [if_neg hi]
        exact ha i
  have := key Finset.univ
  simpa using this


/-! ### Generic tools -/

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl



lemma cfg_add_self {Q : Type} (a : Q → ZMod 2) : a + a = 0 := by
  funext q
  have : ∀ x : ZMod 2, x + x = 0 := by decide
  simp [this]

lemma sgn2_add (s t : ZMod 2) : sgn2 (s + t) = sgn2 s * sgn2 t := by
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;>
    simp [sgn2] <;> decide

lemma mem_codeSpaceOf {Q : Type} [Fintype Q] (Zc Xc : Set (Q → ZMod 2)) (ψ : State Q) :
    ψ ∈ codeSpaceOf Zc Xc ↔ (∀ z ∈ Zc, zOp z *ᵥ ψ = ψ) ∧ (∀ x ∈ Xc, xOp x *ᵥ ψ = ψ) := by
  simp [codeSpaceOf, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

lemma sgn2_eq_one {t : ZMod 2} (h : sgn2 t = 1) : t = 0 := by
  by_contra ht
  simp only [sgn2, if_neg ht] at h
  norm_num at h

lemma xOp_mulVec' {Q : Type} [Fintype Q] (inst : Fintype (Cfg Q)) (a : Q → ZMod 2)
    (ψ : State Q) (y : Cfg Q) :
    @Matrix.mulVec (Cfg Q) (Cfg Q) ℂ _ inst (xOp a) ψ y = ψ (y + a) := by
  simp only [Matrix.mulVec, dotProduct, xOp, Matrix.of_apply]
  rw [Finset.sum_eq_single (y + a)]
  · have : y = y + a + a := by rw [add_assoc, cfg_add_self, add_zero]
    rw [if_pos this, one_mul]
  · intro t _ ht
    have : ¬ y = t + a := by
      intro h
      apply ht
      rw [h, add_assoc, cfg_add_self, add_zero]
    rw [if_neg this, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma zOp_mulVec' {Q : Type} [Fintype Q] (inst : Fintype (Cfg Q)) (b : Q → ZMod 2)
    (ψ : State Q) (y : Cfg Q) :
    @Matrix.mulVec (Cfg Q) (Cfg Q) ℂ _ inst (zOp b) ψ y = sgn2 (dot b y) * ψ y := by
  simp only [Matrix.mulVec, dotProduct, zOp, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single y]
  · rw [if_pos rfl]
  · intro t _ ht
    rw [if_neg (Ne.symm ht), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma greedy_color {E : Type} [Fintype E] [DecidableEq E] (adj : E → E → Prop)
    (hirr : ∀ e, ¬ adj e e) (hsymm : ∀ e f, adj e f → adj f e) (Δ : ℕ)
    (hdeg : ∀ e, (Finset.univ.filter (adj e)).card ≤ Δ) :
    ∃ c : E → Fin (Δ + 1), ∀ e f, adj e f → c e ≠ c f := by
  have key : ∀ S : Finset E, ∃ c : E → Fin (Δ + 1), ∀ e ∈ S, ∀ f ∈ S, adj e f → c e ≠ c f := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun e he => absurd he (Finset.notMem_empty e)⟩
    | insert a S ha ih =>
      obtain ⟨c, hc⟩ := ih
      have hused : ((S.filter (adj a)).image c).card < Δ + 1 := by
        calc ((S.filter (adj a)).image c).card ≤ (S.filter (adj a)).card := Finset.card_image_le
          _ ≤ (Finset.univ.filter (adj a)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
          _ ≤ Δ := hdeg a
          _ < Δ + 1 := Nat.lt_succ_self _
      obtain ⟨k, hk⟩ : ∃ k : Fin (Δ + 1), k ∉ (S.filter (adj a)).image c := by
        by_contra h
        push_neg at h
        have h1 : (Finset.univ : Finset (Fin (Δ + 1))) ⊆ (S.filter (adj a)).image c :=
          fun k _ => h k
        have h2 := Finset.card_le_card h1
        rw [Finset.card_univ, Fintype.card_fin] at h2
        omega
      refine ⟨Function.update c a k, fun e he f hf hef => ?_⟩
      rw [Finset.mem_insert] at he hf
      by_cases hea : e = a
      · subst hea
        have hfe : f ≠ e := fun h => hirr e (h ▸ hef)
        have hfS : f ∈ S := hf.resolve_left hfe
        rw [Function.update_self, Function.update_of_ne hfe]
        intro h
        apply hk
        rw [h]
        exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hfS, hef⟩)
      · have heS : e ∈ S := he.resolve_left hea
        by_cases hfa : f = a
        · subst hfa
          rw [Function.update_self, Function.update_of_ne hea]
          intro h
          apply hk
          rw [← h]
          exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨heS, hsymm _ _ hef⟩)
        · have hfS : f ∈ S := hf.resolve_left hfa
          rw [Function.update_of_ne hea, Function.update_of_ne hfa]
          exact hc e heS f hfS hef
  obtain ⟨c, hc⟩ := key Finset.univ
  exact ⟨c, fun e f h => hc e (Finset.mem_univ _) f (Finset.mem_univ _) h⟩

lemma phaseOp_mul {Q : Type} [Fintype Q] (P R : Cfg Q → ZMod 2) :
    phaseOp P * phaseOp R = phaseOp (fun y => P y + R y) := by
  simp only [phaseOp, Matrix.diagonal_mul_diagonal, sgn2_add]

lemma phaseOp_zero {Q : Type} [Fintype Q] : phaseOp (fun _ : Cfg Q => (0 : ZMod 2)) = 1 := by
  simp only [phaseOp, sgn2, if_true]
  exact Matrix.diagonal_one

lemma list_prod_phaseOp {Q : Type} [Fintype Q] {α : Type} (l : List α) (P : α → Cfg Q → ZMod 2) :
    (l.map fun a => phaseOp (P a)).prod = phaseOp (fun y => (l.map fun a => P a y).sum) := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, List.sum_nil]; exact phaseOp_zero.symm
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ih, phaseOp_mul]

lemma sum_fin_list {n : ℕ} {β : Type} [AddCommMonoid β] (f : Fin n → β) :
    ((List.finRange n).map f).sum = ∑ k, f k := by
  rw [Fin.sum_univ_def]

def permOp {Q : Type} [Fintype Q] (f : Cfg Q → Cfg Q) : Op Q :=
  Matrix.of fun y' y => if y' = f y then 1 else 0


section Single
variable {X : F2Complex}

lemma sum_deg0 (f : X.ι → ZMod 2) (hf : ∀ x, X.deg x ≠ 0 → f x = 0) :
    ∑ x, f x = ∑ q : X.Qubit, f q.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x => X.deg x = 0))
    (fun x _ hx => hf x (by simpa using hx))]
  rw [Finset.sum_subtype (p := fun x => X.deg x = 0) (Finset.univ.filter fun x => X.deg x = 0)
    (by simp) f]

lemma ofQ_apply_q (u : X.Qubit → ZMod 2) (q : X.Qubit) : X.ofQ u q.1 = u q := by
  simp [ofQ, q.2]

lemma ofQ_ne (u : X.Qubit → ZMod 2) (x : X.ι) (hx : X.deg x ≠ 0) : X.ofQ u x = 0 := by
  simp [ofQ, hx]

lemma ofQ_add (u v : X.Qubit → ZMod 2) : X.ofQ (u + v) = X.ofQ u + X.ofQ v := by
  funext x
  by_cases hx : X.deg x = 0 <;> simp [ofQ, hx]

lemma ofQ_toQ (a : X.ι → ZMod 2) (ha : a ∈ X.degSubmodule 0) : X.ofQ (X.toQ a) = a := by
  funext x
  by_cases hx : X.deg x = 0
  · simp [ofQ, toQ, hx]
  · simp only [ofQ, dif_neg hx]
    exact (ha x hx).symm

lemma toQ_ofQ (u : X.Qubit → ZMod 2) : X.toQ (X.ofQ u) = u := by
  funext q
  exact ofQ_apply_q u q

lemma ofQ_mem_deg (u : X.Qubit → ZMod 2) : X.ofQ u ∈ X.degSubmodule 0 := by
  intro x hx
  exact ofQ_ne u x hx

lemma cobd_basisVec (x p : X.ι) : X.cobdMap (X.basisVec x) p = X.bd x p := by
  simp [cobdMap, basisVec, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply]

lemma dot_zcheck (p : X.ι) (y : X.Qubit → ZMod 2) :
    dot (X.toQ (X.bdMap (X.basisVec p))) y = X.cobdMap (X.ofQ y) p := by
  have h1 : X.cobdMap (X.ofQ y) p = ∑ x, X.ofQ y x * X.bd x p := by
    simp [cobdMap, Matrix.vecMul, dotProduct]
  rw [h1, sum_deg0 _ (fun x hx => by rw [ofQ_ne y x hx, zero_mul])]
  simp only [dot, toQ, bdMap, basisVec, Matrix.mulVecLin_apply, ofQ_apply_q]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Matrix.mulVec_single_one, Matrix.col_apply, mul_comm]

lemma cobd_deg0_off (hX : X.IsChainComplex) (a : X.ι → ZMod 2) (ha : a ∈ X.degSubmodule 0)
    (p : X.ι) (hp : X.deg p ≠ 1) : X.cobdMap a p = 0 := by
  simp only [cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  by_cases hx : X.deg x = 0
  · have : X.bd x p = 0 := by
      by_contra h
      have := hX.1 x p h
      omega
    rw [this, zero_mul]
  · rw [ha x hx, mul_zero]

lemma mem_cocycles_iff (hX : X.IsChainComplex) (y : X.Qubit → ZMod 2) :
    X.ofQ y ∈ X.cocycles 0 ↔ ∀ p, X.deg p = 1 → X.cobdMap (X.ofQ y) p = 0 := by
  constructor
  · intro h p _
    have := (Submodule.mem_inf.mp h).2
    rw [LinearMap.mem_ker] at this
    rw [this]
    rfl
  · intro h
    refine Submodule.mem_inf.mpr ⟨ofQ_mem_deg y, ?_⟩
    rw [LinearMap.mem_ker]
    funext p
    by_cases hp : X.deg p = 1
    · exact h p hp
    · exact cobd_deg0_off hX _ (ofQ_mem_deg y) p hp

lemma cobd_basis_deg (hX : X.IsChainComplex) (v : X.ι) (hv : X.deg v = -1) :
    X.cobdMap (X.basisVec v) ∈ X.degSubmodule 0 := by
  intro x hx
  rw [cobd_basisVec]
  by_contra h
  have := hX.1 v x h
  omega

lemma xcheck_mem_cob (hX : X.IsChainComplex) (v : X.ι) (hv : X.deg v = -1) :
    X.cobdMap (X.basisVec v) ∈ X.coboundaries 0 :=
  Submodule.mem_inf.mpr ⟨cobd_basis_deg hX v hv, LinearMap.mem_range_self _ _⟩


end Single


/-! ### The joint code space -/

section Joint

variable {m : ℕ} {C : Fin m → F2Complex}

lemma cfgExt_eq (y : Cfg (JQ C)) (j : Fin m) : cfgExt y j = (C j).ofQ (fun q => y ⟨j, q⟩) := rfl

lemma dot_embedJ (j : Fin m) (u : (C j).Qubit → ZMod 2) (y : Cfg (JQ C)) :
    dot (embedJ C j u) y = dot u (fun q => y ⟨j, q⟩) := by
  simp only [dot, Fintype.sum_sigma, embedJ]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same]
  · intro b _ hb
    refine Finset.sum_eq_zero (fun e _ => ?_)
    rw [Pi.single_eq_of_ne hb]
    simp
  · simp

lemma block_cocycle (hC : ∀ j, (C j).IsChainComplex) (ψ : State (JQ C))
    (hZ : ∀ z ∈ ⋃ j, embedJ C j '' (C j).zChecks, ∀ y, sgn2 (dot z y) * ψ y = ψ y)
    (y : Cfg (JQ C)) (hy : ψ y ≠ 0) (i : Fin m) : (C i).cobdMap (cfgExt y i) = 0 := by
  have hmem : (C i).ofQ (fun q => y ⟨i, q⟩) ∈ (C i).cocycles 0 := by
    rw [mem_cocycles_iff (hC i)]
    intro p hp
    have hz : embedJ C i ((C i).toQ ((C i).bdMap ((C i).basisVec p))) ∈
        ⋃ j, embedJ C j '' (C j).zChecks :=
      Set.mem_iUnion.mpr ⟨i, ⟨_, ⟨p, hp, rfl⟩, rfl⟩⟩
    have h1 := hZ _ hz y
    have h2 := mul_right_cancel₀ hy (h1.trans (one_mul _).symm)
    have h3 := sgn2_eq_one h2
    rw [dot_embedJ, dot_zcheck] at h3
    exact h3
  exact LinearMap.mem_ker.mp (Submodule.mem_inf.mp hmem).2

lemma cfgExt_shift (hC : ∀ j, (C j).IsChainComplex) (j : Fin m) (v : (C j).ι)
    (hv : (C j).deg v = -1) (y : Cfg (JQ C)) :
    (fun i => cfgExt (y + embedJ C j ((C j).toQ ((C j).cobdMap ((C j).basisVec v)))) i) =
      Function.update (fun i => cfgExt y i) j (cfgExt y j + (C j).cobdMap ((C j).basisVec v)) := by
  funext i x
  by_cases hij : i = j
  · subst hij
    rw [Function.update_self]
    simp only [cfgExt, Pi.add_apply, embedJ, Pi.single_eq_same]
    by_cases hx : (C i).deg x = 0
    · rw [dif_pos hx, dif_pos hx]
      rfl
    · rw [dif_neg hx, dif_neg hx, cobd_basis_deg (hC i) v hv x hx, add_zero]
  · rw [Function.update_of_ne hij]
    simp only [cfgExt, Pi.add_apply, embedJ, Pi.single_eq_of_ne hij]
    by_cases hx : (C i).deg x = 0
    · rw [dif_pos hx, dif_pos hx]
      simp
    · rw [dif_neg hx, dif_neg hx]

end Joint

/-! ### Part (1): the gate preserves the code space and acts as the multilinear phase -/

section Part1

variable (n : ℕ) (C : Fin (n + 1) → F2Complex)

lemma phase_eq (f : (iterHom n C).ι → ZMod 2) (y : Cfg (JQ C)) :
    (∑ x, physTensor n C f x * ∏ j, cfgExt y j (tupleOf n C x j)) =
      Tf n C f (fun j => cfgExt y j) := by
  unfold Tf
  simp only [pair, prodT]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  unfold physTensor
  by_cases h : ∀ j, (C j).deg (tupleOf n C x j) = 0
  · rw [if_pos h]
  · rw [if_neg h, zero_mul]
    push_neg at h
    obtain ⟨j, hj⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    simp [cfgExt, hj]

lemma part1a (hC : ∀ j, (C j).IsChainComplex) (φ : (iterHom n C).ι → ZMod 2)
    (hφ : φ ∈ (iterHom n C).cycles 0) : Preserves (codeGate n C φ) (jointCodeSpace C) := by
  intro ψ hψ
  rw [jointCodeSpace, mem_codeSpaceOf] at hψ ⊢
  obtain ⟨hZ, hX⟩ := hψ
  have hf : (iterHom n C).bdMap φ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2
  refine ⟨fun z hz => ?_, fun x hx => ?_⟩
  · funext y
    rw [zOp_mulVec']
    simp only [codeGate, phaseOp, Matrix.mulVec_diagonal]
    have h := congrFun (hZ z hz) y
    rw [zOp_mulVec'] at h
    rw [mul_left_comm, h]
  · funext y
    rw [xOp_mulVec']
    simp only [codeGate, phaseOp, Matrix.mulVec_diagonal]
    have hψx : ψ (y + x) = ψ y := by
      have := congrFun (hX x hx) y
      rwa [xOp_mulVec'] at this
    rw [hψx]
    by_cases hy0 : ψ y = 0
    · rw [hy0, mul_zero, mul_zero]
    · congr 2
      rw [phase_eq, phase_eq]
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
      obtain ⟨u, hu, rfl⟩ := hxj
      obtain ⟨v, hv, rfl⟩ := hu
      rw [cfgExt_shift hC j v hv y]
      have hZ' : ∀ z ∈ ⋃ j, embedJ C j '' (C j).zChecks, ∀ y, sgn2 (dot z y) * ψ y = ψ y := by
        intro z hz y
        have := congrFun (hZ z hz) y
        rwa [zOp_mulVec'] at this
      exact Tf_step n C φ hf _ (block_cocycle hC ψ hZ' y hy0) j _

lemma cobd_cobd' (X : F2Complex) (hX : X.IsChainComplex) (w : X.ι → ZMod 2) :
    X.cobdMap (X.cobdMap w) = 0 := by
  show X.bdᵀ *ᵥ (X.bdᵀ *ᵥ w) = 0
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hX.2, Matrix.transpose_zero, Matrix.zero_mulVec]

lemma xrep_cobd (X : F2Complex) (L : LogicalBasis X) (α : Fin L.k) : X.cobdMap (L.xrep α) = 0 :=
  LinearMap.mem_ker.mp (Submodule.mem_inf.mp (L.xrep_mem α)).2

lemma xrep_deg (X : F2Complex) (L : LogicalBasis X) (α : Fin L.k) (x : X.ι) (hx : X.deg x ≠ 0) :
    L.xrep α x = 0 :=
  (Submodule.mem_inf.mp (L.xrep_mem α)).1 x hx

lemma Tf_logical (LB : ∀ j, LogicalBasis (C j)) (φ : (iterHom n C).ι → ZMod 2)
    (s : ∀ j, Fin (LB j).k → ZMod 2) :
    Tf n C φ (fun j => ∑ α, s j α • (LB j).xrep α) = multilinPhase (logTensor n C LB φ) s := by
  unfold Tf multilinPhase logTensor
  simp only [pair, prodT, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun x _ => ?_))
  rw [Finset.prod_mul_distrib]
  unfold physTensor
  by_cases h : ∀ j, (C j).deg (tupleOf n C x j) = 0
  · rw [if_pos h]
    ring
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j, hj⟩ := h
    have hz : ∏ j, (LB j).xrep (α j) (tupleOf n C x j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (xrep_deg (C j) (LB j) (α j) _ hj)
    rw [hz]
    ring

lemma part1b (hC : ∀ j, (C j).IsChainComplex) (LB : ∀ j, LogicalBasis (C j))
    (φ : (iterHom n C).ι → ZMod 2) (hφ : φ ∈ (iterHom n C).cycles 0)
    (s : ∀ j, Fin (LB j).k → ZMod 2) :
    codeGate n C φ *ᵥ jointLogState LB s =
      sgn2 (multilinPhase (logTensor n C LB φ) s) • jointLogState LB s := by
  have hf : (iterHom n C).bdMap φ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2
  funext y
  simp only [codeGate, phaseOp, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hy : jointLogState LB s y = 0
  · rw [hy, mul_zero, mul_zero]
  · congr 2
    rw [phase_eq]
    have hblk : ∀ j, (C j).ofQ (fun q => y ⟨j, q⟩) - ∑ α, s j α • (LB j).xrep α ∈
        (C j).coboundaries 0 := by
      intro j
      by_contra h
      apply hy
      simp only [jointLogState]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [logState, if_neg h])
    have hc : ∀ j, (C j).cobdMap (∑ α, s j α • (LB j).xrep α) = 0 := by
      intro j
      rw [map_sum]
      refine Finset.sum_eq_zero (fun α _ => ?_)
      rw [map_smul, xrep_cobd, smul_zero]
    have hab : ∀ j, ∃ w, cfgExt y j = (∑ α, s j α • (LB j).xrep α) + (C j).cobdMap w := by
      intro j
      obtain ⟨_, w, hw⟩ := Submodule.mem_inf.mp (hblk j)
      refine ⟨w, ?_⟩
      rw [hw, cfgExt_eq]
      abel
    have hb : ∀ j, (C j).cobdMap (cfgExt y j) = 0 := by
      intro j
      obtain ⟨w, hw⟩ := hab j
      rw [hw, map_add, hc j, cobd_cobd' _ (hC j), add_zero]
    rw [Tf_class n C φ hf (fun j => ∑ α, s j α • (LB j).xrep α) (fun j => cfgExt y j) hc hb hab]
    exact Tf_logical n C LB φ s

end Part1


/-! ### Part (2): homology invariance -/

section Part2

variable (n : ℕ) (C : Fin (n + 1) → F2Complex)

lemma Tf_sub (f g : (iterHom n C).ι → ZMod 2) (a : ∀ j, (C j).ι → ZMod 2) :
    Tf n C (f - g) a = Tf n C f a - Tf n C g a := by
  unfold Tf
  simp only [pair, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma Tf_bd (Q : (iterHom n C).ι → ZMod 2) (a : ∀ j, (C j).ι → ZMod 2)
    (ha : ∀ i, (C i).cobdMap (a i) = 0) : Tf n C ((iterHom n C).bdMap Q) a = 0 := by
  unfold Tf
  rw [← pair_bd_cobd, cobd_prodT]
  have : ∑ j, prodT n C (Function.update a j ((C j).cobdMap (a j))) = 0 := by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [ha j, prodT_update_zero]
  rw [this]
  simp [pair]

lemma part2 (hC : ∀ j, (C j).IsChainComplex) (φ ψ : (iterHom n C).ι → ZMod 2)
    (hb : φ - ψ ∈ (iterHom n C).boundaries 0) (v : State (JQ C)) (hv : v ∈ jointCodeSpace C) :
    codeGate n C φ *ᵥ v = codeGate n C ψ *ᵥ v := by
  rw [jointCodeSpace, mem_codeSpaceOf] at hv
  obtain ⟨hZ, _⟩ := hv
  have hZ' : ∀ z ∈ ⋃ j, embedJ C j '' (C j).zChecks, ∀ y, sgn2 (dot z y) * v y = v y := by
    intro z hz y
    have := congrFun (hZ z hz) y
    rwa [zOp_mulVec'] at this
  obtain ⟨_, Q, hQ⟩ := Submodule.mem_inf.mp hb
  funext y
  simp only [codeGate, phaseOp, Matrix.mulVec_diagonal]
  by_cases hy : v y = 0
  · rw [hy, mul_zero, mul_zero]
  · congr 2
    rw [phase_eq, phase_eq]
    have h1 := Tf_sub n C φ ψ (fun j => cfgExt y j)
    have hQ' : (iterHom n C).bdMap Q = φ - ψ := hQ
    rw [← hQ', Tf_bd n C Q _ (block_cocycle hC v hZ' y hy)] at h1
    exact (sub_eq_zero.mp h1.symm)

end Part2

/-! ### Part (4): every multilinear logical phase is realised -/

section Part4

variable (n : ℕ) (C : Fin (n + 1) → F2Complex)

lemma iterHom_deg : ∀ (n : ℕ) (C : Fin (n + 1) → F2Complex) (x : (iterHom n C).ι),
    (iterHom n C).deg x = ∑ j, (C j).deg (tupleOf n C x j) := by
  intro n
  induction n with
  | zero =>
    intro C x
    rw [Fin.sum_univ_one]
    rfl
  | succ n ih =>
    intro C x
    rw [Fin.sum_univ_castSucc]
    simp only [tupleOf_castSucc, tupleOf_last]
    rw [← ih (fun j => C j.castSucc) x.2]
    show (iterHom n fun j => C j.castSucc).deg x.2 - -(C (Fin.last (n + 1))).deg x.1 = _
    ring

lemma sum_prodT : ∀ (n : ℕ) (C : Fin (n + 1) → F2Complex) (g : ∀ j, (C j).ι → ZMod 2),
    ∑ x, prodT n C g x = ∏ j, ∑ e, g j e := by
  intro n
  induction n with
  | zero =>
    intro C g
    rw [Fin.prod_univ_one]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact prodT_zero C g x
  | succ n ih =>
    intro C g
    rw [Fin.prod_univ_castSucc, ← ih (fun j => C j.castSucc) (fun i => g i.castSucc),
      Finset.sum_mul_sum]
    have h1 : ∑ x, prodT (n + 1) C g x = ∑ x : (iterHom (n + 1) C).ι, (prodT n (fun j => C j.castSucc)
        (fun i => g i.castSucc) x.2 * g (Fin.last (n + 1)) x.1) :=
      Finset.sum_congr rfl (fun x _ => prodT_succ n C g x)
    rw [h1]
    rw [Finset.sum_comm]
    exact Fintype.sum_prod_type _

lemma zrep_bd (X : F2Complex) (L : LogicalBasis X) (α : Fin L.k) : X.bdMap (L.zrep α) = 0 :=
  LinearMap.mem_ker.mp (Submodule.mem_inf.mp (L.zrep_mem α)).2

lemma zrep_deg (X : F2Complex) (L : LogicalBasis X) (α : Fin L.k) (x : X.ι) (hx : X.deg x ≠ 0) :
    L.zrep α x = 0 :=
  (Submodule.mem_inf.mp (L.zrep_mem α)).1 x hx

/-- The chain realising a multilinear tensor `T`. -/
def chainOf (LB : ∀ j, LogicalBasis (C j)) (T : (∀ j, Fin (LB j).k) → ZMod 2) :
    (iterHom n C).ι → ZMod 2 :=
  ∑ α, T α • prodT n C (fun j => (LB j).zrep (α j))

lemma chainOf_mem (LB : ∀ j, LogicalBasis (C j)) (T : (∀ j, Fin (LB j).k) → ZMod 2) :
    chainOf n C LB T ∈ (iterHom n C).cycles 0 := by
  refine Submodule.mem_inf.mpr ⟨fun x hx => ?_, LinearMap.mem_ker.mpr ?_⟩
  · simp only [chainOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero (fun α _ => ?_)
    rw [iterHom_deg] at hx
    have : ∃ j, (C j).deg (tupleOf n C x j) ≠ 0 := by
      by_contra h
      push_neg at h
      exact hx (Finset.sum_eq_zero (fun j _ => h j))
    obtain ⟨j, hj⟩ := this
    simp only [prodT]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (zrep_deg _ _ _ _ hj), mul_zero]
  · simp only [chainOf, map_sum, map_smul]
    refine Finset.sum_eq_zero (fun α _ => ?_)
    rw [bd_prodT]
    have : ∑ j, prodT n C (Function.update (fun j => (LB j).zrep (α j)) j
        ((C j).bdMap ((LB j).zrep (α j)))) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [zrep_bd, prodT_update_zero]
    rw [this, smul_zero]

lemma logTensor_chainOf (LB : ∀ j, LogicalBasis (C j)) (T : (∀ j, Fin (LB j).k) → ZMod 2) :
    logTensor n C LB (chainOf n C LB T) = T := by
  funext β
  have h1 : logTensor n C LB (chainOf n C LB T) β =
      ∑ x, chainOf n C LB T x * ∏ j, (LB j).xrep (β j) (tupleOf n C x j) := by
    unfold logTensor
    refine Finset.sum_congr rfl (fun x _ => ?_)
    unfold physTensor
    by_cases h : ∀ j, (C j).deg (tupleOf n C x j) = 0
    · rw [if_pos h]
    · rw [if_neg h]
      push_neg at h
      obtain ⟨j, hj⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (xrep_deg _ _ _ _ hj)]
      ring
  rw [h1]
  simp only [chainOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h2 : ∀ α : (∀ j, Fin (LB j).k), ∑ x, T α * prodT n C (fun j => (LB j).zrep (α j)) x *
      ∏ j, (LB j).xrep (β j) (tupleOf n C x j) = T α * ∏ j, (if β j = α j then 1 else 0) := by
    intro α
    have h3 : ∀ x, T α * prodT n C (fun j => (LB j).zrep (α j)) x *
        ∏ j, (LB j).xrep (β j) (tupleOf n C x j) =
        T α * prodT n C (fun j e => (LB j).xrep (β j) e * (LB j).zrep (α j) e) x := by
      intro x
      simp only [prodT, Finset.prod_mul_distrib]
      ring
    simp only [h3, ← Finset.mul_sum, sum_prodT]
    congr 1
    refine Finset.prod_congr rfl (fun j _ => ?_)
    exact (LB j).dual (β j) (α j)
  simp only [h2]
  rw [Finset.sum_eq_single β]
  · simp
  · intro α _ hα
    have : ∃ j, β j ≠ α j := by
      by_contra h
      push_neg at h
      exact hα (funext fun j => (h j).symm)
    obtain ⟨j, hj⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), mul_zero]
  · simp

end Part4


/-! ### Part (3): the depth bound -/

section Part3

variable (n : ℕ) (C : Fin (n + 1) → F2Complex) (φ : (iterHom n C).ι → ZMod 2)

/-- The terms of the gate. -/
abbrev HE : Type := {x : (iterHom n C).ι // physTensor n C φ x ≠ 0}

lemma deg_of_phys (x : (iterHom n C).ι) (h : physTensor n C φ x ≠ 0) (j : Fin (n + 1)) :
    (C j).deg (tupleOf n C x j) = 0 := by
  by_contra hj
  apply h
  unfold physTensor
  rw [if_neg (fun h' => hj (h' j))]

/-- The qubit of a term in block `j`. -/
def qubitOf {n : ℕ} {C : Fin (n + 1) → F2Complex} {φ : (iterHom n C).ι → ZMod 2}
    (x : HE n C φ) (j : Fin (n + 1)) : (C j).Qubit :=
  ⟨tupleOf n C x.1 j, deg_of_phys n C φ x.1 x.2 j⟩

def suppE {n : ℕ} {C : Fin (n + 1) → F2Complex} {φ : (iterHom n C).ι → ZMod 2}
    (x : HE n C φ) : Finset (JQ C) :=
  Finset.univ.image fun j => (⟨j, qubitOf x j⟩ : JQ C)

lemma suppE_inj (x : HE n C φ) : Function.Injective fun j => (⟨j, qubitOf x j⟩ : JQ C) := by
  intro i j h
  exact (Sigma.mk.inj_iff.mp h).1

lemma suppE_card (x : HE n C φ) : (suppE x).card = n + 1 := by
  rw [suppE, Finset.card_image_of_injective _ (suppE_inj n C φ x), Finset.card_univ,
    Fintype.card_fin]

lemma mem_suppE (x : HE n C φ) (p : JQ C) (hp : p ∈ suppE x) :
    (p.2 : (C p.1).ι) = tupleOf n C x.1 p.1 := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
  rfl

lemma suppE_disj (x x' : HE n C φ) (h : ∀ j, tupleOf n C x.1 j ≠ tupleOf n C x'.1 j) :
    Disjoint (suppE x) (suppE x') := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  exact h p.1 ((mem_suppE n C φ x p hp).symm.trans (mem_suppE n C φ x' p hp'))

lemma prod_suppE (x : HE n C φ) (y : Cfg (JQ C)) :
    ∏ q ∈ suppE x, y q = ∏ j, y ⟨j, qubitOf x j⟩ := by
  rw [suppE, Finset.prod_image (fun i _ j _ h => suppE_inj n C φ x h)]

def Conf {n : ℕ} {C : Fin (n + 1) → F2Complex} {φ : (iterHom n C).ι → ZMod 2}
    (x x' : HE n C φ) : Prop :=
  x ≠ x' ∧ ∃ j, tupleOf n C x.1 j = tupleOf n C x'.1 j

lemma conf_card (w : ℕ) (hw : sparsityDegree n C φ ≤ w) (x : HE n C φ) :
    (Finset.univ.filter (Conf x)).card ≤ (n + 1) * (w - 1) := by
  set R : Fin (n + 1) → Finset (HE n C φ) := fun j =>
    Finset.univ.filter fun x' : HE n C φ => tupleOf n C x'.1 j = tupleOf n C x.1 j with hR
  have hRw : ∀ j, (R j).card ≤ w := by
    intro j
    refine le_trans ?_ hw
    refine le_trans ?_ (Finset.le_sup (f := fun (p : Σ j : Fin (n + 1), (C j).ι) =>
      (Finset.univ.filter fun x : (iterHom n C).ι =>
        tupleOf n C x p.1 = p.2 ∧ physTensor n C φ x ≠ 0).card)
      (Finset.mem_univ ⟨j, tupleOf n C x.1 j⟩))
    refine Finset.card_le_card_of_injOn (fun x' => x'.1) ?_ ?_
    · intro x' hx'
      have := (Finset.mem_filter.mp hx').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this, x'.2⟩
    · intro a _ b _ h
      exact Subtype.ext h
  have hsub : Finset.univ.filter (Conf x) ⊆ Finset.univ.biUnion fun j => (R j).erase x := by
    intro x' hx'
    obtain ⟨hne, j, hj⟩ := (Finset.mem_filter.mp hx').2
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_univ _, Finset.mem_erase.mpr ⟨Ne.symm hne,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm⟩⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ j, ((R j).erase x).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin (n + 1), (w - 1) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hx : x ∈ R j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        rw [Finset.card_erase_of_mem hx]
        have := hRw j
        omega
    _ = (n + 1) * (w - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

lemma codeGate_eq_terms :
    codeGate n C φ = phaseOp (fun y => ∑ x : HE n C φ, ∏ j, y ⟨j, qubitOf x j⟩) := by
  unfold codeGate
  congr 1
  funext y
  symm
  have hA : ∀ x : HE n C φ, ∏ j, y ⟨j, qubitOf x j⟩ = ∏ j, cfgExt y j (tupleOf n C x.1 j) := by
    intro x
    refine Finset.prod_congr rfl (fun j _ => ?_)
    show _ = (if h : (C j).deg (tupleOf n C x.1 j) = 0 then y ⟨j, ⟨tupleOf n C x.1 j, h⟩⟩ else 0)
    rw [dif_pos (deg_of_phys n C φ x.1 x.2 j)]
    rfl
  calc ∑ x : HE n C φ, ∏ j, y ⟨j, qubitOf x j⟩
      = ∑ x : HE n C φ, ∏ j, cfgExt y j (tupleOf n C x.1 j) :=
        Finset.sum_congr rfl (fun x _ => hA x)
    _ = ∑ x ∈ Finset.univ.filter (fun x : (iterHom n C).ι => physTensor n C φ x ≠ 0),
          ∏ j, cfgExt y j (tupleOf n C x j) :=
        (Finset.sum_subtype _ (by simp) (fun x : (iterHom n C).ι =>
          ∏ j, cfgExt y j (tupleOf n C x j))).symm
    _ = ∑ x : (iterHom n C).ι, if physTensor n C φ x ≠ 0 then
          ∏ j, cfgExt y j (tupleOf n C x j) else 0 := Finset.sum_filter _ _
    _ = _ := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases h : physTensor n C φ x = 0
        · rw [if_neg (not_not.mpr h), h, zero_mul]
        · rw [if_pos h]
          rcases zmod2_cases (physTensor n C φ x) with h1 | h1
          · exact absurd h1 h
          · rw [h1, one_mul]

lemma part3 (w : ℕ) (hw : sparsityDegree n C φ ≤ w) :
    HasDepthAtMost (IsMCZGateExactly (n + 1)) ((n + 1) * (w - 1) + 1) (codeGate n C φ) := by
  obtain ⟨c, hc⟩ := greedy_color (Conf (n := n) (C := C) (φ := φ))
    (fun e h => h.1 rfl)
    (fun e f h => ⟨Ne.symm h.1, let ⟨j, hj⟩ := h.2; ⟨j, hj.symm⟩⟩)
    ((n + 1) * (w - 1)) (conf_card n C φ w hw)
  set gateOf : HE n C φ → Gate (JQ C) := fun x => ⟨suppE x, mczOp (suppE x)⟩ with hgate
  set L : Fin ((n + 1) * (w - 1) + 1) → List (Gate (JQ C)) :=
    fun k => ((Finset.univ.filter fun x => c x = k).toList).map gateOf with hLdef
  refine ⟨(List.finRange ((n + 1) * (w - 1) + 1)).map L, ?_, ?_, ?_⟩
  · intro Lk hLk
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hLk
    refine ⟨fun g hg => ?_, ?_⟩
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hg
      exact ⟨suppE x, suppE_card n C φ x, rfl⟩
    · rw [hLdef, List.pairwise_map]
      refine List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _) (fun x hx x' hx' hne => ?_)
      rw [Finset.mem_toList, Finset.mem_filter] at hx hx'
      apply suppE_disj
      intro j hj
      exact hc x x' ⟨hne, j, hj⟩ (hx.2.trans hx'.2.symm)
  · simp
  · rw [codeGate_eq_terms]
    unfold circuitOp
    have hlayer : ∀ k, layerOp (L k) = phaseOp (fun y => ∑ x ∈ Finset.univ.filter (fun x => c x = k),
        ∏ j, y ⟨j, qubitOf x j⟩) := by
      intro k
      unfold layerOp
      rw [hLdef]
      simp only [List.map_map]
      have : (Gate.op ∘ gateOf) = fun x : HE n C φ =>
          phaseOp (fun y : Cfg (JQ C) => ∏ j, y ⟨j, qubitOf x j⟩) := by
        funext x
        simp only [Function.comp_apply, hgate, mczOp]
        congr 1
        funext y
        exact prod_suppE n C φ x y
      rw [this, list_prod_phaseOp]
      congr 1
      funext y
      rw [Finset.sum_map_toList]
    rw [List.map_map]
    have : (layerOp ∘ L) = fun k => phaseOp (fun y => ∑ x ∈ Finset.univ.filter (fun x => c x = k),
        ∏ j, y ⟨j, qubitOf x j⟩) := by
      funext k
      exact hlayer k
    rw [this, ← List.map_reverse, list_prod_phaseOp]
    congr 1
    funext y
    rw [List.map_reverse, List.sum_reverse, sum_fin_list]
    exact Finset.sum_fiberwise _ _ _

end Part3

end CM22

open CM22 in
/-- **Theorem III.22**, arXiv:2609.02999v1. -/
theorem solution (n : ℕ) (C : Fin (n + 1) → F2Complex) (hC : ∀ j, (C j).IsChainComplex)
    (LB : ∀ j, LogicalBasis (C j)) :
    (∀ φ ∈ (iterHom n C).cycles 0,
      Preserves (codeGate n C φ) (jointCodeSpace C) ∧
      ∀ s : ∀ j, Fin (LB j).k → ZMod 2,
        codeGate n C φ *ᵥ jointLogState LB s =
          sgn2 (multilinPhase (logTensor n C LB φ) s) • jointLogState LB s) ∧
    (∀ φ ∈ (iterHom n C).cycles 0, ∀ ψ ∈ (iterHom n C).cycles 0,
      φ - ψ ∈ (iterHom n C).boundaries 0 →
        ∀ v ∈ jointCodeSpace C, codeGate n C φ *ᵥ v = codeGate n C ψ *ᵥ v) ∧
    (∀ φ ∈ (iterHom n C).cycles 0, ∀ w : ℕ, sparsityDegree n C φ ≤ w →
      HasDepthAtMost (IsMCZGateExactly (n + 1)) ((n + 1) * (w - 1) + 1) (codeGate n C φ)) ∧
    (∀ T : (∀ j, Fin (LB j).k) → ZMod 2, ∃ φ ∈ (iterHom n C).cycles 0,
      ∀ s : ∀ j, Fin (LB j).k → ZMod 2,
        codeGate n C φ *ᵥ jointLogState LB s = sgn2 (multilinPhase T s) • jointLogState LB s) := by
  refine ⟨fun φ hφ => ⟨part1a n C hC φ hφ, part1b n C hC LB φ hφ⟩,
    fun φ _ ψ _ hb v hv => part2 n C hC φ ψ hb v hv,
    fun φ _ w hw => part3 n C φ w hw, fun T => ⟨chainOf n C LB T, chainOf_mem n C LB T, ?_⟩⟩
  intro s
  have := part1b n C hC LB (chainOf n C LB T) (chainOf_mem n C LB T) s
  rw [logTensor_chainOf] at this
  exact this
