-- Prove2me | solution 1 for ChainMapHierarchy.theorem_III_23
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:49:13.625616+00:00
-- url     : https://prove2.me/submissions/1f1f7d36-48fe-4177-8d18-676464e2acd6

import Mathlib
import Definitions.hex_cf.hex_a7.Def_ChainMapHierarchy_Surgery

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

namespace CM8

variable {C : F2Complex}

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

lemma cobd_basisVec (x p : C.ι) : C.cobdMap (C.basisVec x) p = C.bd x p := by
  simp [cobdMap, basisVec, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply]

lemma sum_degj (j : ℤ) (f : C.ι → ZMod 2) (hf : ∀ x, C.deg x ≠ j → f x = 0) :
    ∑ x, f x = ∑ q : {x : C.ι // C.deg x = j}, f q.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x => C.deg x = j))
    (fun x _ hx => hf x (by simpa using hx))]
  rw [Finset.sum_subtype (p := fun x => C.deg x = j) (Finset.univ.filter fun x => C.deg x = j)
    (by simp) f]

def ext0 (C : F2Complex) (j : ℤ) : ({x : C.ι // C.deg x = j} → ZMod 2) →ₗ[ZMod 2] (C.ι → ZMod 2) where
  toFun u x := if h : C.deg x = j then u ⟨x, h⟩ else 0
  map_add' u v := by
    funext x
    by_cases h : C.deg x = j <;> simp [h]
  map_smul' c u := by
    funext x
    by_cases h : C.deg x = j <;> simp [h]

lemma ext0_apply_q (j : ℤ) (u : {x : C.ι // C.deg x = j} → ZMod 2) (q : {x : C.ι // C.deg x = j}) :
    ext0 C j u q.1 = u q := by
  simp [ext0, q.2]

lemma ext0_ne (j : ℤ) (u : {x : C.ι // C.deg x = j} → ZMod 2) (x : C.ι) (hx : C.deg x ≠ j) :
    ext0 C j u x = 0 := by
  simp [ext0, hx]

lemma cobd_ext0 (hC : C.IsChainComplex) (j : ℤ) (u : {x : C.ι // C.deg x = j} → ZMod 2) (z : C.ι) :
    C.cobdMap (ext0 C j u) z = if h : j + 1 = C.deg z then
      ∑ q : {x : C.ι // C.deg x = j}, C.bd q.1 z * u q else 0 := by
  have h1 : C.cobdMap (ext0 C j u) z = ∑ x, ext0 C j u x * C.bd x z := by
    simp [cobdMap, Matrix.vecMul, dotProduct]
  rw [h1, sum_degj j _ (fun x hx => by rw [ext0_ne j u x hx, zero_mul])]
  simp only [ext0_apply_q]
  split_ifs with h
  · refine Finset.sum_congr rfl (fun q _ => ?_)
    ring
  · refine Finset.sum_eq_zero (fun q _ => ?_)
    have : C.bd q.1 z = 0 := by
      by_contra hne
      have := hC.1 q.1 z hne
      rw [q.2] at this
      exact h this
    rw [this, mul_zero]

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

lemma ofQ_ne (u : C.Qubit → ZMod 2) (x : C.ι) (hx : C.deg x ≠ 0) : C.ofQ u x = 0 := by
  simp [ofQ, hx]

lemma ofQ_apply_q (u : C.Qubit → ZMod 2) (q : C.Qubit) : C.ofQ u q.1 = u q := by
  simp [ofQ, q.2]

lemma sum_deg0 (f : C.ι → ZMod 2) (hf : ∀ x, C.deg x ≠ 0 → f x = 0) :
    ∑ x, f x = ∑ q : C.Qubit, f q.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x => C.deg x = 0))
    (fun x _ hx => hf x (by simpa using hx))]
  rw [Finset.sum_subtype (p := fun x => C.deg x = 0) (Finset.univ.filter fun x => C.deg x = 0)
    (by simp) f]

lemma ofQ_add (u v : C.Qubit → ZMod 2) : C.ofQ (u + v) = C.ofQ u + C.ofQ v := by
  funext x
  by_cases hx : C.deg x = 0 <;> simp [ofQ, hx]

lemma ofQ_toQ (a : C.ι → ZMod 2) (ha : a ∈ C.degSubmodule 0) : C.ofQ (C.toQ a) = a := by
  funext x
  by_cases hx : C.deg x = 0
  · simp [ofQ, toQ, hx]
  · simp only [ofQ, dif_neg hx]
    exact (ha x hx).symm

lemma ofQ_mem_deg (u : C.Qubit → ZMod 2) : C.ofQ u ∈ C.degSubmodule 0 := by
  intro x hx
  exact ofQ_ne u x hx


/-! ### The hypergraph cluster state -/

/-- `d_0 x` restricted to the qubits. -/
def dQ (C : F2Complex) (x : Cfg (C.BasisAt (-1))) : Cfg C.Qubit :=
  fun e => ∑ v : C.BasisAt (-1), C.bd v.1 e.1 * x v

lemma dQ_add (x y : Cfg (C.BasisAt (-1))) : dQ C (x + y) = dQ C x + dQ C y := by
  funext e
  simp only [dQ, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dQ_zero : dQ C 0 = 0 := by
  funext e
  simp [dQ]

lemma dQ_single (v : C.BasisAt (-1)) : dQ C (Pi.single v 1) = C.toQ (C.cobdMap (C.basisVec v.1)) := by
  funext e
  simp only [dQ, toQ, cobd_basisVec]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, mul_zero]
  · simp

lemma sum_elim_add {A B : Type} (p q : A → ZMod 2) (r t : B → ZMod 2) :
    Sum.elim (p + q) (r + t) = Sum.elim p r + Sum.elim q t := by
  funext z
  rcases z with a | b <;> rfl

lemma cluster_support (ψa : State (ClusterQ C)) (hψ : ψa ∈ clusterSpace C)
    (x : Cfg (C.BasisAt (-1))) (zE : Cfg C.Qubit) (h : ψa (Sum.elim x zE) ≠ 0) : zE = dQ C x := by
  rw [clusterSpace, mem_codeSpaceOf] at hψ
  obtain ⟨hZ, _⟩ := hψ
  funext e
  have hu : Sum.elim (fun v : C.BasisAt (-1) => C.bdMap (C.basisVec e.1) v.1) (Pi.single e 1) ∈
      clusterZChecks C := ⟨e, rfl⟩
  have h1 := congrFun (hZ _ hu) (Sum.elim x zE)
  rw [zOp_mulVec'] at h1
  have h2 := sgn2_eq_one (mul_right_cancel₀ h (h1.trans (one_mul _).symm))
  simp only [dot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h2
  rw [Finset.sum_eq_single e (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
    (by simp), Pi.single_eq_same, one_mul] at h2
  have h3 : ∑ v : C.BasisAt (-1), C.bdMap (C.basisVec e.1) v.1 * x v = dQ C x e := by
    simp only [dQ, bdMap, basisVec, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
      Matrix.col_apply]
  rw [h3] at h2
  have h4 : zE e = -dQ C x e := eq_neg_of_add_eq_zero_right h2
  rw [h4]
  rcases zmod2_cases (dQ C x e) with h5 | h5 <;> rw [h5] <;> decide

lemma cluster_shift (ψa : State (ClusterQ C)) (hψ : ψa ∈ clusterSpace C) (v : C.BasisAt (-1))
    (z : Cfg (ClusterQ C)) :
    ψa (z + Sum.elim (Pi.single v 1) (dQ C (Pi.single v 1))) = ψa z := by
  rw [clusterSpace, mem_codeSpaceOf] at hψ
  obtain ⟨_, hX⟩ := hψ
  have hu : Sum.elim (Pi.single v 1) (C.toQ (C.cobdMap (C.basisVec v.1))) ∈ clusterXChecks C :=
    ⟨v, rfl⟩
  have h1 := congrFun (hX _ hu) z
  rw [xOp_mulVec'] at h1
  rw [dQ_single]
  exact h1

lemma cluster_const (ψa : State (ClusterQ C)) (hψ : ψa ∈ clusterSpace C)
    (x : Cfg (C.BasisAt (-1))) : ψa (Sum.elim x (dQ C x)) = ψa (Sum.elim 0 0) := by
  have key : ∀ S : Finset (C.BasisAt (-1)),
      ψa (Sum.elim (fun v => if v ∈ S then x v else 0) (dQ C fun v => if v ∈ S then x v else 0)) =
        ψa (Sum.elim 0 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : (fun v : C.BasisAt (-1) => if v ∈ (∅ : Finset (C.BasisAt (-1))) then x v else 0) = 0 := by
        funext v
        simp
      rw [this, dQ_zero]
    | insert a S ha ih =>
      rcases zmod2_cases (x a) with hxa | hxa
      · have : (fun v => if v ∈ insert a S then x v else 0) = fun v => if v ∈ S then x v else 0 := by
          funext v
          by_cases hv : v = a
          · subst hv
            simp [ha, hxa]
          · simp [hv]
        rw [this, ih]
      · have : (fun v => if v ∈ insert a S then x v else 0) =
            (fun v => if v ∈ S then x v else 0) + Pi.single a 1 := by
          funext v
          by_cases hv : v = a
          · subst hv
            simp [ha, hxa]
          · simp [hv, Pi.single_eq_of_ne hv]
        rw [this, dQ_add, sum_elim_add, cluster_shift ψa hψ a, ih]
  have h := key Finset.univ
  simp only [Finset.mem_univ, if_true] at h
  exact h

lemma cluster_char (ψa : State (ClusterQ C)) (hψ : ψa ∈ clusterSpace C)
    (x : Cfg (C.BasisAt (-1))) (zE : Cfg C.Qubit) :
    ψa (Sum.elim x zE) = if zE = dQ C x then ψa (Sum.elim 0 0) else 0 := by
  by_cases h : zE = dQ C x
  · rw [if_pos h, h, cluster_const ψa hψ x]
  · rw [if_neg h]
    by_contra h'
    exact h (cluster_support ψa hψ x zE h')


/-! ### Measurement amplitudes -/

lemma sgn2_zero : sgn2 0 = 1 := by simp [sgn2]

lemma prod_sgn2 {α : Type} [Fintype α] (f : α → ZMod 2) : ∏ a, sgn2 (f a) = sgn2 (∑ a, f a) := by
  have key : ∀ s : Finset α, ∏ a ∈ s, sgn2 (f a) = sgn2 (∑ a ∈ s, f a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [sgn2_zero]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, sgn2_add]
  exact key Finset.univ

lemma measX_eq {A : Type} [Fintype A] (m x : Cfg A) :
    measState true m x = ((Real.sqrt 2 : ℂ)⁻¹) ^ Fintype.card A * sgn2 (∑ a, m a * x a) := by
  simp only [measState, basisAmp, if_true]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, prod_sgn2]

lemma measZ_eq {A : Type} [Fintype A] (m x : Cfg A) :
    measState false m x = if x = m then 1 else 0 := by
  simp only [measState, basisAmp]
  by_cases h : x = m
  · subst h
    simp
  · rw [if_neg h]
    have : ∃ a, x a ≠ m a := by
      by_contra hc
      push_neg at hc
      exact h (funext hc)
    obtain ⟨a, ha⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])

lemma sgn2_mul_self (t : ZMod 2) : sgn2 t * sgn2 t = 1 := by
  rcases zmod2_cases t with h | h <;> rw [h] <;> simp [sgn2]

lemma sgn2_add_one (t : ZMod 2) : sgn2 (t + 1) = -sgn2 t := by
  rcases zmod2_cases t with h | h <;> rw [h] <;> simp [sgn2] <;> decide

/-- Character sums over a subgroup given as a `Finset`. -/
lemma char_sum {α : Type} [AddCommGroup α] [Fintype α] [DecidableEq α] (Z : Finset α)
    (hZ : ∀ a ∈ Z, ∀ b ∈ Z, a + b ∈ Z) (hneg : ∀ a : α, a + a = 0) (ℓ : α → ZMod 2)
    (hℓ : ∀ a b, ℓ (a + b) = ℓ a + ℓ b) :
    ∑ c ∈ Z, sgn2 (ℓ c) = if ∀ c ∈ Z, ℓ c = 0 then (Z.card : ℂ) else 0 := by
  by_cases h : ∀ c ∈ Z, ℓ c = 0
  · rw [if_pos h]
    rw [Finset.sum_congr rfl (fun c hc => by rw [h c hc, sgn2_zero])]
    simp
  · rw [if_neg h]
    push_neg at h
    obtain ⟨c0, hc0, hl⟩ := h
    have hl1 : ℓ c0 = 1 := by
      rcases zmod2_cases (ℓ c0) with h1 | h1
      · exact absurd h1 hl
      · exact h1
    have hS : ∑ c ∈ Z, sgn2 (ℓ c) = ∑ c ∈ Z, sgn2 (ℓ (c + c0)) := by
      refine Finset.sum_nbij' (fun c => c + c0) (fun c => c + c0) (fun c hc => hZ c hc c0 hc0)
        (fun c hc => hZ c hc c0 hc0) (fun c _ => ?_) (fun c _ => ?_) (fun c _ => ?_)
      · show c + c0 + c0 = c
        rw [add_assoc, hneg, add_zero]
      · show c + c0 + c0 = c
        rw [add_assoc, hneg, add_zero]
      · show sgn2 (ℓ c) = sgn2 (ℓ (c + c0 + c0))
        rw [add_assoc, hneg, add_zero]
    have hS2 : ∑ c ∈ Z, sgn2 (ℓ (c + c0)) = -∑ c ∈ Z, sgn2 (ℓ c) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [hℓ, hl1, sgn2_add_one]
    rw [hS2] at hS
    have : (2 : ℂ) * ∑ c ∈ Z, sgn2 (ℓ c) = 0 := by
      rw [two_mul]
      nth_rewrite 1 [hS]
      ring
    simpa using this


/-! ### Chain maps -/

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

lemma ihom_cycle (X Y : F2Complex) (f : (ihom X Y).ι → ZMod 2)
    (hf : (ihom X Y).bdMap f = 0) : Y.bd * toMap f = toMap f * X.bd := by
  ext y x
  have h := congrFun hf (x, y)
  simp only [bdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h
  change ∑ p : X.ι × Y.ι, (ihom X Y).bd ((x, y) : X.ι × Y.ι) p * f p = 0 at h
  simp only [ihom_bd_apply', add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type] at h
  have e1 : ∑ p1 : X.ι, ∑ p2 : Y.ι, (if x = p1 then Y.bd y p2 else 0) * f (p1, p2) =
      ∑ m, Y.bd y m * f (x, m) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      exact Finset.sum_eq_zero (fun m _ => by simp [Ne.symm hb])
    · simp
  have e2 : ∑ p1 : X.ι, ∑ p2 : Y.ι, (if y = p2 then X.bd p1 x else 0) * f (p1, p2) =
      ∑ m, X.bd m x * f (m, y) := by
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [e1, e2] at h
  simp only [Matrix.mul_apply, toMap]
  have h2 : ∑ m, Y.bd y m * f (x, m) = ∑ m, X.bd m x * f (m, y) := by
    have h3 := congrArg (· + ∑ m, X.bd m x * f (m, y)) h
    simp only [zero_add] at h3
    rw [add_assoc, zmod2_add_self, add_zero] at h3
    exact h3
  rw [h2]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  ring


lemma pair_bd (b u : C.ι → ZMod 2) : C.pair b (C.bd *ᵥ u) = C.pair (C.cobdMap b) u := by
  simp only [pair, cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => ?_))
  ring


section Main

variable {D : F2Complex}

/-- The pairing of the surgery phase. -/
def phiPair (φ : (chainMapComplex C D).ι → ZMod 2) (x : Cfg (C.BasisAt (-1))) (z' : Cfg D.Qubit) :
    ZMod 2 :=
  ∑ v : C.BasisAt (-1), ∑ e' : D.Qubit, φ (v.1, e'.1) * x v * z' e'

lemma phiPair_add (φ : (chainMapComplex C D).ι → ZMod 2) (x y : Cfg (C.BasisAt (-1)))
    (z' : Cfg D.Qubit) : phiPair φ (x + y) z' = phiPair φ x z' + phiPair φ y z' := by
  simp only [phiPair, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- `mX · a` for a cochain `a`. -/
def mdot (mX : Cfg (C.BasisAt (-1))) (a : C.ι → ZMod 2) : ZMod 2 :=
  ∑ v : C.BasisAt (-1), mX v * a v.1

lemma final_eq (φ : (chainMapComplex C D).ι → ZMod 2) (ψa : State (ClusterQ C))
    (hψ : ψa ∈ clusterSpace C) (L : State D.Qubit) (mX : Cfg (C.BasisAt (-1)))
    (mZ : Cfg C.Qubit) (z' : Cfg D.Qubit) :
    measureAncZ mZ (measureAncX mX (surgeryCZ C D φ *ᵥ surgInit ψa L)) z' =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ Fintype.card (C.BasisAt (-1)) * ψa (Sum.elim 0 0) * L z' *
        ∑ x ∈ Finset.univ.filter (fun x => dQ C x = mZ),
          sgn2 (∑ v, mX v * x v + phiPair φ x z') := by
  simp only [measureAncZ, measureAncX, kraus, measZ_eq]
  rw [Finset.sum_eq_single mZ]
  · rw [if_pos rfl, one_mul, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr (by congr; exact Subsingleton.elim _ _) (fun x _ => ?_)
    simp only [surgeryCZ, phaseOp, Matrix.mulVec_diagonal, surgInit, Sum.elim_inl, Sum.elim_inr,
      measX_eq]
    have hψx : ψa (Sum.elim (fun v => x v) fun e => mZ e) = ψa (Sum.elim x mZ) := rfl
    rw [hψx, cluster_char ψa hψ x mZ]
    by_cases h : dQ C x = mZ
    · rw [if_pos h.symm, if_pos h, sgn2_add]
      simp only [phiPair]
      ring
    · rw [if_neg (Ne.symm h), if_neg h]
      ring
  · intro x' _ hx'
    rw [if_neg hx', zero_mul]
  · simp


lemma reindex (x0 : Cfg (C.BasisAt (-1))) (mZ : Cfg C.Qubit) (hx0 : dQ C x0 = mZ)
    (g : Cfg (C.BasisAt (-1)) → ℂ) :
    ∑ x ∈ Finset.univ.filter (fun x => dQ C x = mZ), g x =
      ∑ c ∈ Finset.univ.filter (fun c => dQ C c = 0), g (x0 + c) := by
  refine Finset.sum_nbij' (fun x => x + x0) (fun c => x0 + c) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx' : dQ C x = mZ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [dQ_add, hx', hx0, cfg_add_self]
  · intro c hc
    have hc' : dQ C c = 0 := (Finset.mem_filter.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [dQ_add, hx0, hc', add_zero]
  · intro x _
    show x0 + (x + x0) = x
    rw [add_comm x x0, ← add_assoc, cfg_add_self, zero_add]
  · intro c _
    show x0 + c + x0 = c
    rw [add_comm x0 c, add_assoc, cfg_add_self, add_zero]
  · intro x _
    show g x = g (x0 + (x + x0))
    rw [add_comm x x0, ← add_assoc, cfg_add_self, zero_add]

/-- The restriction of a cochain to `B(C_{-1})`. -/
def toV (a : C.ι → ZMod 2) : Cfg (C.BasisAt (-1)) := fun v => a v.1

lemma ext0_toV (a : C.ι → ZMod 2) (ha : a ∈ C.degSubmodule (-1)) : ext0 C (-1) (toV a) = a := by
  funext x
  by_cases hx : C.deg x = -1
  · exact ext0_apply_q (-1) (toV a) ⟨x, hx⟩
  · rw [ext0_ne (-1) _ x hx, ha x hx]

lemma ext0_cocycle (hC : C.IsChainComplex) (c : Cfg (C.BasisAt (-1))) (hc : dQ C c = 0) :
    ext0 C (-1) c ∈ C.cocycles (-1) := by
  refine Submodule.mem_inf.mpr ⟨fun x hx => ext0_ne (-1) c x hx, LinearMap.mem_ker.mpr ?_⟩
  funext z
  rw [cobd_ext0 hC]
  split_ifs with h
  · have h0 : C.deg z = 0 := by omega
    have := congrFun hc ⟨z, h0⟩
    simp only [dQ, Pi.zero_apply] at this
    exact this
  · rfl

lemma dQ_toV (a : C.ι → ZMod 2) (ha : a ∈ C.cocycles (-1)) : dQ C (toV a) = 0 := by
  funext e
  have h1 : C.cobdMap a e.1 = 0 := by
    rw [LinearMap.mem_ker.mp (Submodule.mem_inf.mp ha).2]
    rfl
  have h2 : C.cobdMap a e.1 = ∑ x, a x * C.bd x e.1 := by
    simp [cobdMap, Matrix.vecMul, dotProduct]
  rw [h2, sum_degj (-1) _ (fun x hx => by rw [(Submodule.mem_inf.mp ha).1 x hx, zero_mul])] at h1
  simp only [dQ, toV, Pi.zero_apply]
  rw [← h1]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  ring

lemma mdot_ext0 (mX c : Cfg (C.BasisAt (-1))) : mdot mX (ext0 C (-1) c) = ∑ v, mX v * c v := by
  simp only [mdot, ext0_apply_q]

lemma phiPair_eq_pair (φ : (chainMapComplex C D).ι → ZMod 2) (c : Cfg (C.BasisAt (-1)))
    (z' : Cfg D.Qubit) : phiPair φ c z' = D.pair (D.ofQ z') (applyMap φ (ext0 C (-1) c)) := by
  simp only [pair, applyMap, toMap, Matrix.mulVec, dotProduct]
  rw [sum_deg0 _ (fun y hy => by rw [ofQ_ne z' y hy, zero_mul])]
  simp only [ofQ_apply_q]
  have : ∀ q : D.Qubit, ∑ x : C.dual.ι, φ (x, q.1) * ext0 C (-1) c x =
      ∑ v : C.BasisAt (-1), φ (v.1, q.1) * c v := by
    intro q
    have := sum_degj (C := C) (-1) (fun x => φ (x, q.1) * ext0 C (-1) c x)
      (fun x hx => by rw [ext0_ne (-1) c x hx, mul_zero])
    simp only [ext0_apply_q] at this
    exact this
  simp only [this, phiPair, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun e _ => ?_))
  ring

lemma applyMap_cobd (φ : (chainMapComplex C D).ι → ZMod 2)
    (hφ : (chainMapComplex C D).bdMap φ = 0) (a : C.ι → ZMod 2) :
    D.bd *ᵥ applyMap φ a = applyMap φ (C.cobdMap a) := by
  have h := ihom_cycle C.dual D φ hφ
  show D.bd *ᵥ (toMap φ *ᵥ a) = toMap φ *ᵥ (C.dual.bd *ᵥ a)
  calc D.bd *ᵥ (toMap φ *ᵥ a) = (D.bd * toMap φ) *ᵥ a := Matrix.mulVec_mulVec _ _ _
    _ = (toMap φ * C.dual.bd) *ᵥ a := congrArg (· *ᵥ a) h
    _ = toMap φ *ᵥ (C.dual.bd *ᵥ a) := (Matrix.mulVec_mulVec _ _ _).symm

lemma pair_xrep_cob (φ : (chainMapComplex C D).ι → ZMod 2)
    (hφ : (chainMapComplex C D).bdMap φ = 0) (LD : LogicalBasis D) (β : Fin LD.k)
    (u : C.ι → ZMod 2) : D.pair (LD.xrep β) (applyMap φ (C.cobdMap u)) = 0 := by
  rw [← applyMap_cobd φ hφ, pair_bd]
  have : D.cobdMap (LD.xrep β) = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp (LD.xrep_mem β)).2
  rw [this]
  simp [pair]

lemma pair_add_left (a b z : D.ι → ZMod 2) : D.pair (a + b) z = D.pair a z + D.pair b z := by
  simp [pair, add_mul, Finset.sum_add_distrib]

lemma phiPair_logical (φ : (chainMapComplex C D).ι → ZMod 2)
    (hφ : (chainMapComplex C D).bdMap φ = 0) (LD : LogicalBasis D) (sD : Fin LD.k → ZMod 2)
    (z' : Cfg D.Qubit) (hz : logState LD sD z' ≠ 0) (a : C.ι → ZMod 2) (ha : C.cobdMap a = 0) :
    D.pair (D.ofQ z') (applyMap φ a) = ∑ β, sD β * D.pair (LD.xrep β) (applyMap φ a) := by
  have hmem : D.ofQ z' - ∑ β, sD β • LD.xrep β ∈ D.coboundaries 0 := by
    by_contra h
    exact hz (by simp only [logState, if_neg h])
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (Submodule.mem_inf.mp hmem).2
  have e : D.ofQ z' = ∑ β, sD β • LD.xrep β + D.cobdMap w := by
    rw [hw]
    abel
  rw [e, pair_add_left]
  have h0 : D.pair (D.cobdMap w) (applyMap φ a) = 0 := by
    rw [← pair_bd, applyMap_cobd φ hφ, ha]
    simp only [pair, applyMap]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    refine mul_eq_zero_of_right _ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero (fun y _ => mul_eq_zero_of_right _ rfl)
  rw [h0, add_zero]
  simp only [pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun β _ => Finset.sum_congr rfl (fun x _ => ?_))
  ring


lemma applyMap_add' (φ : (chainMapComplex C D).ι → ZMod 2) (a b : C.ι → ZMod 2) :
    applyMap φ (a + b) = applyMap φ a + applyMap φ b := Matrix.mulVec_add _ _ _

lemma applyMap_smul' (φ : (chainMapComplex C D).ι → ZMod 2) (t : ZMod 2) (a : C.ι → ZMod 2) :
    applyMap φ (t • a) = t • applyMap φ a := Matrix.mulVec_smul _ _ _

lemma xOp_zero {Q : Type} [Fintype Q] : xOp (0 : Q → ZMod 2) = 1 := by
  ext s t
  simp [xOp, Matrix.one_apply]

/-- The linear functional controlling the character. -/
def Lam (φ : (chainMapComplex C D).ι → ZMod 2) (LD : LogicalBasis D) (sD : Fin LD.k → ZMod 2)
    (mX : Cfg (C.BasisAt (-1))) : (C.ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun a := mdot mX a + ∑ β, sD β * D.pair (LD.xrep β) (applyMap φ a)
  map_add' a b := by
    simp only [applyMap_add']
    simp only [mdot, pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' t a := by
    simp only [applyMap_smul']
    simp only [mdot, pair, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_add]
    congr 1
    · refine Finset.sum_congr rfl (fun _ _ => ?_)
      ring
    · refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
      ring

lemma zmod2_eq_of_add (a b : ZMod 2) (h : a + b = 0) : b = a := by
  rcases zmod2_cases a with ha | ha <;> rcases zmod2_cases b with hb | hb <;> rw [ha, hb] at h ⊢ <;>
    first | rfl | exact absurd h (by decide)

lemma char_cond (hC : C.IsChainComplex) (φ : (chainMapComplex C D).ι → ZMod 2)
    (hφ : (chainMapComplex C D).bdMap φ = 0) (cb : CohomBasis C (-1)) (LD : LogicalBasis D)
    (sD : Fin LD.k → ZMod 2) (z' : Cfg D.Qubit) (hz : logState LD sD z' ≠ 0)
    (mX : Cfg (C.BasisAt (-1))) (hmX : ∀ b ∈ C.coboundaries (-1), mdot mX b = 0) :
    (∀ c ∈ Finset.univ.filter (fun c => dQ C c = 0), ∑ v, mX v * c v + phiPair φ c z' = 0) ↔
      (∀ i, ∑ β, sD β * D.pair (LD.xrep β) (applyMap φ (cb.xrep i)) = mdot mX (cb.xrep i)) := by
  have hℓ : ∀ c, dQ C c = 0 →
      ∑ v, mX v * c v + phiPair φ c z' = Lam φ LD sD mX (ext0 C (-1) c) := by
    intro c hc
    have hcoc := ext0_cocycle hC c hc
    have hcob : C.cobdMap (ext0 C (-1) c) = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hcoc).2
    show _ = mdot mX (ext0 C (-1) c) + _
    rw [mdot_ext0, phiPair_eq_pair, phiPair_logical φ hφ LD sD z' hz _ hcob]
  constructor
  · intro h i
    have hci := cb.rep_mem i
    have hc : dQ C (toV (cb.xrep i)) = 0 := dQ_toV _ hci
    have h1 := h (toV (cb.xrep i)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    rw [hℓ _ hc, ext0_toV _ (Submodule.mem_inf.mp hci).1] at h1
    exact zmod2_eq_of_add _ _ h1
  · intro h c hc
    have hc' : dQ C c = 0 := (Finset.mem_filter.mp hc).2
    rw [hℓ c hc']
    have hle : C.cocycles (-1) ≤ LinearMap.ker (Lam φ LD sD mX) := by
      rw [← cb.span_eq]
      refine sup_le ?_ ?_
      · intro b hb
        rw [LinearMap.mem_ker]
        obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp (Submodule.mem_inf.mp hb).2
        show mdot mX (C.cobdMap u) + _ = 0
        rw [hmX _ hb, zero_add]
        exact Finset.sum_eq_zero (fun β _ => by rw [pair_xrep_cob φ hφ LD β u, mul_zero])
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        show mdot mX (cb.xrep i) + _ = 0
        rw [h i]
        rcases zmod2_cases (mdot mX (cb.xrep i)) with h1 | h1 <;> rw [h1] <;> decide
    exact LinearMap.mem_ker.mp (hle (ext0_cocycle hC c hc'))

lemma mulVec_mul' {Q : Type} [Fintype Q] (i1 i2 : Fintype (Cfg Q)) (M N : Op Q) (v : State Q) :
    @Matrix.mulVec _ _ ℂ _ i1 (@HMul.hMul (Op Q) (Op Q) (Matrix (Cfg Q) (Cfg Q) ℂ)
      (@instHMulOfFintypeOfMulOfAddCommMonoid (Cfg Q) (Cfg Q) (Cfg Q) ℂ i2 Complex.instMul
        Complex.instAddCommMonoid) M N) v =
      @Matrix.mulVec _ _ ℂ _ i1 M (@Matrix.mulVec _ _ ℂ _ i1 N v) := by
  have : i2 = i1 := Subsingleton.elim _ _
  subst this
  exact (Matrix.mulVec_mulVec v M N).symm

lemma pauli_apply (b : D.Qubit → ZMod 2) (Φ : State D.Qubit) (z' : Cfg D.Qubit) :
    (pauliOp 0 b *ᵥ Φ) z' = sgn2 (dot b z') * Φ z' := by
  unfold pauliOp
  rw [mulVec_mul', xOp_mulVec', add_zero, zOp_mulVec']

end Main

section PA
lemma pauli_apply' {Q : Type} [Fintype Q] (inst : Fintype (Cfg Q)) (a b : Q → ZMod 2)
    (Φ : State Q) (y : Cfg Q) :
    @Matrix.mulVec _ _ ℂ _ inst (pauliOp a b) Φ y = sgn2 (dot b (y + a)) * Φ (y + a) := by
  unfold pauliOp
  rw [mulVec_mul', xOp_mulVec', zOp_mulVec']

end PA

end CM8

namespace CM15

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma cfg_add_self {Q : Type} (a : Q → ZMod 2) : a + a = 0 := by
  funext q
  have : ∀ x : ZMod 2, x + x = 0 := by decide
  simp [this]

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_cases x with rfl | rfl <;> decide

lemma mem_codeSpaceOf {Q : Type} [Fintype Q] (Zc Xc : Set (Q → ZMod 2)) (ψ : State Q) :
    ψ ∈ codeSpaceOf Zc Xc ↔ (∀ z ∈ Zc, zOp z *ᵥ ψ = ψ) ∧ (∀ x ∈ Xc, xOp x *ᵥ ψ = ψ) := by
  simp [codeSpaceOf, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

lemma sgn2_eq_one {t : ZMod 2} (h : sgn2 t = 1) : t = 0 := by
  by_contra ht
  simp only [sgn2, if_neg ht] at h
  norm_num at h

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

lemma pair_bd (b u : X.ι → ZMod 2) : X.pair b (X.bd *ᵥ u) = X.pair (X.cobdMap b) u := by
  simp only [pair, cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => ?_))
  ring


end Single

/-- The boundary of a chain of `[X, Y]`, evaluated. -/
lemma bdMap_ihom (X Y : F2Complex) (Q : (ihom X Y).ι → ZMod 2) (x : X.ι) (y : Y.ι) :
    (ihom X Y).bdMap Q ((x, y) : X.ι × Y.ι) =
      ∑ m, Y.bd y m * Q (x, m) + ∑ m, X.bd m x * Q (m, y) := by
  change ∑ p : X.ι × Y.ι, (ihom X Y).bd ((x, y) : X.ι × Y.ι) p * Q p = _
  simp only [ihom_bd_apply', add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type]
  congr 1
  · rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      exact Finset.sum_eq_zero (fun m _ => by simp [Ne.symm hb])
    · simp
  · refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp

section Main

variable (C D : F2Complex)

/-- In a joint code state, the blocks are cocycles. -/
lemma pair_cocycles (hC : C.IsChainComplex) (hD : D.IsChainComplex)
    (v : State (C.Qubit ⊕ D.Qubit)) (hv : v ∈ pairCodeSpace C D) (y : Cfg (C.Qubit ⊕ D.Qubit))
    (hy : v y ≠ 0) :
    (∀ m : C.ι, ∑ e : C.Qubit, C.bd e.1 m * y (Sum.inl e) = 0) ∧
      (∀ m : D.ι, ∑ e : D.Qubit, D.bd e.1 m * y (Sum.inr e) = 0) := by
  rw [pairCodeSpace, mem_codeSpaceOf] at hv
  obtain ⟨hZ, _⟩ := hv
  have hZ' : ∀ z ∈ (fun u => Sum.elim u (0 : D.Qubit → ZMod 2)) '' C.zChecks ∪
      (fun u => Sum.elim (0 : C.Qubit → ZMod 2) u) '' D.zChecks, dot z y = 0 := by
    intro z hz
    have h1 := congrFun (hZ z hz) y
    rw [zOp_mulVec'] at h1
    exact sgn2_eq_one (mul_right_cancel₀ hy (h1.trans (one_mul _).symm))
  constructor
  · intro m
    by_cases hm : C.deg m = 1
    · have h := hZ' (Sum.elim (C.toQ (C.bdMap (C.basisVec m))) (0 : D.Qubit → ZMod 2))
        (Or.inl ⟨_, ⟨m, hm, rfl⟩, rfl⟩)
      simp only [dot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      simp only [toQ, bdMap, basisVec, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
        Matrix.col_apply]
    · refine Finset.sum_eq_zero (fun e _ => ?_)
      have : C.bd e.1 m = 0 := by
        by_contra h
        have := hC.1 _ _ h
        rw [e.2] at this
        exact hm (by omega)
      rw [this, zero_mul]
  · intro m
    by_cases hm : D.deg m = 1
    · have h := hZ' (Sum.elim (0 : C.Qubit → ZMod 2) (D.toQ (D.bdMap (D.basisVec m))))
        (Or.inr ⟨_, ⟨m, hm, rfl⟩, rfl⟩)
      simp only [dot, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add] at h
      rw [← h]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      simp only [toQ, bdMap, basisVec, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
        Matrix.col_apply]
    · refine Finset.sum_eq_zero (fun e _ => ?_)
      have : D.bd e.1 m = 0 := by
        by_contra h
        have := hD.1 _ _ h
        rw [e.2] at this
        exact hm (by omega)
      rw [this, zero_mul]

lemma cz_hom_inv (hC : C.IsChainComplex) (hD : D.IsChainComplex)
    (φ ψ : (chainMapComplex C D).ι → ZMod 2) (hb : φ - ψ ∈ (chainMapComplex C D).boundaries 0)
    (v : State (C.Qubit ⊕ D.Qubit)) (hv : v ∈ pairCodeSpace C D) :
    czGate C D φ *ᵥ v = czGate C D ψ *ᵥ v := by
  obtain ⟨_, Q, hQ⟩ := Submodule.mem_inf.mp hb
  funext y
  simp only [czGate, phaseOp, Matrix.mulVec_diagonal]
  by_cases hy : v y = 0
  · rw [hy, mul_zero, mul_zero]
  · congr 2
    obtain ⟨hcC, hcD⟩ := pair_cocycles C D hC hD v hv y hy
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have e1 : ∀ (e : C.Qubit) (e' : D.Qubit), φ (e.1, e'.1) - ψ (e.1, e'.1) =
        ∑ m, D.bd e'.1 m * Q (e.1, m) + ∑ m, C.bd e.1 m * Q (m, e'.1) := by
      intro e e'
      have h := bdMap_ihom C.dual D Q e.1 e'.1
      have h' : (φ - ψ) (e.1, e'.1) = _ := (congrFun hQ (e.1, e'.1)).symm.trans h
      exact h'
    have e2 : ∀ e : C.Qubit, (∑ e' : D.Qubit, φ (e.1, e'.1) * y (Sum.inl e) * y (Sum.inr e')) -
        ∑ e' : D.Qubit, ψ (e.1, e'.1) * y (Sum.inl e) * y (Sum.inr e') =
        ∑ e' : D.Qubit, (∑ m, D.bd e'.1 m * Q (e.1, m) + ∑ m, C.bd e.1 m * Q (m, e'.1)) *
          y (Sum.inl e) * y (Sum.inr e') := by
      intro e
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun e' _ => ?_)
      rw [← e1]
      ring
    rw [Finset.sum_congr rfl (fun e _ => e2 e)]
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    have t1 : ∑ e : C.Qubit, ∑ e' : D.Qubit, ∑ m, D.bd e'.1 m * Q (e.1, m) * y (Sum.inl e) *
        y (Sum.inr e') = 0 := by
      refine Finset.sum_eq_zero (fun e _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun m _ => ?_)
      have := hcD m
      calc ∑ e' : D.Qubit, D.bd e'.1 m * Q (e.1, m) * y (Sum.inl e) * y (Sum.inr e')
          = (∑ e' : D.Qubit, D.bd e'.1 m * y (Sum.inr e')) * (Q (e.1, m) * y (Sum.inl e)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun e' _ => ?_)
            ring
        _ = 0 := by rw [this, zero_mul]
    have t2 : ∑ e : C.Qubit, ∑ e' : D.Qubit, ∑ m, C.bd e.1 m * Q (m, e'.1) * y (Sum.inl e) *
        y (Sum.inr e') = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun e' _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun m _ => ?_)
      have := hcC m
      calc ∑ e : C.Qubit, C.bd e.1 m * Q (m, e'.1) * y (Sum.inl e) * y (Sum.inr e')
          = (∑ e : C.Qubit, C.bd e.1 m * y (Sum.inl e)) * (Q (m, e'.1) * y (Sum.inr e')) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun e _ => ?_)
            ring
        _ = 0 := by rw [this, zero_mul]
    rw [t1, t2, add_zero]


lemma applyMap_bd (Q : (chainMapComplex C D).ι → ZMod 2) (c : C.ι → ZMod 2)
    (hc : C.cobdMap c = 0) :
    applyMap ((chainMapComplex C D).bdMap Q) c = D.bd *ᵥ applyMap Q c := by
  funext y
  have hcm : ∀ m : C.ι, ∑ x : C.ι, C.bd x m * c x = 0 := by
    intro m
    have := congrFun hc m
    simp only [cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Pi.zero_apply] at this
    exact this
  have h1 : applyMap ((chainMapComplex C D).bdMap Q) c y =
      ∑ x : C.ι, (∑ m, D.bd y m * Q (x, m) + ∑ m, C.bd x m * Q (m, y)) * c x := by
    show ∑ x : C.ι, (ihom C.dual D).bdMap Q (x, y) * c x = _
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact congrArg (· * c x) (bdMap_ihom C.dual D Q x y)
  rw [h1]
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  have h2 : ∑ x : C.ι, ∑ m : C.ι, C.bd x m * Q (m, y) * c x = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun m _ => ?_)
    calc ∑ x : C.ι, C.bd x m * Q (m, y) * c x = (∑ x : C.ι, C.bd x m * c x) * Q (m, y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          ring
      _ = 0 := by rw [hcm m, zero_mul]
  rw [h2, add_zero]
  show _ = ∑ m, D.bd y m * ∑ x : C.ι, Q (x, m) * c x
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun x _ => ?_))
  ring

lemma meas_hom_inv (φ ψ : (chainMapComplex C D).ι → ZMod 2)
    (hb : φ - ψ ∈ (chainMapComplex C D).boundaries (-1)) (cb : CohomBasis C (-1))
    (LD : LogicalBasis D) (i : Fin cb.k) (β : Fin LD.k) :
    D.pair (LD.xrep β) (applyMap φ (cb.xrep i)) = D.pair (LD.xrep β) (applyMap ψ (cb.xrep i)) := by
  obtain ⟨_, Q, hQ⟩ := Submodule.mem_inf.mp hb
  have hc : C.cobdMap (cb.xrep i) = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp (cb.rep_mem i)).2
  have h1 : applyMap φ (cb.xrep i) - applyMap ψ (cb.xrep i) =
      D.bd *ᵥ applyMap Q (cb.xrep i) := by
    rw [← applyMap_bd C D Q _ hc]
    have hQ' : (chainMapComplex C D).bdMap Q = φ - ψ := hQ
    rw [hQ']
    funext y
    simp only [applyMap, Pi.sub_apply, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    show _ = (φ (x, y) - ψ (x, y)) * _
    simp only [toMap]
    ring
  have h2 : D.pair (LD.xrep β) (D.bd *ᵥ applyMap Q (cb.xrep i)) = 0 := by
    rw [pair_bd]
    have : D.cobdMap (LD.xrep β) = 0 :=
      LinearMap.mem_ker.mp (Submodule.mem_inf.mp (LD.xrep_mem β)).2
    rw [this]
    simp [pair]
  rw [← h1] at h2
  have h3 : D.pair (LD.xrep β) (applyMap φ (cb.xrep i) - applyMap ψ (cb.xrep i)) =
      D.pair (LD.xrep β) (applyMap φ (cb.xrep i)) - D.pair (LD.xrep β) (applyMap ψ (cb.xrep i)) := by
    simp [pair, mul_sub, Finset.sum_sub_distrib]
  rw [h3] at h2
  exact sub_eq_zero.mp h2

/-- The chain realising a `CZ` pattern. -/
def czChain (LC : LogicalBasis C) (LD : LogicalBasis D) (T : Fin LD.k → Fin LC.k → ZMod 2) :
    (chainMapComplex C D).ι → ZMod 2 :=
  fun p => ∑ α, ∑ β, T β α * LC.zrep α p.1 * LD.zrep β p.2

lemma zrep_bd' (X : F2Complex) (L : LogicalBasis X) (α : Fin L.k) (y : X.ι) :
    ∑ m, X.bd y m * L.zrep α m = 0 := by
  have := congrFun (LinearMap.mem_ker.mp (Submodule.mem_inf.mp (L.zrep_mem α)).2) y
  simp only [bdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at this
  exact this

lemma czChain_mem (LC : LogicalBasis C) (LD : LogicalBasis D) (T : Fin LD.k → Fin LC.k → ZMod 2) :
    czChain C D LC LD T ∈ (chainMapComplex C D).cycles 0 := by
  refine Submodule.mem_inf.mpr ⟨fun p hp => ?_, LinearMap.mem_ker.mpr ?_⟩
  · simp only [czChain]
    refine Finset.sum_eq_zero (fun α _ => Finset.sum_eq_zero (fun β _ => ?_))
    have hz1 := (Submodule.mem_inf.mp (LC.zrep_mem α)).1
    have hz2 := (Submodule.mem_inf.mp (LD.zrep_mem β)).1
    by_cases h1 : C.deg p.1 = 0
    · have h2 : D.deg p.2 ≠ 0 := by
        intro h2
        apply hp
        show D.deg p.2 - -C.deg p.1 = 0
        rw [h1, h2]
        rfl
      rw [hz2 p.2 h2, mul_zero]
    · rw [hz1 p.1 h1, mul_zero, zero_mul]
  · funext p
    obtain ⟨x, y⟩ := p
    have h := bdMap_ihom C.dual D (czChain C D LC LD T) x y
    refine h.trans ?_
    show ∑ m, D.bd y m * czChain C D LC LD T (x, m) +
      ∑ m : C.ι, C.bd x m * czChain C D LC LD T (m, y) = 0
    simp only [czChain, Finset.mul_sum]
    have t1 : ∑ m, ∑ α, ∑ β, D.bd y m * (T β α * LC.zrep α x * LD.zrep β m) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun α _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun β _ => ?_)
      have := zrep_bd' D LD β y
      calc ∑ m, D.bd y m * (T β α * LC.zrep α x * LD.zrep β m)
          = (∑ m, D.bd y m * LD.zrep β m) * (T β α * LC.zrep α x) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            ring
        _ = 0 := by rw [this, zero_mul]
    have t2 : ∑ m : C.ι, ∑ α, ∑ β, C.bd x m * (T β α * LC.zrep α m * LD.zrep β y) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun α _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun β _ => ?_)
      have := zrep_bd' C LC α x
      calc ∑ m : C.ι, C.bd x m * (T β α * LC.zrep α m * LD.zrep β y)
          = (∑ m, C.bd x m * LC.zrep α m) * (T β α * LD.zrep β y) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            ring
        _ = 0 := by rw [this, zero_mul]
    rw [t1, t2, add_zero]

lemma pair_comm' (X : F2Complex) (a b : X.ι → ZMod 2) : X.pair a b = X.pair b a := by
  simp only [pair, mul_comm]

lemma logCZ_czChain (LC : LogicalBasis C) (LD : LogicalBasis D) (T : Fin LD.k → Fin LC.k → ZMod 2) :
    ∀ β α, logCZ LC LD (czChain C D LC LD T) β α = T β α := by
  intro β α
  have h1 : applyMap (czChain C D LC LD T) (LC.xrep α) = ∑ β', T β' α • LD.zrep β' := by
    funext y
    show ∑ x : C.ι, (∑ α', ∑ β', T β' α' * LC.zrep α' x * LD.zrep β' y) * LC.xrep α x = _
    simp only [Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have : ∀ α' : Fin LC.k, ∑ x : C.ι, ∑ β', T β' α' * LC.zrep α' x * LD.zrep β' y * LC.xrep α x =
        ∑ β', T β' α' * LD.zrep β' y * C.pair (LC.xrep α) (LC.zrep α') := by
      intro α'
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun β' _ => ?_)
      simp only [pair, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      ring
    simp only [this, LC.dual]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun β' _ => ?_)
    rw [Finset.sum_eq_single α]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), mul_zero]
    · simp
  show D.pair (LD.xrep β) (applyMap (czChain C D LC LD T) (LC.xrep α)) = _
  rw [h1]
  simp only [pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ β' : Fin LD.k, ∑ x : D.ι, LD.xrep β x * (T β' α * LD.zrep β' x) =
      T β' α * D.pair (LD.xrep β) (LD.zrep β') := by
    intro β'
    simp only [pair, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  simp only [this, LD.dual]
  rw [Finset.sum_eq_single β]
  · simp
  · intro b _ hb
    rw [if_neg (Ne.symm hb), mul_zero]
  · simp


/-! ### Dual cycles for a cohomology basis -/

/-- A `(-1)`-cochain orthogonal to all `(-1)`-cycles is a coboundary. -/
lemma perp_cyc (hC : C.IsChainComplex) (c : C.ι → ZMod 2) (hc : c ∈ C.degSubmodule (-1))
    (h : ∀ z ∈ C.cycles (-1), C.pair c z = 0) : c ∈ C.coboundaries (-1) := by
  set T : ({x : C.ι // C.deg x = -2} → ZMod 2) →ₗ[ZMod 2] ({x : C.ι // C.deg x = -1} → ZMod 2) :=
    { toFun := fun u v => ∑ w : {x : C.ι // C.deg x = -2}, C.bd w.1 v.1 * u w
      map_add' := fun a b => by
        funext v
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun t a => by
        funext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => ?_)
        ring } with hT
  set cV : {x : C.ι // C.deg x = -1} → ZMod 2 := fun v => c v.1 with hcV
  by_cases hmem : cV ∈ LinearMap.range T
  · obtain ⟨u, hu⟩ := hmem
    set U : C.ι → ZMod 2 := fun x => if h : C.deg x = -2 then u ⟨x, h⟩ else 0 with hU
    refine Submodule.mem_inf.mpr ⟨hc, ⟨U, ?_⟩⟩
    funext x
    have h1 : C.cobdMap U x = ∑ y, C.bd y x * U y := by
      simp only [cobdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [h1]
    have h2 : ∑ y, C.bd y x * U y = ∑ w : {x : C.ι // C.deg x = -2}, C.bd w.1 x * u w := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun y => C.deg y = -2))
        (fun y _ hy => by
          have : C.deg y ≠ -2 := by simpa using hy
          simp [hU, this])]
      rw [Finset.sum_subtype (p := fun y => C.deg y = -2) (Finset.univ.filter fun y => C.deg y = -2)
        (by simp)]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      simp [hU, w.2]
    rw [h2]
    by_cases hx : C.deg x = -1
    · have := congrFun hu ⟨x, hx⟩
      simp only [hT, LinearMap.coe_mk, AddHom.coe_mk, hcV] at this
      exact this
    · rw [hc x hx]
      refine Finset.sum_eq_zero (fun w _ => ?_)
      have : C.bd w.1 x = 0 := by
        by_contra hne
        have := hC.1 _ _ hne
        rw [w.2] at this
        exact hx (by omega)
      rw [this, zero_mul]
  · exfalso
    obtain ⟨f, hf, hfb⟩ := Submodule.exists_le_ker_of_notMem hmem
    set zv : {x : C.ι // C.deg x = -1} → ZMod 2 := fun v => f (Pi.single v 1) with hzv
    have hfexp : ∀ y : {x : C.ι // C.deg x = -1} → ZMod 2, f y = ∑ v, zv v * y v := by
      intro y
      have hy : y = ∑ v, y v • (Pi.single v 1 : {x : C.ι // C.deg x = -1} → ZMod 2) := by
        funext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hb
          rw [Pi.single_eq_of_ne (Ne.symm hb), mul_zero]
        · simp
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [map_smul, smul_eq_mul, mul_comm]
    set Z : C.ι → ZMod 2 := fun x => if h : C.deg x = -1 then zv ⟨x, h⟩ else 0 with hZ
    have hZcyc : Z ∈ C.cycles (-1) := by
      refine Submodule.mem_inf.mpr ⟨fun x hx => by simp [hZ, hx], LinearMap.mem_ker.mpr ?_⟩
      funext x
      have h1 : C.bdMap Z x = ∑ y, C.bd x y * Z y := by
        simp only [bdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      rw [h1, Pi.zero_apply]
      have h2 : ∑ y, C.bd x y * Z y = ∑ v : {x : C.ι // C.deg x = -1}, C.bd x v.1 * zv v := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun y => C.deg y = -1))
          (fun y _ hy => by
            have : C.deg y ≠ -1 := by simpa using hy
            simp [hZ, this])]
        rw [Finset.sum_subtype (p := fun y => C.deg y = -1) (Finset.univ.filter fun y => C.deg y = -1)
          (by simp)]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        simp [hZ, v.2]
      rw [h2]
      by_cases hx : C.deg x = -2
      · have h3 := hfb (LinearMap.mem_range_self T (Pi.single ⟨x, hx⟩ 1))
        rw [LinearMap.mem_ker, hfexp] at h3
        rw [← h3]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        simp only [hT, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single ⟨x, hx⟩]
        · simp only [Pi.single_eq_same, mul_one]
          ring
        · intro b _ hb
          rw [Pi.single_eq_of_ne hb, mul_zero]
        · simp
      · refine Finset.sum_eq_zero (fun v _ => ?_)
        have : C.bd x v.1 = 0 := by
          by_contra hne
          have := hC.1 _ _ hne
          rw [v.2] at this
          exact hx (by omega)
        rw [this, zero_mul]
    have h4 := h Z hZcyc
    apply hf
    rw [hfexp]
    rw [← h4]
    simp only [pair]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun y => C.deg y = -1))
      (fun y _ hy => by
        have : C.deg y ≠ -1 := by simpa using hy
        simp [hZ, this])]
    rw [Finset.sum_subtype (p := fun y => C.deg y = -1) (Finset.univ.filter fun y => C.deg y = -1)
      (by simp)]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    simp [hZ, v.2, hcV]
    ring


lemma dual_cycles (hC : C.IsChainComplex) (cb : CohomBasis C (-1)) (j : Fin cb.k) :
    ∃ z ∈ C.cycles (-1), ∀ i, C.pair (cb.xrep i) z = if i = j then 1 else 0 := by
  set Θ : (C.cycles (-1)) →ₗ[ZMod 2] (Fin cb.k → ZMod 2) :=
    { toFun := fun z i => C.pair (cb.xrep i) z.1
      map_add' := fun a b => by
        funext i
        simp [pair, mul_add, Finset.sum_add_distrib]
      map_smul' := fun t a => by
        funext i
        simp only [pair, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => ?_)
        ring } with hΘ
  by_cases hmem : (Pi.single j 1 : Fin cb.k → ZMod 2) ∈ LinearMap.range Θ
  · obtain ⟨z, hz⟩ := hmem
    refine ⟨z.1, z.2, fun i => ?_⟩
    have := congrFun hz i
    simp only [hΘ, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this, Pi.single_apply]
  · exfalso
    obtain ⟨f, hf, hfb⟩ := Submodule.exists_le_ker_of_notMem hmem
    set t : Fin cb.k → ZMod 2 := fun i => f (Pi.single i 1) with ht
    have hfexp : ∀ y : Fin cb.k → ZMod 2, f y = ∑ i, t i * y i := by
      intro y
      have hy : y = ∑ i, y i • (Pi.single i 1 : Fin cb.k → ZMod 2) := by
        funext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hb
          rw [Pi.single_eq_of_ne (Ne.symm hb), mul_zero]
        · simp
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul, smul_eq_mul, mul_comm]
    have hperp : ∀ z ∈ C.cycles (-1), C.pair (∑ i, t i • cb.xrep i) z = 0 := by
      intro z hz
      have h1 := hfb (LinearMap.mem_range_self Θ ⟨z, hz⟩)
      rw [LinearMap.mem_ker, hfexp] at h1
      rw [← h1]
      simp only [hΘ, LinearMap.coe_mk, AddHom.coe_mk, pair, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun x _ => ?_))
      ring
    have hdeg : (∑ i, t i • cb.xrep i) ∈ C.degSubmodule (-1) :=
      Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.mem_inf.mp (cb.rep_mem i)).1)
    have hcob := perp_cyc C hC _ hdeg hperp
    have ht0 := cb.indep t hcob
    apply hf
    rw [hfexp, ht0]
    simp

lemma span_family (LD : LogicalBasis D) (r : ℕ) (v : Fin r → Fin LD.k → ZMod 2) (k : ℕ)
    (hd : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) ≤ k) :
    ∃ w : Fin k → Fin LD.k → ZMod 2, ∀ s : Fin LD.k → ZMod 2,
      (∀ i, ∑ β, s β * w i β = 0) ↔ (∀ i, ∑ β, v i β * s β = 0) := by
  set S := Submodule.span (ZMod 2) (Set.range v) with hS
  set bS := Module.finBasis (ZMod 2) S with hbS
  set w : Fin k → Fin LD.k → ZMod 2 := fun i =>
    if h : i.val < Module.finrank (ZMod 2) S then ((bS ⟨i.val, h⟩ : S) : Fin LD.k → ZMod 2) else 0
    with hw
  refine ⟨w, fun s => ?_⟩
  set ℓ : (Fin LD.k → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u => ∑ β, u β * s β
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun t a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun _ _ => ?_)
        ring } with hℓ
  have hwS : ∀ i, w i ∈ S := by
    intro i
    simp only [hw]
    split_ifs with h
    · exact (bS ⟨i.val, h⟩).2
    · exact S.zero_mem
  constructor
  · intro hws i
    have hb : ∀ j : Fin (Module.finrank (ZMod 2) S), ℓ (bS j) = 0 := by
      intro j
      have hj : j.val < k := lt_of_lt_of_le j.2 hd
      have := hws ⟨j.val, hj⟩
      simp only [hw, dif_pos j.2] at this
      simp only [hℓ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← this]
      refine Finset.sum_congr rfl (fun β _ => ?_)
      rw [mul_comm]
    have hvS : v i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hrep := bS.sum_repr ⟨v i, hvS⟩
    have h2 : ℓ (v i) = 0 := by
      have : v i = ∑ j, bS.repr ⟨v i, hvS⟩ j • ((bS j : S) : Fin LD.k → ZMod 2) := by
        have := congrArg Subtype.val hrep
        rw [Submodule.coe_sum] at this
        simp only [Submodule.coe_smul] at this
        exact this.symm
      rw [this, map_sum]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [map_smul, hb j, smul_zero]
    exact h2
  · intro hv i
    have hle : S ≤ LinearMap.ker ℓ := by
      rw [hS, Submodule.span_le]
      rintro _ ⟨i', rfl⟩
      exact hv i'
    have := hle (hwS i)
    rw [LinearMap.mem_ker] at this
    simp only [hℓ, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun β _ => ?_)
    rw [mul_comm]

/-- The chain realising a measurement pattern. -/
def measChain (LD : LogicalBasis D) {k : ℕ} (z : Fin k → C.ι → ZMod 2)
    (w : Fin k → Fin LD.k → ZMod 2) : (chainMapComplex C D).ι → ZMod 2 :=
  fun p => ∑ j, ∑ β, w j β * z j p.1 * LD.zrep β p.2

lemma measChain_mem (LD : LogicalBasis D) {k : ℕ} (z : Fin k → C.ι → ZMod 2)
    (w : Fin k → Fin LD.k → ZMod 2) (hz : ∀ j, z j ∈ C.cycles (-1)) :
    measChain C D LD z w ∈ (chainMapComplex C D).cycles (-1) := by
  refine Submodule.mem_inf.mpr ⟨fun p hp => ?_, LinearMap.mem_ker.mpr ?_⟩
  · simp only [measChain]
    refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun β _ => ?_))
    have hz1 := (Submodule.mem_inf.mp (hz j)).1
    have hz2 := (Submodule.mem_inf.mp (LD.zrep_mem β)).1
    by_cases h1 : C.deg p.1 = -1
    · have h2 : D.deg p.2 ≠ 0 := by
        intro h2
        apply hp
        show D.deg p.2 - -C.deg p.1 = -1
        rw [h1, h2]
        rfl
      rw [hz2 p.2 h2, mul_zero]
    · rw [hz1 p.1 h1, mul_zero, zero_mul]
  · funext p
    obtain ⟨x, y⟩ := p
    have h := bdMap_ihom C.dual D (measChain C D LD z w) x y
    refine h.trans ?_
    show ∑ m, D.bd y m * measChain C D LD z w (x, m) +
      ∑ m : C.ι, C.bd x m * measChain C D LD z w (m, y) = 0
    simp only [measChain, Finset.mul_sum]
    have t1 : ∑ m, ∑ j, ∑ β, D.bd y m * (w j β * z j x * LD.zrep β m) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun β _ => ?_)
      have := zrep_bd' D LD β y
      calc ∑ m, D.bd y m * (w j β * z j x * LD.zrep β m)
          = (∑ m, D.bd y m * LD.zrep β m) * (w j β * z j x) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            ring
        _ = 0 := by rw [this, zero_mul]
    have t2 : ∑ m : C.ι, ∑ j, ∑ β, C.bd x m * (w j β * z j m * LD.zrep β y) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun β _ => ?_)
      have : ∑ m, C.bd x m * z j m = 0 := by
        have := congrFun (LinearMap.mem_ker.mp (Submodule.mem_inf.mp (hz j)).2) x
        simp only [bdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at this
        exact this
      calc ∑ m : C.ι, C.bd x m * (w j β * z j m * LD.zrep β y)
          = (∑ m, C.bd x m * z j m) * (w j β * LD.zrep β y) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            ring
        _ = 0 := by rw [this, zero_mul]
    rw [t1, t2, add_zero]

lemma measChain_pair (LD : LogicalBasis D) (cb : CohomBasis C (-1)) (z : Fin cb.k → C.ι → ZMod 2)
    (w : Fin cb.k → Fin LD.k → ZMod 2)
    (hdual : ∀ i j, C.pair (cb.xrep i) (z j) = if i = j then 1 else 0) (i : Fin cb.k)
    (β : Fin LD.k) :
    D.pair (LD.xrep β) (applyMap (measChain C D LD z w) (cb.xrep i)) = w i β := by
  have h1 : applyMap (measChain C D LD z w) (cb.xrep i) = ∑ β', w i β' • LD.zrep β' := by
    funext y
    show ∑ x : C.ι, (∑ j, ∑ β', w j β' * z j x * LD.zrep β' y) * cb.xrep i x = _
    simp only [Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have : ∀ j : Fin cb.k, ∑ x : C.ι, ∑ β', w j β' * z j x * LD.zrep β' y * cb.xrep i x =
        ∑ β', w j β' * LD.zrep β' y * C.pair (cb.xrep i) (z j) := by
      intro j
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun β' _ => ?_)
      simp only [pair, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      ring
    simp only [this, hdual]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun β' _ => ?_)
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), mul_zero]
    · simp
  rw [h1]
  simp only [pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ β' : Fin LD.k, ∑ x : D.ι, LD.xrep β x * (w i β' * LD.zrep β' x) =
      w i β' * D.pair (LD.xrep β) (LD.zrep β') := by
    intro β'
    simp only [pair, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  simp only [this, LD.dual]
  rw [Finset.sum_eq_single β]
  · simp
  · intro b _ hb
    rw [if_neg (Ne.symm hb), mul_zero]
  · simp

end Main

end CM15

namespace CM23

section Main

variable (n : ℕ) (C : Fin (n + 2) → F2Complex)

/-- The surgery phase on the other codes, `Σ_v x_v T_{φ_v}(ȳ)`. -/
def Gfun (φ : (iterHom (n + 1) C).ι → ZMod 2) (x : Cfg ((C (Fin.last (n + 1))).BasisAt (-1)))
    (y : Cfg (JQ fun j : Fin (n + 1) => C j.castSucc)) : ZMod 2 :=
  ∑ v, x v * CM22.Tf n (fun j : Fin (n + 1) => C j.castSucc) (fun r => φ (v.1, r))
    (fun j => cfgExt y j)

lemma final23 (φ : (iterHom (n + 1) C).ι → ZMod 2) (ψa : State (ClusterQ (C (Fin.last (n + 1)))))
    (hψ : ψa ∈ clusterSpace (C (Fin.last (n + 1)))) (L : State (JQ fun j : Fin (n + 1) => C j.castSucc))
    (mX : Cfg ((C (Fin.last (n + 1))).BasisAt (-1))) (mZ : Cfg (C (Fin.last (n + 1))).Qubit)
    (y : Cfg (JQ fun j : Fin (n + 1) => C j.castSucc)) :
    measureAncZ mZ (measureAncX mX (surgeryMCZ n C φ *ᵥ surgInit ψa L)) y =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ Fintype.card ((C (Fin.last (n + 1))).BasisAt (-1)) *
        ψa (Sum.elim 0 0) * L y *
        ∑ x ∈ Finset.univ.filter (fun x => CM8.dQ (C (Fin.last (n + 1))) x = mZ),
          sgn2 (∑ v, mX v * x v + Gfun n C φ x y) := by
  simp only [measureAncZ, measureAncX, kraus, CM8.measZ_eq]
  rw [Finset.sum_eq_single mZ]
  · rw [if_pos rfl, one_mul, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr (by congr; exact Subsingleton.elim _ _) (fun x _ => ?_)
    simp only [surgeryMCZ, phaseOp, Matrix.mulVec_diagonal, surgInit, Sum.elim_inl, Sum.elim_inr,
      CM8.measX_eq]
    have hph : (∑ v : (C (Fin.last (n + 1))).BasisAt (-1), x v *
        ∑ r, physTensor n (fun j : Fin (n + 1) => C j.castSucc) (fun r' => φ (v.1, r')) r *
          ∏ j, cfgExt (fun p => y p) j (tupleOf n (fun j : Fin (n + 1) => C j.castSucc) r j)) =
        Gfun n C φ x y := by
      unfold Gfun
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [CM22.phase_eq]
    rw [hph]
    have hψx : ψa (Sum.elim (fun v => x v) fun e => mZ e) = ψa (Sum.elim x mZ) := rfl
    rw [hψx, CM8.cluster_char ψa hψ x mZ]
    by_cases h : CM8.dQ (C (Fin.last (n + 1))) x = mZ
    · rw [if_pos h.symm, if_pos h, CM8.sgn2_add]
      ring
    · rw [if_neg (Ne.symm h), if_neg h]
      ring
  · intro x' _ hx'
    rw [if_neg hx', zero_mul]
  · simp


lemma Gfun_eq (φ : (iterHom (n + 1) C).ι → ZMod 2) (x : Cfg ((C (Fin.last (n + 1))).BasisAt (-1)))
    (y : Cfg (JQ fun j : Fin (n + 1) => C j.castSucc)) :
    Gfun n C φ x y = CM22.Tf n (fun j : Fin (n + 1) => C j.castSucc)
      (applyMap (X := (C (Fin.last (n + 1))).dual) (Y := iterHom n fun j : Fin (n + 1) => C j.castSucc)
        φ (CM8.ext0 (C (Fin.last (n + 1))) (-1) x)) (fun j => cfgExt y j) := by
  unfold Gfun CM22.Tf
  simp only [pair, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have h : applyMap (X := (C (Fin.last (n + 1))).dual)
      (Y := iterHom n fun j : Fin (n + 1) => C j.castSucc) φ
      (CM8.ext0 (C (Fin.last (n + 1))) (-1) x) r =
      ∑ v : (C (Fin.last (n + 1))).BasisAt (-1), φ (v.1, r) * x v := by
    show ∑ x' : (C (Fin.last (n + 1))).ι, φ (x', r) * CM8.ext0 (C (Fin.last (n + 1))) (-1) x x' = _
    have := CM8.sum_degj (C := C (Fin.last (n + 1))) (-1)
      (fun x' => φ (x', r) * CM8.ext0 (C (Fin.last (n + 1))) (-1) x x')
      (fun x' hx' => by rw [CM8.ext0_ne (-1) x x' hx', mul_zero])
    rw [this]
    simp only [CM8.ext0_apply_q]
  rw [h, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  ring

lemma applyMap_cobd23 (X Y : F2Complex) (φ : (ihom X Y).ι → ZMod 2)
    (hφ : (ihom X Y).bdMap φ = 0) (a : X.ι → ZMod 2) :
    Y.bdMap (applyMap φ a) = applyMap φ (X.bd *ᵥ a) := by
  have h := CM8.ihom_cycle X Y φ hφ
  show Y.bd *ᵥ (toMap φ *ᵥ a) = toMap φ *ᵥ (X.bd *ᵥ a)
  calc Y.bd *ᵥ (toMap φ *ᵥ a) = (Y.bd * toMap φ) *ᵥ a := Matrix.mulVec_mulVec _ _ _
    _ = (toMap φ * X.bd) *ᵥ a := congrArg (· *ᵥ a) h
    _ = toMap φ *ᵥ (X.bd *ᵥ a) := (Matrix.mulVec_mulVec _ _ _).symm

lemma applyMap_add23 (X Y : F2Complex) (φ : (ihom X Y).ι → ZMod 2) (a b : X.ι → ZMod 2) :
    applyMap φ (a + b) = applyMap φ a + applyMap φ b := Matrix.mulVec_add _ _ _

lemma applyMap_smul23 (X Y : F2Complex) (φ : (ihom X Y).ι → ZMod 2) (t : ZMod 2) (a : X.ι → ZMod 2) :
    applyMap φ (t • a) = t • applyMap φ a := Matrix.mulVec_smul _ _ _

end Main

section Blocks

variable (n : ℕ) (D : Fin (n + 1) → F2Complex)

lemma jls_blocks (hD : ∀ j, (D j).IsChainComplex) (LB : ∀ j, LogicalBasis (D j))
    (s : ∀ j, Fin (LB j).k → ZMod 2) (y : Cfg (JQ D)) (hy : jointLogState LB s y ≠ 0) :
    (∀ j, (D j).cobdMap (∑ α, s j α • (LB j).xrep α) = 0) ∧
      (∀ j, (D j).cobdMap (cfgExt y j) = 0) ∧
        (∀ j, ∃ w, cfgExt y j = (∑ α, s j α • (LB j).xrep α) + (D j).cobdMap w) := by
  have hblk : ∀ j, (D j).ofQ (fun q => y ⟨j, q⟩) - ∑ α, s j α • (LB j).xrep α ∈
      (D j).coboundaries 0 := by
    intro j
    by_contra h
    apply hy
    simp only [jointLogState]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [logState, if_neg h])
  have hc : ∀ j, (D j).cobdMap (∑ α, s j α • (LB j).xrep α) = 0 := by
    intro j
    rw [map_sum]
    refine Finset.sum_eq_zero (fun α _ => ?_)
    rw [map_smul, CM22.xrep_cobd, smul_zero]
  have hab : ∀ j, ∃ w, cfgExt y j = (∑ α, s j α • (LB j).xrep α) + (D j).cobdMap w := by
    intro j
    obtain ⟨_, w, hw⟩ := Submodule.mem_inf.mp (hblk j)
    refine ⟨w, ?_⟩
    rw [hw, CM22.cfgExt_eq]
    abel
  refine ⟨hc, fun j => ?_, hab⟩
  obtain ⟨w, hw⟩ := hab j
  rw [hw, map_add, hc j, CM22.cobd_cobd' _ (hD j), add_zero]

lemma Tf_jls (hD : ∀ j, (D j).IsChainComplex) (LB : ∀ j, LogicalBasis (D j))
    (s : ∀ j, Fin (LB j).k → ZMod 2) (y : Cfg (JQ D)) (hy : jointLogState LB s y ≠ 0)
    (f : (iterHom n D).ι → ZMod 2) (hf : (iterHom n D).bdMap f = 0) :
    CM22.Tf n D f (fun j => cfgExt y j) = multilinPhase (logTensor n D LB f) s := by
  obtain ⟨hc, hb, hab⟩ := jls_blocks n D hD LB s y hy
  rw [CM22.Tf_class n D f hf (fun j => ∑ α, s j α • (LB j).xrep α) (fun j => cfgExt y j) hc hb hab]
  exact CM22.Tf_logical n D LB f s

lemma Tf_rep (LB : ∀ j, LogicalBasis (D j)) (s : ∀ j, Fin (LB j).k → ZMod 2)
    (f : (iterHom n D).ι → ZMod 2) :
    CM22.Tf n D f (fun j => ∑ α, s j α • (LB j).xrep α) = multilinPhase (logTensor n D LB f) s :=
  CM22.Tf_logical n D LB f s

end Blocks


section Part1

variable (n : ℕ) (C : Fin (n + 2) → F2Complex)

lemma rep_cocycle (D : Fin (n + 1) → F2Complex) (LB : ∀ j, LogicalBasis (D j))
    (s : ∀ j, Fin (LB j).k → ZMod 2) (j : Fin (n + 1)) :
    (D j).cobdMap (∑ α, s j α • (LB j).xrep α) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero (fun α _ => ?_)
  rw [map_smul, CM22.xrep_cobd, smul_zero]

lemma Gfun_add (φ : (iterHom (n + 1) C).ι → ZMod 2) (x x' : Cfg ((C (Fin.last (n + 1))).BasisAt (-1)))
    (y : Cfg (JQ fun j : Fin (n + 1) => C j.castSucc)) :
    Gfun n C φ (x + x') y = Gfun n C φ x y + Gfun n C φ x' y := by
  simp only [Gfun, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma Tf_add_f (D : Fin (n + 1) → F2Complex) (f g : (iterHom n D).ι → ZMod 2)
    (a : ∀ j, (D j).ι → ZMod 2) : CM22.Tf n D (f + g) a = CM22.Tf n D f a + CM22.Tf n D g a := by
  simp only [CM22.Tf, pair, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma Tf_smul_f (D : Fin (n + 1) → F2Complex) (t : ZMod 2) (f : (iterHom n D).ι → ZMod 2)
    (a : ∀ j, (D j).ι → ZMod 2) : CM22.Tf n D (t • f) a = t * CM22.Tf n D f a := by
  simp only [CM22.Tf, pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  ring

/-- The linear functional controlling the character. -/
def Lam23 (φ : (ihom (C (Fin.last (n + 1))).dual (iterHom n fun j : Fin (n + 1) => C j.castSucc)).ι → ZMod 2)
    (LB : ∀ j : Fin (n + 1), LogicalBasis (C j.castSucc)) (s : ∀ j, Fin (LB j).k → ZMod 2)
    (mX : Cfg ((C (Fin.last (n + 1))).BasisAt (-1))) :
    ((C (Fin.last (n + 1))).ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun a := CM8.mdot mX a + CM22.Tf n (fun j : Fin (n + 1) => C j.castSucc) (applyMap φ a)
    (fun j => ∑ α, s j α • (LB j).xrep α)
  map_add' a b := by
    have e : CM22.Tf n (fun j : Fin (n + 1) => C j.castSucc) (applyMap φ (a + b))
        (fun j => ∑ α, s j α • (LB j).xrep α) =
        CM22.Tf n (fun j : Fin (n + 1) => C j.castSucc) (applyMap φ a)
          (fun j => ∑ α, s j α • (LB j).xrep α) +
        CM22.Tf n (fun j : Fin (n + 1) => C j.castSucc) (applyMap φ b)
          (fun j => ∑ α, s j α • (LB j).xrep α) :=
      (congrArg (fun f => CM22.Tf n (fun j : Fin (n + 1) => C j.castSucc) f
        (fun j => ∑ α, s j α • (LB j).xrep α)) (applyMap_add23 _ _ φ a b)).trans
        (Tf_add_f n _ _ _ _)
    have em : CM8.mdot mX (a + b) = CM8.mdot mX a + CM8.mdot mX b := by
      simp only [CM8.mdot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    show CM8.mdot mX (a + b) + _ = (CM8.mdot mX a + _) + (CM8.mdot mX b + _)
    linear_combination em + e
  map_smul' t a := by
    have e : CM22.Tf n (fun j : Fin (n + 1) => C j.castSucc) (applyMap φ (t • a))
        (fun j => ∑ α, s j α • (LB j).xrep α) =
        t * CM22.Tf n (fun j : Fin (n + 1) => C j.castSucc) (applyMap φ a)
          (fun j => ∑ α, s j α • (LB j).xrep α) :=
      (congrArg (fun f => CM22.Tf n (fun j : Fin (n + 1) => C j.castSucc) f
        (fun j => ∑ α, s j α • (LB j).xrep α)) (applyMap_smul23 _ _ φ t a)).trans
        (Tf_smul_f n _ _ _ _)
    have em : CM8.mdot mX (t • a) = t * CM8.mdot mX a := by
      simp only [CM8.mdot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => ?_)
      ring
    show CM8.mdot mX (t • a) + _ = t * (CM8.mdot mX a + _)
    linear_combination em + e

lemma char_cond23 (hC : ∀ j, (C j).IsChainComplex)
    (φ : (ihom (C (Fin.last (n + 1))).dual (iterHom n fun j : Fin (n + 1) => C j.castSucc)).ι → ZMod 2)
    (hφ0 : (ihom (C (Fin.last (n + 1))).dual (iterHom n fun j : Fin (n + 1) => C j.castSucc)).bdMap φ = 0)
    (cb : CohomBasis (C (Fin.last (n + 1))) (-1)) (LB : ∀ j : Fin (n + 1), LogicalBasis (C j.castSucc))
    (s : ∀ j, Fin (LB j).k → ZMod 2) (y : Cfg (JQ fun j : Fin (n + 1) => C j.castSucc))
    (hy : jointLogState LB s y ≠ 0) (mX : Cfg ((C (Fin.last (n + 1))).BasisAt (-1)))
    (hmX : ∀ b ∈ (C (Fin.last (n + 1))).coboundaries (-1), CM8.mdot mX b = 0) :
    (∀ c ∈ Finset.univ.filter (fun c => CM8.dQ (C (Fin.last (n + 1))) c = 0),
        ∑ v, mX v * c v + Gfun n C φ c y = 0) ↔
      (∀ i, multilinPhase (logTensor n (fun j : Fin (n + 1) => C j.castSucc) LB
        (applyMap φ (cb.xrep i))) s = CM8.mdot mX (cb.xrep i)) := by
  have hCl := hC (Fin.last (n + 1))
  have hC' : ∀ j : Fin (n + 1), (C j.castSucc).IsChainComplex := fun j => hC j.castSucc
  have hfcyc : ∀ a : (C (Fin.last (n + 1))).ι → ZMod 2, (C (Fin.last (n + 1))).cobdMap a = 0 →
      (iterHom n fun j : Fin (n + 1) => C j.castSucc).bdMap (applyMap φ a) = 0 := by
    intro a ha
    rw [applyMap_cobd23 _ _ φ hφ0 a]
    have : (C (Fin.last (n + 1))).dual.bd *ᵥ a = 0 := ha
    rw [this]
    funext r
    simp [applyMap, Matrix.mulVec, dotProduct]
  have hℓ : ∀ c, CM8.dQ (C (Fin.last (n + 1))) c = 0 →
      ∑ v, mX v * c v + Gfun n C φ c y =
        Lam23 n C φ LB s mX (CM8.ext0 (C (Fin.last (n + 1))) (-1) c) := by
    intro c hc
    have hcoc := CM8.ext0_cocycle hCl c hc
    have hcob : (C (Fin.last (n + 1))).cobdMap (CM8.ext0 (C (Fin.last (n + 1))) (-1) c) = 0 :=
      LinearMap.mem_ker.mp (Submodule.mem_inf.mp hcoc).2
    show _ = CM8.mdot mX (CM8.ext0 (C (Fin.last (n + 1))) (-1) c) + _
    have hmd := CM8.mdot_ext0 mX c
    have hG := Gfun_eq n C φ c y
    have hjls := Tf_jls n _ hC' LB s y hy _ (hfcyc _ hcob)
    have hrep := Tf_rep n _ LB s (applyMap φ (CM8.ext0 (C (Fin.last (n + 1))) (-1) c))
    linear_combination hG + hjls - hrep - hmd
  constructor
  · intro h i
    have hci := cb.rep_mem i
    have hc : CM8.dQ (C (Fin.last (n + 1))) (CM8.toV (cb.xrep i)) = 0 := CM8.dQ_toV _ hci
    have h1 := h (CM8.toV (cb.xrep i)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    rw [hℓ _ hc, CM8.ext0_toV _ (Submodule.mem_inf.mp hci).1] at h1
    have h2 : CM8.mdot mX (cb.xrep i) + multilinPhase (logTensor n (fun j : Fin (n + 1) => C j.castSucc) LB
        (applyMap φ (cb.xrep i))) s = 0 := by
      rw [← Tf_rep]
      exact h1
    exact CM8.zmod2_eq_of_add _ _ h2
  · intro h c hc
    have hc' : CM8.dQ (C (Fin.last (n + 1))) c = 0 := (Finset.mem_filter.mp hc).2
    rw [hℓ c hc']
    have hle : (C (Fin.last (n + 1))).cocycles (-1) ≤ LinearMap.ker (Lam23 n C φ LB s mX) := by
      rw [← cb.span_eq]
      refine sup_le ?_ ?_
      · intro b hb
        rw [LinearMap.mem_ker]
        obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp (Submodule.mem_inf.mp hb).2
        show CM8.mdot mX ((C (Fin.last (n + 1))).cobdMap u) + _ = 0
        rw [hmX _ hb, zero_add]
        have e : applyMap φ ((C (Fin.last (n + 1))).cobdMap u) =
            (iterHom n fun j : Fin (n + 1) => C j.castSucc).bdMap (applyMap φ u) :=
          (applyMap_cobd23 _ _ φ hφ0 u).symm
        rw [e]
        exact CM22.Tf_bd n _ _ _ (fun j => rep_cocycle n _ LB s j)
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        show CM8.mdot mX (cb.xrep i) + _ = 0
        rw [Tf_rep, h i]
        rcases CM8.zmod2_cases (CM8.mdot mX (cb.xrep i)) with h1 | h1 <;> rw [h1] <;> decide
    exact LinearMap.mem_ker.mp (hle (CM8.ext0_cocycle hCl c hc'))


lemma codeGate_apply' (D : Fin (n + 1) → F2Complex) (ψc : (iterHom n D).ι → ZMod 2)
    (Φ : State (JQ D)) (y : Cfg (JQ D)) :
    (codeGate n D ψc *ᵥ Φ) y = sgn2 (CM22.Tf n D ψc (fun j => cfgExt y j)) * Φ y := by
  simp only [codeGate, phaseOp, Matrix.mulVec_diagonal]
  rw [CM22.phase_eq]

lemma pauli00 {Q : Type} [Fintype Q] (inst : Fintype (Cfg Q)) (Φ : State Q) (y : Cfg Q) :
    @Matrix.mulVec _ _ ℂ _ inst (pauliOp (0 : Q → ZMod 2) 0) Φ y = Φ y := by
  rw [CM8.pauli_apply']
  simp [dot, sgn2]

lemma part1_23 (hC : ∀ j, (C j).IsChainComplex)
    (LB : ∀ j : Fin (n + 1), LogicalBasis (C j.castSucc))
    (cb : CohomBasis (C (Fin.last (n + 1))) (-1))
    (ψa : State (ClusterQ (C (Fin.last (n + 1)))))
    (hψa : ψa ∈ clusterSpace (C (Fin.last (n + 1))))
    (φ : (ihom (C (Fin.last (n + 1))).dual (iterHom n fun j => C j.castSucc)).ι → ZMod 2)
    (hφ : φ ∈ (iterHom (n + 1) C).cycles (-1))
    (mX : Cfg ((C (Fin.last (n + 1))).BasisAt (-1))) (mZ : Cfg (C (Fin.last (n + 1))).Qubit) :
    ∃ (ψc : (iterHom n fun j => C j.castSucc).ι → ZMod 2)
      (a b : (JQ fun j : Fin (n + 1) => C j.castSucc) → ZMod 2)
      (lam : Fin cb.k → ZMod 2) (c : ℂ),
      ∀ s : ∀ j, Fin (LB j).k → ZMod 2,
        pauliOp a b *ᵥ (codeGate n (fun j => C j.castSucc) ψc *ᵥ
          measureAncZ mZ (measureAncX mX
            (surgeryMCZ n C φ *ᵥ surgInit ψa (jointLogState LB s)))) =
          (if ∀ i, multilinPhase
              (logTensor n (fun j => C j.castSucc) LB (applyMap φ (cb.xrep i))) s = lam i
            then c else 0) • jointLogState LB s := by
  have hφ00 : (iterHom (n + 1) C).bdMap φ = 0 := LinearMap.mem_ker.mp hφ.2
  have hφ0 : (ihom (C (Fin.last (n + 1))).dual (iterHom n fun j => C j.castSucc)).bdMap φ = 0 :=
    hφ00
  have hCl := hC (Fin.last (n + 1))
  have hC' : ∀ j : Fin (n + 1), (C j.castSucc).IsChainComplex := fun j => hC j.castSucc
  set K : ℂ := ((Real.sqrt 2 : ℂ)⁻¹) ^ Fintype.card ((C (Fin.last (n + 1))).BasisAt (-1)) *
    ψa (Sum.elim 0 0) with hK
  have hZs1 : ∀ a ∈ Finset.univ.filter (fun c => CM8.dQ (C (Fin.last (n + 1))) c = 0),
      ∀ b ∈ Finset.univ.filter (fun c => CM8.dQ (C (Fin.last (n + 1))) c = 0),
        a + b ∈ Finset.univ.filter (fun c => CM8.dQ (C (Fin.last (n + 1))) c = 0) := by
    intro a ha b hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [CM8.dQ_add, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, add_zero]
  have hlin : ∀ y : Cfg (JQ fun j : Fin (n + 1) => C j.castSucc),
      ∀ a b : Cfg ((C (Fin.last (n + 1))).BasisAt (-1)),
      (∑ v, mX v * (a + b) v + Gfun n C φ (a + b) y) =
        (∑ v, mX v * a v + Gfun n C φ a y) + (∑ v, mX v * b v + Gfun n C φ b y) := by
    intro y a b
    have h1 := Gfun_add n C φ a b y
    have h2 : ∑ v, mX v * (a + b) v = ∑ v, mX v * a v + ∑ v, mX v * b v := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    linear_combination h1 + h2
  by_cases hx0 : ∃ x0, CM8.dQ (C (Fin.last (n + 1))) x0 = mZ
  · obtain ⟨x0, hx0⟩ := hx0
    have hsum : ∀ y : Cfg (JQ fun j : Fin (n + 1) => C j.castSucc),
        ∑ c ∈ Finset.univ.filter (fun c => CM8.dQ (C (Fin.last (n + 1))) c = 0),
          sgn2 (∑ v, mX v * (x0 + c) v + Gfun n C φ (x0 + c) y) =
        sgn2 (∑ v, mX v * x0 v + Gfun n C φ x0 y) *
          ∑ c ∈ Finset.univ.filter (fun c => CM8.dQ (C (Fin.last (n + 1))) c = 0),
            sgn2 (∑ v, mX v * c v + Gfun n C φ c y) := by
      intro y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [hlin y x0 c, CM8.sgn2_add]
    by_cases hmX : ∀ b ∈ (C (Fin.last (n + 1))).coboundaries (-1), CM8.mdot mX b = 0
    · set Zs := Finset.univ.filter (fun c => CM8.dQ (C (Fin.last (n + 1))) c = 0) with hZs
      set ψc := applyMap φ (CM8.ext0 (C (Fin.last (n + 1))) (-1) x0) with hψc
      refine ⟨ψc, 0, 0, fun i => CM8.mdot mX (cb.xrep i),
        K * sgn2 (∑ v, mX v * x0 v) * (Zs.card : ℂ), fun s => ?_⟩
      set cond : Prop := ∀ i, multilinPhase
        (logTensor n (fun j => C j.castSucc) LB (applyMap φ (cb.xrep i))) s =
          CM8.mdot mX (cb.xrep i) with hcond
      funext y
      rw [pauli00, codeGate_apply', final23 n C φ ψa hψa _ mX mZ y, CM8.reindex x0 mZ hx0, hsum y]
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hz : jointLogState LB s y = 0
      · rw [hz]
        ring
      · rw [CM8.char_sum Zs hZs1 CM8.cfg_add_self (fun c => ∑ v, mX v * c v + Gfun n C φ c y)
          (hlin y)]
        have hiff : (∀ c ∈ Zs, ∑ v, mX v * c v + Gfun n C φ c y = 0) ↔ cond :=
          char_cond23 n C hC φ hφ0 cb LB s y hz mX hmX
        have hG : CM22.Tf n (fun j => C j.castSucc) ψc (fun j => cfgExt y j) = Gfun n C φ x0 y :=
          (Gfun_eq n C φ x0 y).symm
        rw [hG, CM8.sgn2_add]
        by_cases hc : cond
        · rw [if_pos (hiff.mpr hc), if_pos hc]
          have := CM8.sgn2_mul_self (Gfun n C φ x0 y)
          linear_combination (K * jointLogState LB s y * sgn2 (∑ v, mX v * x0 v) * (Zs.card : ℂ)) * this
        · rw [if_neg (fun h' => hc (hiff.mp h')), if_neg hc]
          ring
    · push_neg at hmX
      obtain ⟨b0, hb0, hb0'⟩ := hmX
      refine ⟨0, 0, 0, 0, 0, fun s => ?_⟩
      funext y
      rw [pauli00, codeGate_apply', final23 n C φ ψa hψa _ mX mZ y, CM8.reindex x0 mZ hx0, hsum y]
      simp only [Pi.smul_apply, smul_eq_mul, ite_self, zero_mul]
      by_cases hz : jointLogState LB s y = 0
      · rw [hz]
        ring
      · rw [CM8.char_sum _ hZs1 CM8.cfg_add_self (fun c => ∑ v, mX v * c v + Gfun n C φ c y)
          (hlin y)]
        have hcoc : b0 ∈ (C (Fin.last (n + 1))).cocycles (-1) := by
          obtain ⟨u, hu⟩ := LinearMap.mem_range.mp (Submodule.mem_inf.mp hb0).2
          refine Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hb0).1, LinearMap.mem_ker.mpr ?_⟩
          rw [← hu]
          exact CM22.cobd_cobd' _ hCl u
        have hc0 : CM8.dQ (C (Fin.last (n + 1))) (CM8.toV b0) = 0 := CM8.dQ_toV b0 hcoc
        have hne : ¬ ∀ c ∈ Finset.univ.filter (fun c => CM8.dQ (C (Fin.last (n + 1))) c = 0),
            ∑ v, mX v * c v + Gfun n C φ c y = 0 := by
          intro h
          have h1 := h (CM8.toV b0) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩)
          have hG := Gfun_eq n C φ (CM8.toV b0) y
          obtain ⟨u, hu⟩ := LinearMap.mem_range.mp (Submodule.mem_inf.mp hb0).2
          have e1 : applyMap φ (CM8.ext0 (C (Fin.last (n + 1))) (-1) (CM8.toV b0)) =
              (iterHom n fun j : Fin (n + 1) => C j.castSucc).bdMap (applyMap φ u) := by
            rw [CM8.ext0_toV _ (Submodule.mem_inf.mp hb0).1, ← hu]
            exact (applyMap_cobd23 _ _ φ hφ0 u).symm
          obtain ⟨_, hb, _⟩ := jls_blocks n _ hC' LB s y hz
          have h0 : CM22.Tf n (fun j : Fin (n + 1) => C j.castSucc)
              (applyMap φ (CM8.ext0 (C (Fin.last (n + 1))) (-1) (CM8.toV b0)))
              (fun j => cfgExt y j) = 0 := by
            rw [e1]
            exact CM22.Tf_bd n _ _ _ hb
          rw [hG, h0, add_zero, ← CM8.mdot_ext0, CM8.ext0_toV _ (Submodule.mem_inf.mp hb0).1] at h1
          exact hb0' h1
        rw [if_neg hne]
        ring
  · refine ⟨0, 0, 0, 0, 0, fun s => ?_⟩
    funext y
    rw [pauli00, codeGate_apply', final23 n C φ ψa hψa _ mX mZ y]
    have : Finset.univ.filter (fun x => CM8.dQ (C (Fin.last (n + 1))) x = mZ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      exact hx0 ⟨x, hx⟩
    rw [this, Finset.sum_empty]
    simp


/-! ### Homology invariance -/

lemma applyMap_bdQ (X Y : F2Complex) (Q : (ihom X Y).ι → ZMod 2) (c : X.ι → ZMod 2)
    (hc : X.bd *ᵥ c = 0) : applyMap ((ihom X Y).bdMap Q) c = Y.bdMap (applyMap Q c) := by
  funext r
  have hcm : ∀ m : X.ι, ∑ x : X.ι, X.bd m x * c x = 0 := by
    intro m
    have := congrFun hc m
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    exact this
  show ∑ x : X.ι, (ihom X Y).bdMap Q (x, r) * c x = ∑ m, Y.bd r m * ∑ x : X.ι, Q (x, m) * c x
  simp only [CM15.bdMap_ihom, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  have h2 : ∑ x : X.ι, ∑ m : X.ι, X.bd m x * Q (m, r) * c x = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun m _ => ?_)
    calc ∑ x : X.ι, X.bd m x * Q (m, r) * c x = (∑ x : X.ι, X.bd m x * c x) * Q (m, r) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          ring
      _ = 0 := by rw [hcm m, zero_mul]
  rw [h2, add_zero, Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun x _ => ?_))
  ring

lemma logTensor_eq_Tf (D : Fin (n + 1) → F2Complex) (LB : ∀ j, LogicalBasis (D j))
    (f : (iterHom n D).ι → ZMod 2) (α : ∀ j, Fin (LB j).k) :
    logTensor n D LB f α = CM22.Tf n D f (fun j => (LB j).xrep (α j)) := by
  unfold logTensor CM22.Tf
  simp only [pair, CM22.prodT]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  unfold physTensor
  by_cases h : ∀ j, (D j).deg (tupleOf n D x j) = 0
  · rw [if_pos h]
  · rw [if_neg h, zero_mul]
    push_neg at h
    obtain ⟨j, hj⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (CM22.xrep_deg _ _ _ _ hj), mul_zero]

lemma part2_23 (hC : ∀ j, (C j).IsChainComplex)
    (LB : ∀ j : Fin (n + 1), LogicalBasis (C j.castSucc))
    (cb : CohomBasis (C (Fin.last (n + 1))) (-1))
    (φ ψ : (ihom (C (Fin.last (n + 1))).dual (iterHom n fun j => C j.castSucc)).ι → ZMod 2)
    (hb : φ - ψ ∈ (iterHom (n + 1) C).boundaries (-1)) (i : Fin cb.k)
    (α : ∀ j, Fin (LB j).k) :
    logTensor n (fun j => C j.castSucc) LB (applyMap φ (cb.xrep i)) α =
      logTensor n (fun j => C j.castSucc) LB (applyMap ψ (cb.xrep i)) α := by
  obtain ⟨Q, hQ⟩ := LinearMap.mem_range.mp hb.2
  have hc : (C (Fin.last (n + 1))).dual.bd *ᵥ cb.xrep i = 0 :=
    LinearMap.mem_ker.mp (cb.rep_mem i).2
  have hQ' : (ihom (C (Fin.last (n + 1))).dual (iterHom n fun j => C j.castSucc)).bdMap Q =
      φ - ψ := hQ
  have h1 : applyMap φ (cb.xrep i) - applyMap ψ (cb.xrep i) =
      (iterHom n fun j : Fin (n + 1) => C j.castSucc).bdMap (applyMap Q (cb.xrep i)) := by
    rw [← applyMap_bdQ _ _ Q _ hc, hQ']
    funext r
    simp only [applyMap, Pi.sub_apply, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    show _ = (φ (x, r) - ψ (x, r)) * _
    simp only [toMap]
    ring
  have h2 : logTensor n (fun j => C j.castSucc) LB
      ((iterHom n fun j : Fin (n + 1) => C j.castSucc).bdMap (applyMap Q (cb.xrep i))) α = 0 := by
    rw [logTensor_eq_Tf]
    exact CM22.Tf_bd n _ _ _ (fun j => CM22.xrep_cobd _ _ _)
  rw [← h1] at h2
  have h3 : logTensor n (fun j => C j.castSucc) LB
      (applyMap φ (cb.xrep i) - applyMap ψ (cb.xrep i)) α =
      logTensor n (fun j => C j.castSucc) LB (applyMap φ (cb.xrep i)) α -
        logTensor n (fun j => C j.castSucc) LB (applyMap ψ (cb.xrep i)) α := by
    simp only [logTensor, physTensor, Pi.sub_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs <;> ring
  rw [h3] at h2
  exact sub_eq_zero.mp h2


/-! ### Exhaustiveness -/

lemma span_family2 {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [Module.Finite (ZMod 2) M]
    (r : ℕ) (v : Fin r → M) (k : ℕ)
    (hd : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) ≤ k) :
    ∃ w : Fin k → M, (∀ i, w i ∈ Submodule.span (ZMod 2) (Set.range v)) ∧
      (∀ i, v i ∈ Submodule.span (ZMod 2) (Set.range w)) := by
  set S := Submodule.span (ZMod 2) (Set.range v) with hS
  set bS := Module.finBasis (ZMod 2) S with hbS
  set w : Fin k → M := fun i =>
    if h : i.val < Module.finrank (ZMod 2) S then ((bS ⟨i.val, h⟩ : S) : M) else 0 with hw
  refine ⟨w, fun i => ?_, fun i => ?_⟩
  · simp only [hw]
    split_ifs with h
    · exact (bS ⟨i.val, h⟩).2
    · exact S.zero_mem
  · have hvS : v i ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hrep := bS.sum_repr ⟨v i, hvS⟩
    have : v i = ∑ j, bS.repr ⟨v i, hvS⟩ j • ((bS j : S) : M) := by
      have := congrArg Subtype.val hrep
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    rw [this]
    refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    refine ⟨⟨j.val, lt_of_lt_of_le j.2 hd⟩, ?_⟩
    simp only [hw, dif_pos j.2]

/-- The multilinear phase as a linear function of the tensor. -/
def Mlin {m : ℕ} {k : Fin m → ℕ} (s : ∀ j, Fin (k j) → ZMod 2) :
    ((∀ j, Fin (k j)) → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun T := multilinPhase T s
  map_add' a b := by
    simp only [multilinPhase, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' t a := by
    simp only [multilinPhase, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    ring

/-- The chain realising a list of logical measurements. -/
def measChain23 (LB : ∀ j : Fin (n + 1), LogicalBasis (C j.castSucc)) {k : ℕ}
    (z : Fin k → (C (Fin.last (n + 1))).ι → ZMod 2) (w : Fin k → (∀ j, Fin (LB j).k) → ZMod 2) :
    (ihom (C (Fin.last (n + 1))).dual (iterHom n fun j => C j.castSucc)).ι → ZMod 2 :=
  fun p => ∑ j, z j p.1 * CM22.chainOf n (fun j => C j.castSucc) LB (w j) p.2

lemma measChain23_mem (hC : ∀ j, (C j).IsChainComplex)
    (LB : ∀ j : Fin (n + 1), LogicalBasis (C j.castSucc)) {k : ℕ}
    (z : Fin k → (C (Fin.last (n + 1))).ι → ZMod 2) (w : Fin k → (∀ j, Fin (LB j).k) → ZMod 2)
    (hz : ∀ j, z j ∈ (C (Fin.last (n + 1))).cycles (-1)) :
    measChain23 n C LB z w ∈ (iterHom (n + 1) C).cycles (-1) := by
  have hch : ∀ j, CM22.chainOf n (fun j => C j.castSucc) LB (w j) ∈
      (iterHom n fun j : Fin (n + 1) => C j.castSucc).cycles 0 :=
    fun j => CM22.chainOf_mem n _ LB (w j)
  refine ⟨fun p hp => ?_, ?_⟩
  · show ∑ j, z j p.1 * CM22.chainOf n (fun j => C j.castSucc) LB (w j) p.2 = 0
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases h1 : (C (Fin.last (n + 1))).deg p.1 = -1
    · have h2 : (iterHom n fun j : Fin (n + 1) => C j.castSucc).deg p.2 ≠ 0 := by
        intro h2
        apply hp
        show (iterHom n fun j : Fin (n + 1) => C j.castSucc).deg p.2 -
          -(C (Fin.last (n + 1))).deg p.1 = -1
        rw [h1, h2]
        rfl
      rw [(hch j).1 p.2 h2, mul_zero]
    · rw [(hz j).1 p.1 h1, zero_mul]
  · show (ihom (C (Fin.last (n + 1))).dual (iterHom n fun j => C j.castSucc)).bdMap
      (measChain23 n C LB z w) ∈ (⊥ : Submodule (ZMod 2) _)
    rw [Submodule.mem_bot]
    funext p
    obtain ⟨x, r⟩ := p
    have h := CM15.bdMap_ihom (C (Fin.last (n + 1))).dual (iterHom n fun j => C j.castSucc)
      (measChain23 n C LB z w) x r
    refine h.trans ?_
    show ∑ m, (iterHom n fun j : Fin (n + 1) => C j.castSucc).bd r m *
        measChain23 n C LB z w (x, m) +
      ∑ m : (C (Fin.last (n + 1))).ι, (C (Fin.last (n + 1))).bd x m *
        measChain23 n C LB z w (m, r) = 0
    simp only [measChain23, Finset.mul_sum]
    have t1 : ∑ m, ∑ j, (iterHom n fun j : Fin (n + 1) => C j.castSucc).bd r m *
        (z j x * CM22.chainOf n (fun j => C j.castSucc) LB (w j) m) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have h0 := congrFun (LinearMap.mem_ker.mp (hch j).2) r
      simp only [bdMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
      calc ∑ m, (iterHom n fun j : Fin (n + 1) => C j.castSucc).bd r m *
            (z j x * CM22.chainOf n (fun j => C j.castSucc) LB (w j) m)
          = (∑ m, (iterHom n fun j : Fin (n + 1) => C j.castSucc).bd r m *
              CM22.chainOf n (fun j => C j.castSucc) LB (w j) m) * z j x := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            ring
        _ = 0 := by rw [h0, zero_mul]
    have t2 : ∑ m : (C (Fin.last (n + 1))).ι, ∑ j, (C (Fin.last (n + 1))).bd x m *
        (z j m * CM22.chainOf n (fun j => C j.castSucc) LB (w j) r) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have h0 : ∑ m, (C (Fin.last (n + 1))).bd x m * z j m = 0 :=
        congrFun (LinearMap.mem_ker.mp (hz j).2) x
      calc ∑ m : (C (Fin.last (n + 1))).ι, (C (Fin.last (n + 1))).bd x m *
            (z j m * CM22.chainOf n (fun j => C j.castSucc) LB (w j) r)
          = (∑ m, (C (Fin.last (n + 1))).bd x m * z j m) *
              CM22.chainOf n (fun j => C j.castSucc) LB (w j) r := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            ring
        _ = 0 := by rw [h0, zero_mul]
    rw [t1, t2, add_zero]

lemma measChain23_apply (LB : ∀ j : Fin (n + 1), LogicalBasis (C j.castSucc))
    (cb : CohomBasis (C (Fin.last (n + 1))) (-1)) (z : Fin cb.k → (C (Fin.last (n + 1))).ι → ZMod 2)
    (w : Fin cb.k → (∀ j, Fin (LB j).k) → ZMod 2)
    (hdual : ∀ i j, (C (Fin.last (n + 1))).pair (cb.xrep i) (z j) = if i = j then 1 else 0)
    (i : Fin cb.k) :
    applyMap (measChain23 n C LB z w) (cb.xrep i) =
      CM22.chainOf n (fun j => C j.castSucc) LB (w i) := by
  funext r
  show ∑ x : (C (Fin.last (n + 1))).ι, (∑ j, z j x * CM22.chainOf n (fun j => C j.castSucc) LB (w j) r) *
    cb.xrep i x = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ j, ∑ x : (C (Fin.last (n + 1))).ι, z j x *
      CM22.chainOf n (fun j => C j.castSucc) LB (w j) r * cb.xrep i x =
      (C (Fin.last (n + 1))).pair (cb.xrep i) (z j) * CM22.chainOf n (fun j => C j.castSucc) LB (w j) r := by
    intro j
    simp only [pair, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  simp only [this, hdual]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    rw [if_neg (Ne.symm hb), zero_mul]
  · simp

end Part1

end CM23

open CM23 in
/-- **Theorem III.23** (Non-Abelian surgery), arXiv:2609.02999v1, p. 28. -/
theorem solution (n : ℕ) (C : Fin (n + 2) → F2Complex) (hC : ∀ j, (C j).IsChainComplex)
    (LB : ∀ j : Fin (n + 1), LogicalBasis (C j.castSucc))
    (cb : CohomBasis (C (Fin.last (n + 1))) (-1))
    (ψa : State (ClusterQ (C (Fin.last (n + 1)))))
    (hψa : ψa ∈ clusterSpace (C (Fin.last (n + 1)))) :
    -- (1) the gadget of a `(-1)`-cycle measures the logical gates `C^{ℓ-2}Z̄_{φ_*([c_i])}`
    (∀ φ : (ihom (C (Fin.last (n + 1))).dual (iterHom n fun j => C j.castSucc)).ι → ZMod 2,
      φ ∈ (iterHom (n + 1) C).cycles (-1) →
      ∀ (mX : Cfg ((C (Fin.last (n + 1))).BasisAt (-1))) (mZ : Cfg (C (Fin.last (n + 1))).Qubit),
        ∃ (ψc : (iterHom n fun j => C j.castSucc).ι → ZMod 2)
          (a b : (JQ fun j : Fin (n + 1) => C j.castSucc) → ZMod 2)
          (lam : Fin cb.k → ZMod 2) (c : ℂ),
          ∀ s : ∀ j, Fin (LB j).k → ZMod 2,
            pauliOp a b *ᵥ (codeGate n (fun j => C j.castSucc) ψc *ᵥ
              measureAncZ mZ (measureAncX mX
                (surgeryMCZ n C φ *ᵥ surgInit ψa (jointLogState LB s)))) =
              (if ∀ i, multilinPhase
                  (logTensor n (fun j => C j.castSucc) LB (applyMap φ (cb.xrep i))) s = lam i
                then c else 0) • jointLogState LB s) ∧
    (∀ φ ψ : (ihom (C (Fin.last (n + 1))).dual (iterHom n fun j => C j.castSucc)).ι → ZMod 2,
      φ ∈ (iterHom (n + 1) C).cycles (-1) → ψ ∈ (iterHom (n + 1) C).cycles (-1) →
      φ - ψ ∈ (iterHom (n + 1) C).boundaries (-1) →
        ∀ i α, logTensor n (fun j => C j.castSucc) LB (applyMap φ (cb.xrep i)) α =
          logTensor n (fun j => C j.castSucc) LB (applyMap ψ (cb.xrep i)) α) ∧
    -- (2) exhaustiveness, with the dimension condition on `H^{-1}` of the ancilla
    (∀ (r : ℕ) (T : Fin r → (∀ j : Fin (n + 1), Fin (LB j).k) → ZMod 2),
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range T)) ≤ cb.k →
      ∃ φ : (ihom (C (Fin.last (n + 1))).dual (iterHom n fun j => C j.castSucc)).ι → ZMod 2,
        φ ∈ (iterHom (n + 1) C).cycles (-1) ∧
        ∀ (mX : Cfg ((C (Fin.last (n + 1))).BasisAt (-1))) (mZ : Cfg (C (Fin.last (n + 1))).Qubit),
          ∃ (ψc : (iterHom n fun j => C j.castSucc).ι → ZMod 2)
            (a b : (JQ fun j : Fin (n + 1) => C j.castSucc) → ZMod 2)
            (lam : Fin r → ZMod 2) (c : ℂ),
            ∀ s : ∀ j, Fin (LB j).k → ZMod 2,
              pauliOp a b *ᵥ (codeGate n (fun j => C j.castSucc) ψc *ᵥ
                measureAncZ mZ (measureAncX mX
                  (surgeryMCZ n C φ *ᵥ surgInit ψa (jointLogState LB s)))) =
                (if ∀ i, multilinPhase (T i) s = lam i then c else 0) • jointLogState LB s) := by
  refine ⟨fun φ hφ mX mZ => part1_23 n C hC LB cb ψa hψa φ hφ mX mZ,
    fun φ ψ _ _ hb i α => part2_23 n C hC LB cb φ ψ hb i α, ?_⟩
  intro r T hrank
  obtain ⟨w, hwT, hTw⟩ := span_family2 r T cb.k hrank
  choose z hz hdual using CM15.dual_cycles (C (Fin.last (n + 1))) (hC _) cb
  refine ⟨measChain23 n C LB z w, measChain23_mem n C hC LB z w hz, fun mX mZ => ?_⟩
  obtain ⟨ψc, a, b, lam', c', h⟩ :=
    part1_23 n C hC LB cb ψa hψa _ (measChain23_mem n C hC LB z w hz) mX mZ
  have hL : ∀ i, logTensor n (fun j => C j.castSucc) LB
      (applyMap (measChain23 n C LB z w) (cb.xrep i)) = w i := by
    intro i
    rw [measChain23_apply n C LB cb z w (fun i j => hdual j i) i]
    exact CM22.logTensor_chainOf n _ LB (w i)
  have hcond : ∀ s : ∀ j, Fin (LB j).k → ZMod 2,
      (∀ i, multilinPhase (logTensor n (fun j => C j.castSucc) LB
        (applyMap (measChain23 n C LB z w) (cb.xrep i))) s = lam' i) ↔
      (∀ i, multilinPhase (w i) s = lam' i) := by
    intro s
    simp only [hL]
  by_cases hcons : ∃ s0 : ∀ j, Fin (LB j).k → ZMod 2, ∀ i, multilinPhase (w i) s0 = lam' i
  · obtain ⟨s0, hs0⟩ := hcons
    refine ⟨ψc, a, b, fun i => multilinPhase (T i) s0, c', fun s => ?_⟩
    rw [h s]
    have hPQ : (∀ i, multilinPhase (w i) s = lam' i) ↔
        (∀ i, multilinPhase (T i) s = multilinPhase (T i) s0) := by
      constructor
      · intro hP i
        have hle : Submodule.span (ZMod 2) (Set.range w) ≤ LinearMap.ker (Mlin s - Mlin s0) := by
          rw [Submodule.span_le]
          rintro _ ⟨i', rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply]
          show multilinPhase (w i') s - multilinPhase (w i') s0 = 0
          rw [hP i', hs0 i', sub_self]
        have := hle (hTw i)
        rw [LinearMap.mem_ker, LinearMap.sub_apply] at this
        exact sub_eq_zero.mp this
      · intro hQ i
        have hle : Submodule.span (ZMod 2) (Set.range T) ≤ LinearMap.ker (Mlin s - Mlin s0) := by
          rw [Submodule.span_le]
          rintro _ ⟨i', rfl⟩
          rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply]
          show multilinPhase (T i') s - multilinPhase (T i') s0 = 0
          rw [hQ i', sub_self]
        have := hle (hwT i)
        rw [LinearMap.mem_ker, LinearMap.sub_apply] at this
        have h2 : multilinPhase (w i) s = multilinPhase (w i) s0 := sub_eq_zero.mp this
        rw [h2, hs0 i]
    by_cases hP : ∀ i, multilinPhase (logTensor n (fun j => C j.castSucc) LB
        (applyMap (measChain23 n C LB z w) (cb.xrep i))) s = lam' i
    · rw [if_pos hP, if_pos (hPQ.mp ((hcond s).mp hP))]
    · rw [if_neg hP, if_neg (fun hQ => hP ((hcond s).mpr (hPQ.mpr hQ)))]
  · refine ⟨ψc, a, b, 0, 0, fun s => ?_⟩
    rw [h s, if_neg (fun hc => hcons ⟨s, (hcond s).mp hc⟩)]
    simp
