-- Prove2me | solution 1 for ChainMapHierarchy.theorem_III_27
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:15:46.132536+00:00
-- url     : https://prove2.me/submissions/8daf299f-ffc3-48f4-831a-275676068fae

import Mathlib
import Definitions.hex_2e.hex_9e.Def_ChainMapHierarchy_IntraBlock

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open BasedComplex

namespace CM27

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



section Part1

variable (n : ℕ) (C : Fin (n + 1) → F2Complex)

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

end Part1

end CM27

namespace FD

lemma zmod2_two : (2 : ZMod 2) = 0 := rfl

/-- `Σ_T [A ⊆ T] = [A = univ]` over `𝔽₂`. -/
lemma sum_superset {m : ℕ} (A : Finset (Fin m)) :
    ∑ T : Finset (Fin m), (if A ⊆ T then (1 : ZMod 2) else 0) = if A = Finset.univ then 1 else 0 := by
  by_cases hA : A = Finset.univ
  · rw [if_pos hA]
    subst hA
    rw [Finset.sum_eq_single Finset.univ]
    · simp
    · intro T _ hT
      rw [if_neg]
      intro h
      exact hT (Finset.univ_subset_iff.mp h)
    · simp
  · rw [if_neg hA]
    obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∉ A := by
      by_contra h
      push_neg at h
      exact hA (Finset.eq_univ_of_forall h)
    have hsplit : ∀ T : Finset (Fin m), i0 ∉ T →
        (if A ⊆ T then (1 : ZMod 2) else 0) = if A ⊆ insert i0 T then 1 else 0 := by
      intro T hT
      congr 1
      apply propext
      constructor
      · intro h
        exact h.trans (Finset.subset_insert _ _)
      · intro h x hx
        have := h hx
        rcases Finset.mem_insert.mp this with h' | h'
        · exact absurd (h' ▸ hx) hi0
        · exact h'
    have key : ∑ T : Finset (Fin m), (if A ⊆ T then (1 : ZMod 2) else 0) =
        ∑ T ∈ (Finset.univ.erase i0).powerset,
          ((if A ⊆ T then (1 : ZMod 2) else 0) + if A ⊆ insert i0 T then 1 else 0) := by
      rw [← Finset.powerset_univ]
      have : (Finset.univ : Finset (Fin m)) = insert i0 (Finset.univ.erase i0) := by
        rw [Finset.insert_erase (Finset.mem_univ _)]
      conv_lhs => rw [this]
      rw [Finset.sum_powerset_insert (Finset.notMem_erase i0 _)]
      rw [← Finset.sum_add_distrib]
    rw [key]
    refine Finset.sum_eq_zero (fun T hT => ?_)
    have hT' : i0 ∉ T := by
      intro h
      have := Finset.mem_powerset.mp hT h
      simp at this
    rw [← hsplit T hT']
    rcases (em (A ⊆ T)) with h | h
    · rw [if_pos h]
      rfl
    · rw [if_neg h, add_zero]


/-- The hit set of a partial choice. -/
def hitSet {m : ℕ} (g : Fin m → Option (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i => ∃ j, g j = some i

def Kg {m : ℕ} (a : Fin m → ZMod 2) (b : Fin m → Fin m → ZMod 2) (g : Fin m → Option (Fin m)) :
    ZMod 2 :=
  ∏ j, Option.elim (g j) (a j) (fun i => b i j)

lemma expand {m : ℕ} (a : Fin m → ZMod 2) (b : Fin m → Fin m → ZMod 2) (T : Finset (Fin m)) :
    ∏ j, (a j + ∑ i ∈ T, b i j) =
      ∑ g : Fin m → Option (Fin m), if hitSet g ⊆ T then Kg a b g else 0 := by
  have h1 : ∀ j, a j + ∑ i ∈ T, b i j =
      ∑ o : Option (Fin m), Option.elim o (a j) (fun i => if i ∈ T then b i j else 0) := by
    intro j
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.prod_congr rfl (fun j _ => h1 j), Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  by_cases hg : hitSet g ⊆ T
  · rw [if_pos hg]
    unfold Kg
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rcases hgj : g j with _ | i
    · simp
    · simp only [Option.elim_some]
      rw [if_pos (hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hgj⟩))]
  · rw [if_neg hg]
    obtain ⟨i, hi, hiT⟩ := Finset.not_subset.mp hg
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [hj]
    simp [hiT]

lemma hit_univ_perm {m : ℕ} (g : Fin m → Option (Fin m)) (hg : hitSet g = Finset.univ) :
    ∃ σ : Equiv.Perm (Fin m), g = fun j => some (σ j) := by
  have hex : ∀ i, ∃ j, g j = some i := by
    intro i
    have : i ∈ hitSet g := by rw [hg]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp this).2
  choose h hh using hex
  have hinj : Function.Injective h := by
    intro i i' hii'
    have h1 := hh i
    have h2 := hh i'
    rw [hii'] at h1
    rw [h1] at h2
    exact Option.some_injective _ h2
  have hbij : Function.Bijective h := hinj.bijective_of_finite
  set e := Equiv.ofBijective h hbij
  refine ⟨e.symm, ?_⟩
  funext j
  have : h (e.symm j) = j := e.apply_symm_apply j
  rw [← hh (e.symm j), this]

lemma fin_diff (m : ℕ) (a : Fin m → ZMod 2) (b : Fin m → Fin m → ZMod 2) :
    ∑ T : Finset (Fin m), ∏ j, (a j + ∑ i ∈ T, b i j) =
      ∑ σ : Equiv.Perm (Fin m), ∏ j, b (σ j) j := by
  simp only [expand]
  rw [Finset.sum_comm]
  have h1 : ∀ g : Fin m → Option (Fin m),
      ∑ T : Finset (Fin m), (if hitSet g ⊆ T then Kg a b g else 0) =
        if hitSet g = Finset.univ then Kg a b g else 0 := by
    intro g
    have := sum_superset (hitSet g)
    rw [show (∑ T : Finset (Fin m), if hitSet g ⊆ T then Kg a b g else 0) =
        Kg a b g * ∑ T : Finset (Fin m), (if hitSet g ⊆ T then (1 : ZMod 2) else 0) by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun T _ => ?_)
      split_ifs <;> ring, this]
    split_ifs <;> ring
  simp only [h1]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun σ _ => fun j => some (σ j)) ?_ ?_ ?_ ?_
  · intro σ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine Finset.eq_univ_of_forall (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.symm i, ?_⟩)
    simp
  · intro σ _ τ _ h
    ext j
    have := congrFun h j
    simp only [Option.some.injEq] at this
    rw [this]
  · intro g hg
    obtain ⟨σ, rfl⟩ := hit_univ_perm g (Finset.mem_filter.mp hg).2
    exact ⟨σ, Finset.mem_univ _, rfl⟩
  · intro σ _
    simp [Kg]

end FD


namespace CM27

/-! ### Theorem III.27 -/

section Main

variable (n : ℕ) (C : F2Complex)

lemma vEll_phase (φ : (iterHom n fun _ => C).ι → ZMod 2) (y : Cfg C.Qubit) :
    (∑ x, physTensor n (fun _ => C) φ x * ∏ j, C.ofQ y (tupleOf n (fun _ => C) x j)) =
      Tf n (fun _ => C) φ (fun _ => C.ofQ y) := by
  unfold Tf
  simp only [pair, prodT]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  unfold physTensor
  by_cases h : ∀ j, C.deg (tupleOf n (fun _ => C) x j) = 0
  · rw [if_pos h]
  · rw [if_neg h, zero_mul]
    push_neg at h
    obtain ⟨j, hj⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    exact ofQ_ne y _ hj

lemma code_cocycle (hC : C.IsChainComplex) (ψ : State C.Qubit)
    (hZ : ∀ z ∈ C.zChecks, ∀ y, sgn2 (dot z y) * ψ y = ψ y) (y : Cfg C.Qubit) (hy : ψ y ≠ 0) :
    C.cobdMap (C.ofQ y) = 0 := by
  have hmem : C.ofQ y ∈ C.cocycles 0 := by
    rw [mem_cocycles_iff hC]
    intro p hp
    have h1 := hZ _ ⟨p, hp, rfl⟩ y
    have h2 := sgn2_eq_one (mul_right_cancel₀ hy (h1.trans (one_mul _).symm))
    rw [dot_zcheck] at h2
    exact h2
  exact LinearMap.mem_ker.mp (Submodule.mem_inf.mp hmem).2

lemma partA (hC : C.IsChainComplex) (φ : (iterHom n fun _ => C).ι → ZMod 2)
    (hφ : φ ∈ (iterHom n fun _ => C).cycles 0) : Preserves (vEll n C φ) C.codeSpace := by
  intro ψ hψ
  rw [codeSpace, mem_codeSpaceOf] at hψ ⊢
  obtain ⟨hZ, hX⟩ := hψ
  have hf : (iterHom n fun _ => C).bdMap φ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2
  have hZ' : ∀ z ∈ C.zChecks, ∀ y, sgn2 (dot z y) * ψ y = ψ y := by
    intro z hz y
    have := congrFun (hZ z hz) y
    rwa [zOp_mulVec'] at this
  refine ⟨fun z hz => ?_, fun x hx => ?_⟩
  · funext y
    rw [zOp_mulVec']
    simp only [vEll, phaseOp, Matrix.mulVec_diagonal]
    rw [mul_left_comm, hZ' z hz y]
  · funext y
    rw [xOp_mulVec']
    simp only [vEll, phaseOp, Matrix.mulVec_diagonal]
    have hψx : ψ (y + x) = ψ y := by
      have := congrFun (hX x hx) y
      rwa [xOp_mulVec'] at this
    rw [hψx]
    by_cases hy0 : ψ y = 0
    · rw [hy0, mul_zero, mul_zero]
    · congr 2
      rw [vEll_phase, vEll_phase]
      obtain ⟨v, hv, rfl⟩ := hx
      have hc := code_cocycle C hC ψ hZ' y hy0
      have e : C.ofQ (y + C.toQ (C.cobdMap (C.basisVec v))) = C.ofQ y + C.cobdMap (C.basisVec v) := by
        rw [ofQ_add, ofQ_toQ _ (cobd_basis_deg hC v hv)]
      rw [e]
      exact Tf_class n (fun _ => C) φ hf (fun _ => C.ofQ y) (fun _ => C.ofQ y + C.cobdMap (C.basisVec v))
        (fun _ => hc) (fun _ => by rw [map_add, hc, cobd_cobd' C hC, add_zero])
        (fun _ => ⟨C.basisVec v, rfl⟩)

/-- The logical phase polynomial. -/
def Ppoly (LB : LogicalBasis C) (φ : (iterHom n fun _ => C).ι → ZMod 2) (s : Fin LB.k → ZMod 2) :
    ZMod 2 :=
  Tf n (fun _ => C) φ (fun _ => ∑ α, s α • LB.xrep α)

lemma partB (hC : C.IsChainComplex) (LB : LogicalBasis C) (φ : (iterHom n fun _ => C).ι → ZMod 2)
    (hφ : φ ∈ (iterHom n fun _ => C).cycles 0) (s : Fin LB.k → ZMod 2) :
    vEll n C φ *ᵥ logState LB s = sgn2 (Ppoly n C LB φ s) • logState LB s := by
  have hf : (iterHom n fun _ => C).bdMap φ = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hφ).2
  funext y
  simp only [vEll, phaseOp, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hy : logState LB s y = 0
  · rw [hy, mul_zero, mul_zero]
  · congr 2
    rw [vEll_phase]
    have hblk : C.ofQ y - ∑ α, s α • LB.xrep α ∈ C.coboundaries 0 := by
      by_contra h
      exact hy (by simp only [logState, if_neg h])
    have hc : C.cobdMap (∑ α, s α • LB.xrep α) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero (fun α _ => ?_)
      rw [map_smul, xrep_cobd C LB, smul_zero]
    obtain ⟨_, w, hw⟩ := Submodule.mem_inf.mp hblk
    have hab : C.ofQ y = (∑ α, s α • LB.xrep α) + C.cobdMap w := by
      rw [hw]
      abel
    have hb : C.cobdMap (C.ofQ y) = 0 := by
      rw [hab, map_add, hc, cobd_cobd' C hC, add_zero]
    exact Tf_class n (fun _ => C) φ hf (fun _ => ∑ α, s α • LB.xrep α) (fun _ => C.ofQ y)
      (fun _ => hc) (fun _ => hb) (fun _ => ⟨w, hab⟩)

lemma Ppoly_eq (LB : LogicalBasis C) (φ : (iterHom n fun _ => C).ι → ZMod 2)
    (s : Fin LB.k → ZMod 2) :
    Ppoly n C LB φ s = ∑ α : (Fin (n + 1) → Fin LB.k),
      logTensor n (fun _ => C) (fun _ => LB) φ α * ∏ j, s (α j) := by
  unfold Ppoly
  exact Tf_logical n (fun _ => C) (fun _ => LB) φ (fun _ => s)

lemma partC (LB : LogicalBasis C) (φ : (iterHom n fun _ => C).ι → ZMod 2)
    (u : Fin (n + 1) → Fin LB.k → ZMod 2) (s : Fin LB.k → ZMod 2) :
    iterDiff (Ppoly n C LB φ) u s = symLogForm n C LB φ u := by
  unfold iterDiff symLogForm
  simp only [Ppoly_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))))]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  have := FD.fin_diff (n + 1) (fun j => s (α j)) (fun i j => u i (α j))
  simp only [← Finset.mul_sum]
  congr 1
  rw [← this]
  refine Finset.sum_congr rfl (fun T _ => Finset.prod_congr rfl (fun j _ => ?_))
  simp only [Pi.add_apply, Finset.sum_apply]

end Main

end CM27

open CM27 in
/-- **Theorem III.27** (Intra-block logical non-Clifford gates), arXiv:2609.02999v1, p. 32. -/
theorem solution (n : ℕ) (C : F2Complex) (hC : C.IsChainComplex) (LB : LogicalBasis C)
    (φ : (iterHom n fun _ => C).ι → ZMod 2) (hφ : φ ∈ (iterHom n fun _ => C).cycles 0) :
    Preserves (vEll n C φ) C.codeSpace ∧
    ∃ P : (Fin LB.k → ZMod 2) → ZMod 2,
      (∀ s, vEll n C φ *ᵥ logState LB s = sgn2 (P s) • logState LB s) ∧
      ∀ (u : Fin (n + 1) → Fin LB.k → ZMod 2) (s : Fin LB.k → ZMod 2),
        iterDiff P u s = symLogForm n C LB φ u :=
  ⟨partA n C hC φ hφ, Ppoly n C LB φ, fun s => partB n C hC LB φ hφ s,
    fun u s => partC n C LB φ u s⟩
