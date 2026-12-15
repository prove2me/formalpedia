-- Prove2me | solution 1 for BurauFaithful.burau_injective_on_center
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T22:08:44.684945+00:00
-- url     : https://prove2.me/submissions/09fc0977-3127-430d-bf69-2df57f98c43e

import Mathlib
import Definitions.hex_f4.hex_8b.Def_BurauFaithful_UnreducedBurau

set_option autoImplicit false

/- Exponent sum and determinant through exp_zero from patunz, Prove2Me
   efa8dfc5-df03-49b2-8020-906ffcec3fed. Braid and Burau definitions by LG. -/
section
set_option autoImplicit false

open BraidsLinksMCG BurauFaithful LaurentPolynomial Matrix

namespace BurauAux

/-- The exponent sum `B_n → ℤ`. -/
noncomputable def expHom (n : ℕ) : ArtinBraidGroup n →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ : Fin (n - 1) => Multiplicative.ofAdd (1 : ℤ)) (by
    intro r hr
    simp only [braidRels, Set.mem_union] at hr
    rcases hr with ⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      group
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      group)

theorem expHom_sigma (n : ℕ) (i : Fin (n - 1)) :
    expHom n (sigma i) = Multiplicative.ofAdd (1 : ℤ) :=
  PresentedGroup.toGroup.of _

/-- The determinant of a Burau generator. -/
theorem det_burauMatrix {n : ℕ} (i : Fin (n - 1)) :
    (burauMatrix i : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).det = -T 1 := by
  unfold burauMatrix burauQ
  rw [vecMulVec_eq (Fin 1), det_one_add_replicateCol_mul_replicateRow, dot_burau_self]
  ring

/-- Evaluation at `t = 2`. -/
noncomputable def ev : LaurentPolynomial ℤ →+* ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)

theorem ev_T_one : ev (T 1) = 2 := by
  simp [ev]

/-- The determinant of the Burau representation, evaluated at `t = 2`. -/
noncomputable def D (n : ℕ) : ArtinBraidGroup n →* ℚˣ :=
  ((Units.map ev.toMonoidHom).comp Matrix.GeneralLinearGroup.det).comp (burauRep n)

theorem D_sigma (n : ℕ) (i : Fin (n - 1)) : ((D n (sigma i) : ℚˣ) : ℚ) = -2 := by
  have h1 : burauRep n (sigma i) = burauGen i := PresentedGroup.toGroup.of _
  show ev ((burauRep n (sigma i) : GL (Fin n) (LaurentPolynomial ℤ)) :
    Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).det = -2
  rw [h1]
  show ev (burauMatrix i : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)).det = -2
  rw [det_burauMatrix, map_neg, ev_T_one]

/-- The unit `-2`. -/
noncomputable def u : ℚˣ := Units.mk0 (-2 : ℚ) (by norm_num)

theorem D_eq (n : ℕ) : D n = (zpowersHom ℚˣ u).comp (expHom n) := by
  refine PresentedGroup.ext fun i => ?_
  apply Units.ext
  show ((D n (sigma i) : ℚˣ) : ℚ) = ((zpowersHom ℚˣ u (expHom n (sigma i)) : ℚˣ) : ℚ)
  rw [D_sigma, expHom_sigma]
  simp [u]

theorem neg_two_pow_ne_one (m : ℕ) (hm : m ≠ 0) : (-2 : ℚ) ^ m ≠ 1 := by
  intro h
  have h1 : |(-2 : ℚ) ^ m| = 1 := by rw [h, abs_one]
  rw [abs_pow] at h1
  have h2 : |(-2 : ℚ)| = 2 := by norm_num
  rw [h2] at h1
  have h3 : (1 : ℚ) < 2 ^ m := one_lt_pow₀ (by norm_num) hm
  linarith

theorem neg_two_zpow (k : ℤ) (h : (-2 : ℚ) ^ k = 1) : k = 0 := by
  rcases k with m | m
  · rw [Int.ofNat_eq_natCast, zpow_natCast] at h
    by_contra hne
    exact neg_two_pow_ne_one m (by simpa using hne) h
  · rw [zpow_negSucc, inv_eq_one] at h
    exact absurd h (neg_two_pow_ne_one (m + 1) (Nat.succ_ne_zero m))

/-- A braid in the kernel of the Burau representation has exponent sum zero. -/
theorem exp_zero (n : ℕ) (x : ArtinBraidGroup n) (hx : burauRep n x = 1) :
    Multiplicative.toAdd (expHom n x) = 0 := by
  have h1 : D n x = 1 := by
    simp [D, hx]
  rw [D_eq] at h1
  have h2 := congrArg (fun v : ℚˣ => (v : ℚ)) h1
  simp [u] at h2
  exact neg_two_zpow _ h2

end BurauAux

namespace Tiny
open BurauAux
theorem below_two (n : ℕ) (hn : n < 2) (z : ArtinBraidGroup n) : z = 1 := by
  have h : z ∈ (⊥ : Subgroup (ArtinBraidGroup n)) := by
    apply PresentedGroup.generated_by (braidRels n)
    intro i
    have := i.isLt
    omega
  exact h

theorem two (z : ArtinBraidGroup 2) (h : (expHom 2 z).toAdd = 0) : z = 1 := by
  let p : ArtinBraidGroup 2 := sigma (n:=2) 0
  have iden : (zpowersHom _ p).comp (expHom 2) = MonoidHom.id _ := by
    apply PresentedGroup.ext (rels:=braidRels 2)
    intro i
    change zpowersHom _ p (expHom 2 (sigma i)) = sigma (n:=2) i
    rw [expHom_sigma,zpowersHom_apply]
    fin_cases i
    exact zpow_one _
  have e := DFunLike.congr_fun iden z
  rw [MonoidHom.comp_apply,zpowersHom_apply,h,zpow_zero,MonoidHom.id_apply] at e
  exact e.symm

end Tiny

end

open BraidsLinksMCG
namespace Combing

abbrev G (n : ℕ) := ArtinBraidGroup (n+1)
abbrev K (n : ℕ) := FreeGroup (Fin n)
variable {n : ℕ}
def s (i : Fin n) : G n := sigma (n:=n+1) i

theorem far (i j : Fin n) (h : i.val+1 < j.val ∨ j.val+1 < i.val) : s i*s j = s j*s i := by
  have hm : FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹ ∈
      braidRels (n+1) := Or.inl ⟨i,j,by omega,rfl⟩
  have hv := PresentedGroup.one_of_mem hm
  simp only [map_mul,map_inv] at hv
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hv)

theorem adjacent (i j : Fin n) (h : i.val+1 = j.val) : s i*s j*s i = s j*s i*s j := by
  have hm : FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈ braidRels (n+1) :=
    Or.inr ⟨i,j,h.symm,rfl⟩
  have hv := PresentedGroup.one_of_mem hm
  simp only [map_mul,map_inv] at hv
  exact mul_inv_eq_one.mp hv

def T (i : Fin (n+1)) : G n :=
  if h : i.val < n then s (⟨i.val,h⟩ : Fin n) * T (⟨i.val+1,by omega⟩ : Fin (n+1)) else 1
termination_by n-i.val

@[simp] theorem T_last (n : ℕ) : T (Fin.last n) = 1 := by
  rw [T, dif_neg (by simp)]

theorem T_step (j : Fin n) : T j.castSucc = s j * T j.succ := by
  rw [T,dif_pos (show j.castSucc.val < n from j.isLt)]
  rfl

def A (j : Fin n) : G n := (T j.succ)⁻¹ * s j^2 * T j.succ
def embed (n : ℕ) : K n →* G n := FreeGroup.lift A
@[simp] theorem embed_of (j : Fin n) : embed n (FreeGroup.of j) = A j :=
  by simp [embed]

end Combing

namespace Combing
variable {n : ℕ}

theorem early (i : Fin n) (k : Fin (n+1)) (h : i.val+1 < k.val) :
    s i * T k = T k * s i := by
  by_cases hk : k.val < n
  · let j := (⟨k.val,hk⟩ : Fin n)
    have e : k = j.castSucc := rfl
    have h' : i.val+1 < j.succ.val := by simp [j]; omega
    have ih := early i j.succ h'
    rw [e, T_step, ← mul_assoc, far i j (Or.inl h), mul_assoc,ih,mul_assoc]
  · have e : k = Fin.last n := Fin.ext (by simp; omega)
    rw [e,T_last,mul_one,one_mul]
termination_by n-k.val
decreasing_by simp; omega

theorem late (i j : Fin n) (k : Fin (n+1)) (h : k.val ≤ i.val) (e : i.val+1 = j.val) :
    T k * s i = s j * T k := by
  rcases h.eq_or_lt with he|hlt
  · have e1 : k = i.castSucc := Fin.ext he
    have e2 : i.succ = j.castSucc := Fin.ext e
    have ih := early i j.succ (by simp;omega)
    rw [e1,T_step,e2,T_step]
    calc
      _ = s i * s j * s i * T j.succ := by simp only [mul_assoc,ih]
      _ = _ := by rw [adjacent _ _ e]; simp only [mul_assoc]
  · let l := (⟨k.val,by omega⟩ : Fin n)
    have e1 : k = l.castSucc := rfl
    have ih := late i j l.succ (by simp [l];omega) e
    have hc := far l j (Or.inl (by dsimp [l];omega))
    rw [e1,T_step,mul_assoc,ih,← mul_assoc,hc,mul_assoc]
termination_by n-k.val
decreasing_by simp; omega

end Combing

open BraidsLinksMCG
namespace Combing

variable {n : ℕ}

/-- Transport conjugation across a path. -/
private theorem transport {G' : Type*} [Group G'] {x y z : G'} (e : z*x = y*z) (v : G') :
    x * (z⁻¹*v*z) * x⁻¹ = z⁻¹ * (y*v*y⁻¹) * z := by
  have he : x = z⁻¹*(y*z) := by rw [← e]; group
  rw [he]
  group

private theorem local_right {G' : Type*} [Group G'] {x y : G'} (h : x*y*x = y*x*y) :
    x * y^2 * x⁻¹ = y⁻¹ * x^2 * y := by
  have he : x*y*x⁻¹ = y⁻¹*x*y := by
    calc
      _ = y⁻¹*(y*x*y)*x⁻¹ := by group
      _ = _ := by rw [← h]; group
  calc
    _ = (x*y*x⁻¹)^2 := by simp only [pow_two]; group
    _ = _ := by rw [he]; simp only [pow_two]; group

private theorem local_left {G' : Type*} [Group G'] {x y : G'} (h : x*y*x = y*x*y) :
    x * (y⁻¹*x^2*y) * x⁻¹ = (y⁻¹*x^2*y)⁻¹ * y^2 * (y⁻¹*x^2*y) := by
  have hc : x * (y*x^2*y) = (y*x^2*y) * x := by
    calc
      _ = (x*y*x)*x*y := by simp only [pow_two]; group
      _ = y*x*(y*x*y) := by rw [h]; group
      _ = _ := by rw [← h]; simp only [pow_two]; group
  calc
    _ = (x*y^2*x⁻¹)⁻¹ * (x*(y*x^2*y)) * x⁻¹ := by group
    _ = _ := by rw [local_right h, hc]; simp only [pow_two]; group

theorem move_right (i j : Fin n) (h : i.val+1 = j.val) :
    s i * A j * (s i)⁻¹ = A i := by
  have he : i.succ = j.castSucc := Fin.ext h
  have ht := (early i j.succ (by simp; omega)).symm
  unfold A
  rw [transport ht, local_right (adjacent i j h), he, T_step j]
  group

theorem move_left (i j : Fin n) (h : i.val+1 = j.val) :
    s i * A i * (s i)⁻¹ = (A i)⁻¹ * A j * A i := by
  have he : i.succ = j.castSucc := Fin.ext h
  have ht := (early i j.succ (by simp; omega)).symm
  have hai : A i = (T j.succ)⁻¹ * ((s j)⁻¹ * (s i)^2 * s j) * T j.succ := by
    rw [A, he, T_step j]
    group
  rw [hai, transport ht, local_left (adjacent i j h), A]
  group

private theorem distant_action (i j k : Fin n)
    (ht : T k.succ * s i = s j * T k.succ)
    (hf : j.val+1 < k.val ∨ k.val+1 < j.val) :
    s i * A k * (s i)⁻¹ = A k := by
  have hc : Commute (s j) (s k) := far j k hf
  unfold A
  rw [transport ht, (hc.pow_right 2).eq, mul_inv_cancel_right]

theorem move_far (i j k : Fin n) (h : i.val+1 = j.val) (hki : k ≠ i) (hkj : k ≠ j) :
    s i * A k * (s i)⁻¹ = A k := by
  by_cases hk : k.val < i.val
  · exact distant_action i j k (late i j k.succ (by simp; omega) h) (by omega)
  · exact distant_action i i k (early i k.succ (by simp; omega)).symm (by omega)

theorem unmove_left (i j : Fin n) (h : i.val+1 = j.val) :
    (s i)⁻¹ * A i * s i = A j := by
  rw [← move_right i j h]
  group

theorem unmove_right (i j : Fin n) (h : i.val+1 = j.val) :
    (s i)⁻¹ * A j * s i = A j * A i * (A j)⁻¹ := by
  calc
    _ = (s i)⁻¹ * ((s i * A j * (s i)⁻¹) * (s i * A i * (s i)⁻¹) *
          (s i * A j * (s i)⁻¹)⁻¹) * s i := by rw [move_right i j h, move_left i j h]; group
    _ = _ := by group

theorem unmove_far (i j k : Fin n) (h : i.val+1 = j.val) (hki : k ≠ i) (hkj : k ≠ j) :
    (s i)⁻¹ * A k * s i = A k := by
  calc
    _ = (s i)⁻¹ * (s i * A k * (s i)⁻¹) * s i := by rw [move_far i j k h hki hkj]
    _ = _ := by group

private theorem contains_A (i : Fin n) : A i ∈ (embed n).range := ⟨_, embed_of i⟩

private theorem shift_of_images (g : G n) (h : ∀ k, g * A k * g⁻¹ ∈ (embed n).range)
    (w : FreeGroup (Fin n)) : ∃ v, g * embed n w = embed n v * g := by
  let f := (MulAut.conj g).toMonoidHom.comp (embed n)
  have hw : f w ∈ (embed n).range := by
    induction w using FreeGroup.induction_on
    · rw [map_one]
      exact (embed n).range.one_mem
    · rename_i k
      change g * embed n (FreeGroup.of k) * g⁻¹ ∈ (embed n).range
      rw [embed_of]
      exact h k
    · rename_i i ih
      rw [map_inv]
      exact (embed n).range.inv_mem ih
    · rename_i i j hi hj
      rw [map_mul]
      exact (embed n).range.mul_mem hi hj
  obtain ⟨v,hv⟩ := hw
  change embed n v = g * embed n w * g⁻¹ at hv
  exact ⟨v, by rw [hv, inv_mul_cancel_right]⟩

theorem shift (i : Fin n) (hi : i.val+1 < n) (w : FreeGroup (Fin n)) :
    ∃ v, s i * embed n w = embed n v * s i := by
  let j : Fin n := ⟨i.val+1,hi⟩
  have h : i.val+1 = j.val := rfl
  refine shift_of_images _ (fun k => ?_) w
  by_cases hki : k = i
  · rw [hki, move_left i j h]
    exact (embed n).range.mul_mem ((embed n).range.mul_mem
      ((embed n).range.inv_mem (contains_A i)) (contains_A j)) (contains_A i)
  by_cases hkj : k = j
  · rw [hkj, move_right i j h]
    exact contains_A i
  rw [move_far i j k h hki hkj]
  exact contains_A k

theorem shift_inv (i : Fin n) (hi : i.val+1 < n) (w : FreeGroup (Fin n)) :
    ∃ v, (s i)⁻¹ * embed n w = embed n v * (s i)⁻¹ := by
  let j : Fin n := ⟨i.val+1,hi⟩
  have h : i.val+1 = j.val := rfl
  refine shift_of_images _ (fun k => ?_) w
  rw [inv_inv]
  by_cases hki : k = i
  · rw [hki, unmove_left i j h]
    exact contains_A j
  by_cases hkj : k = j
  · rw [hkj, unmove_right i j h]
    exact (embed n).range.mul_mem ((embed n).range.mul_mem
      (contains_A j) (contains_A i)) ((embed n).range.inv_mem (contains_A j))
  rw [unmove_far i j k h hki hkj]
  exact contains_A k

end Combing

namespace MarkedFree

open BraidsLinksMCG
open FreeGroup hiding map_mul map_inv

abbrev K (n : ℕ) := FreeGroup (Fin n)

variable {n : ℕ}

theorem center_bot (hn : 2 ≤ n) (w : K n) (h : ∀ y, y*w = w*y) : w = 1 := by
  cases e : w.toWord with
  | nil =>
    rw [← (mk_toWord : mk w.toWord = w), e]
    rfl
  | cons c cs =>
    let t : Fin n := if c.1.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have htc : t ≠ c.1 := by
      intro he
      have hh := congrArg Fin.val he
      unfold t at hh
      split at hh <;> simp only at hh <;> omega
    have red : IsReduced ((t,true) :: c :: cs) := by
      rw [isReduced_cons_cons]
      have hw : IsReduced (c :: cs) := e ▸ isReduced_toWord
      simp [hw, htc]
    have hs := toWord_mul_sublist w (of t)
    rw [← h, toWord_mul, toWord_of, e] at hs
    change (reduce ((t,true) :: c :: cs)).Sublist ((c :: cs) ++ [(t,true)]) at hs
    rw [isReduced_iff_reduce_eq.mp red] at hs
    have he := hs.eq_of_length (by simp)
    exact (htc (congrArg Prod.fst (List.cons.inj he).1)).elim

noncomputable section

private def substitution (a b : Fin n) : K n →* K n := FreeGroup.lift fun i =>
  if i = a then (of a)⁻¹ * of b * of a else if i = b then of a else of i

private def reverseSub (a b : Fin n) : K n →* K n := FreeGroup.lift fun i =>
  if i = a then of b else if i = b then of b * of a * (of b)⁻¹ else of i

private def twist (a b : Fin n) (ab : a ≠ b) : K n ≃* K n where
  toFun := substitution a b
  invFun := reverseSub a b
  left_inv x := by
    have he : (reverseSub a b).comp (substitution a b) = MonoidHom.id _ := by
      ext i
      by_cases h : i = a
      · subst i; simp [substitution, reverseSub, Ne.symm ab]; group
      by_cases g : i = b
      · subst i; simp [substitution, reverseSub, Ne.symm ab]
      simp [substitution, reverseSub, h, g]
    exact DFunLike.congr_fun he x
  right_inv x := by
    have he : (substitution a b).comp (reverseSub a b) = MonoidHom.id _ := by
      ext i
      by_cases h : i = a
      · subst i; simp [substitution, reverseSub, Ne.symm ab]
      by_cases g : i = b
      · subst i; simp [substitution, reverseSub, Ne.symm ab]; group
      simp [substitution, reverseSub, h, g]
    exact DFunLike.congr_fun he x
  map_mul' := map_mul (substitution a b)

/-- On deleting the marked point, a crossing away from it acts by
the Artin automorphism of the remaining two adjacent generators. -/
def H (n j : ℕ) : K n ≃* K n :=
  if hj : j+1 < n then twist ⟨j,by omega⟩ ⟨j+1,hj⟩ (by simp)
  else MulEquiv.refl _

private theorem H_apply (a b : Fin n) (hab : b.val = a.val + 1) (x : K n) :
    H n a.val x = substitution a b x := by
  have h : a.val + 1 < n := by omega
  rw [H, dif_pos h]
  have hb : (⟨a.val+1,h⟩ : Fin n) = b := Fin.ext hab.symm
  change substitution a ⟨a.val+1,h⟩ x = _
  rw [hb]

theorem H_left (a b : Fin n) (hab : b.val = a.val + 1) :
    H n a.val (of a) = (of a)⁻¹ * of b * of a := by
  rw [H_apply a b hab]
  simp [substitution]

theorem H_right (a b : Fin n) (hab : b.val = a.val + 1) :
    H n a.val (of b) = of a := by
  rw [H_apply a b hab]
  simp [substitution, show b ≠ a by omega]

theorem H_fixed (j : ℕ) (i : Fin n) (h : i.val ≠ j) (h' : i.val ≠ j+1) :
    H n j (of i) = of i := by
  unfold H
  split
  · change substitution _ _ (of i) = _
    simp [substitution, Fin.ext_iff, h, h']
  · rfl

private theorem H_adj (j : ℕ) (hj : j+2 < n) (x : K n) :
    H n j (H n (j+1) (H n j x)) = H n (j+1) (H n j (H n (j+1) x)) := by
  let a : Fin n := ⟨j, by omega⟩
  let b : Fin n := ⟨j+1, by omega⟩
  let c : Fin n := ⟨j+2, hj⟩
  have ab : a ≠ b := by simp [a,b]
  have ac : a ≠ c := by simp [a,c]
  have bc : b ≠ c := by simp [b,c]
  have e : ((substitution a b).comp (substitution b c)).comp (substitution a b) =
      ((substitution b c).comp (substitution a b)).comp (substitution b c) := by
    ext i
    by_cases hi : i = a
    · subst i; simp [substitution, ab, ac, Ne.symm ab, Ne.symm ac, Ne.symm bc]; group
    by_cases hj : i = b
    · subst i; simp [substitution, ab, ac, Ne.symm ab, Ne.symm ac, Ne.symm bc]
    by_cases hk : i = c
    · subst i; simp [substitution, ab, ac, Ne.symm ab, Ne.symm ac, Ne.symm bc]
    simp [substitution, hi, hj, hk]
  change H n a.val (H n b.val (H n a.val x)) = H n b.val (H n a.val (H n b.val x))
  simp only [H_apply a b rfl, H_apply b c rfl]
  exact DFunLike.congr_fun e x

private theorem H_far (j k : ℕ) (h : j + 2 ≤ k) (x : K n) :
    H n j (H n k x) = H n k (H n j x) := by
  by_cases hk : k+1 < n
  · let a : Fin n := ⟨j, by omega⟩
    let b : Fin n := ⟨j+1, by omega⟩
    let c : Fin n := ⟨k, by omega⟩
    let d : Fin n := ⟨k+1, hk⟩
    have hfix (v : Fin n) (hv : v.val < k) : H n k (of v) = of v :=
      H_fixed k v (by omega) (by omega)
    have hfix' (v : Fin n) (hv : k ≤ v.val) : H n j (of v) = of v :=
      H_fixed j v (by omega) (by omega)
    have e : (H n j).toMonoidHom.comp (H n k).toMonoidHom =
        (H n k).toMonoidHom.comp (H n j).toMonoidHom := by
      ext i
      change H n j (H n k (of i)) = H n k (H n j (of i))
      rcases lt_or_ge i.val k with hi | hi
      · rw [hfix i hi]
        change H n a.val (of i) = H n k (H n a.val (of i))
        simp only [H_apply a b rfl, substitution, FreeGroup.lift_apply_of]
        split_ifs <;> simp only [map_mul, map_inv, hfix a (by simp [a]; omega),
          hfix b (by simp [b]; omega), hfix i hi]
      · rw [hfix' i hi]
        change H n j (H n c.val (of i)) = H n c.val (of i)
        simp only [H_apply c d rfl, substitution, FreeGroup.lift_apply_of]
        split_ifs <;> simp only [map_mul, map_inv, hfix' c (by simp [c]),
          hfix' d (by simp [d]), hfix' i hi]
    exact DFunLike.congr_fun e x
  · simp [H, hk]


private def fibre (j : Fin n) (i : Fin (n+1)) : Equiv.Perm (K n) :=
  if i = j.castSucc then Equiv.mulLeft (of j)
  else if i = j.succ then 1
  else if i.val < j.val then (H n (j.val - 1)).toEquiv
  else (H n j.val).toEquiv

/-- A braid generator carries a marker along one strand. Crossing the marker
from its left endpoint contributes a translation in the free group. -/
def gen (j : Fin n) : Equiv.Perm (Fin (n+1) × K n) where
  toFun p := (Equiv.swap j.castSucc j.succ p.1, fibre j p.1 p.2)
  invFun p := (Equiv.swap j.castSucc j.succ p.1,
    (fibre j (Equiv.swap j.castSucc j.succ p.1)).symm p.2)
  left_inv := by rintro ⟨i,w⟩; simp
  right_inv := by rintro ⟨i,w⟩; simp

theorem gen_fst (j : Fin n) (i : Fin (n+1)) (w : K n) :
    (gen j (i,w)).1 = Equiv.swap j.castSucc j.succ i := rfl

theorem gen_left (j : Fin n) (w : K n) :
    gen j (j.castSucc,w) = (j.succ, of j * w) := by
  change (Equiv.swap j.castSucc j.succ j.castSucc, fibre j j.castSucc w) = _
  simp [fibre]

theorem gen_right (j : Fin n) (w : K n) :
    gen j (j.succ,w) = (j.castSucc,w) := by
  change (Equiv.swap j.castSucc j.succ j.succ, fibre j j.succ w) = _
  simp [fibre, show j.succ ≠ j.castSucc by simp [Fin.ext_iff]]

theorem gen_low (j : Fin n) (i : Fin (n+1)) (w : K n) (hi : i.val < j.val) :
    gen j (i,w) = (i, H n (j.val-1) w) := by
  have ha : i ≠ j.castSucc := by simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc]; omega
  have hb : i ≠ j.succ := by simp only [ne_eq, Fin.ext_iff, Fin.val_succ]; omega
  change (Equiv.swap j.castSucc j.succ i, fibre j i w) = _
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, fibre, if_neg ha, if_neg hb, if_pos hi]
  rfl

theorem gen_high (j : Fin n) (i : Fin (n+1)) (w : K n) (hi : j.val+1 < i.val) :
    gen j (i,w) = (i, H n j.val w) := by
  have ha : i ≠ j.castSucc := by simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc]; omega
  have hb : i ≠ j.succ := by simp only [ne_eq, Fin.ext_iff, Fin.val_succ]; omega
  change (Equiv.swap j.castSucc j.succ i, fibre j i w) = _
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, fibre, if_neg ha, if_neg hb, if_neg (by omega : ¬i.val < j.val)]
  rfl

theorem gen_adj (j k : Fin n) (h : k.val = j.val + 1) :
    gen j * gen k * gen j = gen k * gen j * gen k := by
  apply Equiv.ext
  rintro ⟨i,w⟩
  change gen j (gen k (gen j (i,w))) = gen k (gen j (gen k (i,w)))
  have hjk : k.castSucc = j.succ := Fin.ext h
  have hsub : k.val - 1 = j.val := by omega
  have hj0 : j.castSucc.val = j.val := rfl
  have hj1 : j.succ.val = j.val+1 := rfl
  have hk1 : k.succ.val = k.val+1 := rfl
  rcases (show i.val < j.val ∨ i = j.castSucc ∨ i = j.succ ∨ i = k.succ ∨
      k.val+1 < i.val by omega) with hi | rfl | rfl | rfl | hi
  · simp only [gen_low j i _ hi, gen_low k i _ (by omega : i.val < k.val), hsub]
    have haux := H_adj (j.val-1) (by omega) w
    rw [show j.val-1+1 = j.val by omega] at haux
    rw [haux]
  · rw [gen_left j, ← hjk, gen_left k, gen_high j k.succ _ (by omega),
      gen_low k j.castSucc _ (by omega), gen_left j, ← hjk, gen_left k, hsub,
      map_mul, H_right j k h, map_mul, H_left j k h]
    group
  · rw [gen_right j, gen_low k j.castSucc _ (by omega), gen_left j, ← hjk,
      gen_left k, gen_high j k.succ _ (by omega), gen_right k, hsub, map_mul, H_right j k h]
  · rw [gen_high j k.succ _ (by omega), gen_right k, hjk, gen_right j,
      gen_right k, hjk, gen_right j, gen_low k j.castSucc _ (by omega), hsub]
  · simp only [gen_high j i _ (by omega : j.val+1 < i.val), gen_high k i _ hi, h]
    rw [H_adj j.val (by omega) w]

theorem gen_far (j k : Fin n) (h : j.val + 2 ≤ k.val) :
    gen j * gen k = gen k * gen j := by
  apply Equiv.ext
  rintro ⟨i,w⟩
  change gen j (gen k (i,w)) = gen k (gen j (i,w))
  have hj0 : j.castSucc.val = j.val := rfl
  have hj1 : j.succ.val = j.val+1 := rfl
  have hk0 : k.castSucc.val = k.val := rfl
  have hk1 : k.succ.val = k.val+1 := rfl
  rcases (show i.val < j.val ∨ i = j.castSucc ∨ i = j.succ ∨
      (j.val+1 < i.val ∧ i.val < k.val) ∨ i = k.castSucc ∨ i = k.succ ∨
      k.val+1 < i.val by omega) with hi | rfl | rfl | ⟨hj,hk⟩ | rfl | rfl | hi
  · simp only [gen_low j i _ hi, gen_low k i _ (by omega : i.val < k.val)]
    rw [H_far _ _ (by omega : j.val-1+2 ≤ k.val-1)]
  · rw [gen_low k j.castSucc _ (by omega), gen_left j, gen_left j,
        gen_low k j.succ _ (by omega), map_mul, H_fixed (k.val-1) j (by omega) (by omega)]
  · rw [gen_low k j.succ _ (by omega), gen_right, gen_right, gen_low k j.castSucc _ (by omega)]
  · simp only [gen_high j i _ hj, gen_low k i _ hk]
    rw [H_far _ _ (by omega : j.val+2 ≤ k.val-1)]
  · rw [gen_left k, gen_high j k.succ _ (by omega), gen_high j k.castSucc _ (by omega),
        gen_left k, map_mul, H_fixed j.val k (by omega) (by omega)]
  · rw [gen_right k, gen_high j k.castSucc _ (by omega), gen_high j k.succ _ (by omega),
        gen_right k]
  · simp only [gen_high j i _ (by omega : j.val+1 < i.val), gen_high k i _ hi]
    rw [H_far _ _ h]

private theorem rels (r) (hr : r ∈ braidRels (n+1)) : FreeGroup.lift (gen (n := n)) r = 1 := by
  rcases hr with ⟨j,k,h,rfl⟩ | ⟨j,k,h,rfl⟩
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_iff_eq_mul]
    rcases (show j.val + 2 ≤ k.val ∨ k.val + 2 ≤ j.val by omega) with h' | h'
    · exact gen_far j k h'
    · exact (gen_far k j h').symm
  · rw [map_mul, map_inv, mul_inv_eq_one]
    simp only [map_mul, FreeGroup.lift_apply_of]
    exact gen_adj j k h

/-- The marked action keeps the position and the associated free word. -/
def action (n : ℕ) : ArtinBraidGroup (n+1) →* Equiv.Perm (Fin (n+1) × K n) :=
  PresentedGroup.toGroup (rels (n := n))

theorem action_sigma (j : Fin n) : action n (sigma (n := n+1) j) = gen j :=
  PresentedGroup.toGroup.of (rels (n := n)) (x := j)

end

end MarkedFree

namespace Combing

open MarkedFree

variable {n : ℕ}

/-- Moving the marker from the last strand to the left introduces no letters. -/
theorem action_T (i : Fin (n+1)) (v : FreeGroup (Fin n)) :
    action n (T i) (Fin.last n, v) = (i, v) := by
  induction i using Fin.reverseInduction
  · rw [T_last, map_one]
    rfl
  · rename_i j ih
    rw [T_step, map_mul, Equiv.Perm.mul_apply, ih, s, action_sigma, gen_right]

/-- A double crossing along the path contributes exactly one letter. -/
theorem action_A (j : Fin n) (v : FreeGroup (Fin n)) :
    action n (A j) (Fin.last n, v) = (Fin.last n, FreeGroup.of j * v) := by
  rw [A, map_mul, map_mul, map_inv, map_pow, s, action_sigma, pow_two,
    Equiv.Perm.mul_apply, action_T, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    gen_right, gen_left, ← action_T j.succ (FreeGroup.of j * v)]
  exact Equiv.symm_apply_apply _ _

theorem translate (u v : FreeGroup (Fin n)) :
    action n (embed n u) (Fin.last n, v) = (Fin.last n, u * v) := by
  induction u using FreeGroup.induction_on generalizing v
  · rw [map_one, map_one, one_mul]
    rfl
  · rename_i j
    rw [embed_of, action_A]
  · rename_i u ih
    rw [map_inv, map_inv]
    apply (action n (embed n (FreeGroup.of u))).injective
    rw [ih, mul_inv_cancel_left]
    exact Equiv.apply_symm_apply _ _
  · rename_i u u' hu hu'
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, hu', hu, mul_assoc]

end Combing

/- Deleting a marked strand. The crossing moves a mark at either end of the
   active pair. Else it descends to a crossing on the remaining strands.
   We retain the ordered Artin convention and the exponent sum of Det.lean. -/
namespace Delete
open BraidsLinksMCG
noncomputable section
variable {n : ℕ}

def weight (j : Fin n) (i : Fin (n+1)) : ArtinBraidGroup n :=
  if h : i.val < j.val then sigma ⟨j.val-1, by omega⟩
  else if h : j.val+1 < i.val then sigma ⟨j.val, by omega⟩ else 1

def gen (j : Fin n) : Equiv.Perm (Fin (n+1) × ArtinBraidGroup n) where
  toFun x := (Equiv.swap j.castSucc j.succ x.1, weight j x.1 * x.2)
  invFun x := let i := (Equiv.swap j.castSucc j.succ).symm x.1
              (i, (weight j i)⁻¹ * x.2)
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem gen_left (j : Fin n) (w : ArtinBraidGroup n) :
    gen j (j.castSucc,w) = (j.succ,w) := by
  simp [gen,weight]

@[simp] theorem gen_right (j : Fin n) (w : ArtinBraidGroup n) :
    gen j (j.succ,w) = (j.castSucc,w) := by
  simp [gen,weight]

theorem gen_low (j : Fin n) (i : Fin (n+1)) (w : ArtinBraidGroup n) (h : i.val < j.val) :
    gen j (i,w) = (i,sigma (n:=n) ⟨j.val-1,by omega⟩ * w) := by
  have ne : i ≠ j.castSucc := by intro e; rw [e] at h; simp at h
  have nf : i ≠ j.succ := by intro e; rw [e] at h; simp at h
  simp [gen,weight,h,Equiv.swap_apply_of_ne_of_ne ne nf]

theorem gen_high (j : Fin n) (i : Fin (n+1)) (w : ArtinBraidGroup n) (h : j.val+1 < i.val) :
    gen j (i,w) = (i,sigma (n:=n) ⟨j.val,by omega⟩ * w) := by
  have ne : i ≠ j.castSucc := by intro e; rw [e] at h; simp at h
  have nf : i ≠ j.succ := by intro e; rw [e] at h; simp at h
  simp [gen,weight,show ¬ i.val < j.val from by omega,h,Equiv.swap_apply_of_ne_of_ne ne nf]

private theorem far (i j : Fin (n-1)) (h : i.val+1 < j.val) :
    sigma (n:=n) i * sigma j = sigma j * sigma i := by
  have hm : FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹ ∈
      braidRels n := Or.inl ⟨i,j,by omega,rfl⟩
  have hv := PresentedGroup.one_of_mem hm
  simp only [map_mul,map_inv] at hv
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hv)

private theorem near (i j : Fin (n-1)) (h : i.val+1 = j.val) :
    sigma (n:=n) i * sigma j * sigma i = sigma j * sigma i * sigma j := by
  have hm : FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈ braidRels n :=
    Or.inr ⟨i,j,h.symm,rfl⟩
  have hv := PresentedGroup.one_of_mem hm
  simp only [map_mul,map_inv] at hv
  exact mul_inv_eq_one.mp hv

private theorem far_mul (k : Fin (n+1)) (w : ArtinBraidGroup n) (i j : Fin (n-1))
    (h : i.val+1 < j.val) :
    (k,sigma (n:=n) i * (sigma j * w)) = (k,sigma j * (sigma i * w)) := by
  rw [← mul_assoc,far i j h,mul_assoc]

private theorem near_mul (k : Fin (n+1)) (w : ArtinBraidGroup n) (i j : Fin (n-1))
    (h : i.val+1 = j.val) :
    (k,sigma (n:=n) i * (sigma j * (sigma i * w))) =
    (k,sigma j * (sigma i * (sigma j * w))) := by
  simp only [← mul_assoc,near i j h]

theorem gen_far (i j : Fin n) (h : i.val+1 < j.val) : gen i * gen j = gen j * gen i := by
  apply Equiv.ext
  rintro ⟨k,w⟩
  change gen i (gen j (k,w)) = gen j (gen i (k,w))
  by_cases hi : k.val < i.val
  · have hj : k.val < j.val := by omega
    simp only [gen_low i k _ hi, gen_low j k _ hj]
    apply far_mul
    dsimp
    omega
  by_cases hei : k.val = i.val
  · have ek : k = i.castSucc := Fin.ext hei
    rw [ek, gen_low j i.castSucc _ (by simp; omega), gen_left, gen_left,
        gen_low j i.succ _ (by simpa using h)]
  by_cases hsi : k.val = i.val+1
  · have ek : k = i.succ := Fin.ext hsi
    rw [ek, gen_low j i.succ _ (by simpa using h), gen_right, gen_right,
        gen_low j i.castSucc _ (by simp; omega)]
  have hh : i.val+1 < k.val := by omega
  by_cases hj : k.val < j.val
  · simp only [gen_high i k _ hh, gen_low j k _ hj]
    apply far_mul
    dsimp
    omega
  by_cases hej : k.val = j.val
  · have ek : k = j.castSucc := Fin.ext hej
    rw [ek,gen_left, gen_high i j.succ _ (by simp; omega),
        gen_high i j.castSucc _ (by simpa using h),gen_left]
  by_cases hsj : k.val = j.val+1
  · have ek : k = j.succ := Fin.ext hsj
    rw [ek,gen_right,gen_high i j.castSucc _ (by simpa using h),
        gen_high i j.succ _ (by simp; omega),gen_right]
  have h' : j.val+1 < k.val := by omega
  simp only [gen_high i k _ hh, gen_high j k _ h']
  apply far_mul
  exact h

theorem gen_near (i j : Fin n) (h : j.val = i.val+1) :
    gen i * gen j * gen i = gen j * gen i * gen j := by
  apply Equiv.ext
  rintro ⟨k,w⟩
  change gen i (gen j (gen i (k,w))) = gen j (gen i (gen j (k,w)))
  by_cases hi : k.val < i.val
  · have hj : k.val < j.val := by omega
    simp only [gen_low i k _ hi,gen_low j k _ hj]
    apply near_mul
    dsimp
    omega
  have e : i.succ = j.castSucc := Fin.ext h.symm
  have hl : i.castSucc.val < j.val := by simp; omega
  have hh : i.val+1 < j.succ.val := by simp; omega
  have shift (v : ArtinBraidGroup n) : gen j (i.castSucc,v) =
      (i.castSucc,sigma (n:=n) ⟨i.val,by omega⟩ * v) := by
    rw [gen_low j _ _ hl]
    have he : (⟨j.val-1,by omega⟩ : Fin (n-1)) = ⟨i.val,by omega⟩ := by
      apply Fin.ext
      dsimp
      omega
    rw [he]
  by_cases he : k.val = i.val
  · have ek : k = i.castSucc := Fin.ext he
    rw [ek,gen_left,e,gen_left,gen_high i j.succ _ hh,shift,gen_left,e,gen_left]
  by_cases hs : k.val = i.val+1
  · have ek : k = i.succ := Fin.ext hs
    rw [ek,gen_right,shift,gen_left,e,gen_left,gen_high i j.succ _ hh,gen_right]
  by_cases ht : k.val = j.val+1
  · have ek : k = j.succ := Fin.ext ht
    rw [ek,gen_high i j.succ _ hh,gen_right,← e,gen_right,gen_right,← e,gen_right,shift]
  have hi' : i.val+1 < k.val := by omega
  have hj' : j.val+1 < k.val := by omega
  simp only [gen_high i k _ hi',gen_high j k _ hj']
  apply near_mul
  exact h.symm

private theorem gen_rels (r) (hr : r ∈ braidRels (n+1)) :
    FreeGroup.lift (@gen n) r = 1 := by
  rcases hr with ⟨i,j,h,rfl⟩ | ⟨i,j,h,rfl⟩
  · simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
    apply mul_inv_eq_one.mpr
    apply mul_inv_eq_iff_eq_mul.mpr
    rcases (show i.val+1 < j.val ∨ j.val+1 < i.val from by omega) with h'|h'
    · exact gen_far i j h'
    · exact (gen_far j i h').symm
  · simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.mpr (gen_near i j h)

def act (n : ℕ) : ArtinBraidGroup (n+1) →* Equiv.Perm (Fin (n+1) × ArtinBraidGroup n) :=
  PresentedGroup.toGroup gen_rels

@[simp] theorem act_sigma (j : Fin n) :
    act n (sigma (n:=n+1) j) = gen j :=
  PresentedGroup.toGroup.of gen_rels (x := j)

end
end Delete

namespace Delete
open BraidsLinksMCG BurauAux
noncomputable section
variable {n : ℕ}

private def post (w : ArtinBraidGroup n) : Equiv.Perm (Fin (n+1) × ArtinBraidGroup n) where
  toFun x := (x.1,x.2*w)
  invFun x := (x.1,x.2*w⁻¹)
  left_inv x := by simp
  right_inv x := by simp

def pos (x : ArtinBraidGroup (n+1)) (i : Fin (n+1)) : Fin (n+1) := (act n x (i,1)).1

def dropB (x : ArtinBraidGroup (n+1)) (i : Fin (n+1)) : ArtinBraidGroup n := (act n x (i,1)).2

theorem act_eq (x : ArtinBraidGroup (n+1)) (i : Fin (n+1)) (w : ArtinBraidGroup n) :
    act n x (i,w) = (pos x i,dropB x i*w) := by
  have e : (MulAut.conj (post w)).toMonoidHom.comp (act n) = act n := by
    refine PresentedGroup.ext fun j => ?_
    change post w * act n (sigma (n:=n+1) j) * (post w)⁻¹ = act n (sigma (n:=n+1) j)
    rw [act_sigma,mul_inv_eq_iff_eq_mul]
    apply Equiv.ext
    rintro ⟨k,v⟩
    change (Equiv.swap j.castSucc j.succ k,weight (n:=n) j k * v * w) =
           (Equiv.swap j.castSucc j.succ k,weight (n:=n) j k * (v*w))
    rw [mul_assoc]
  have he := DFunLike.congr_fun e x
  change post w * act n x * (post w)⁻¹ = act n x at he
  rw [mul_inv_eq_iff_eq_mul] at he
  have h := congrArg (fun f : Equiv.Perm (Fin (n+1) × ArtinBraidGroup n) => f (i,1)) he
  change (pos x i,dropB x i*w) = act n x (i,1*w) at h
  rw [one_mul] at h
  exact h.symm

theorem pos_mul (x y : ArtinBraidGroup (n+1)) (i : Fin (n+1)) :
    pos (x*y) i = pos x (pos y i) := by
  change (act n (x*y) (i,1)).1 = _
  rw [map_mul,Equiv.Perm.mul_apply]
  have h := congrArg Prod.fst (act_eq x (pos y i) (dropB y i))
  exact h

theorem drop_mul (x y : ArtinBraidGroup (n+1)) (i : Fin (n+1)) :
    dropB (x*y) i = dropB x (pos y i) * dropB y i := by
  change (act n (x*y) (i,1)).2 = _
  rw [map_mul,Equiv.Perm.mul_apply]
  exact congrArg Prod.snd (act_eq x (pos y i) (dropB y i))

def posPerm (x : ArtinBraidGroup (n+1)) : Equiv.Perm (Fin (n+1)) where
  toFun := pos x
  invFun := pos x⁻¹
  left_inv i := by rw [← pos_mul,inv_mul_cancel]; simp [pos]
  right_inv i := by rw [← pos_mul,mul_inv_cancel]; simp [pos]

end
end Delete

namespace Delete
open BraidsLinksMCG BurauAux
noncomputable section
variable {n : ℕ}

def total (x : ArtinBraidGroup (n+1)) : ℤ :=
  ∑ i, (expHom n (dropB x i)).toAdd

def totalHom (n : ℕ) : ArtinBraidGroup (n+1) →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (total x)
  map_one' := by
    change total (1 : ArtinBraidGroup (n+1)) = 0
    simp [total,dropB]
  map_mul' x y := by
    change total (x*y) = total x + total y
    have add (a b : Multiplicative ℤ) : (a*b).toAdd = a.toAdd + b.toAdd := rfl
    simp only [total,drop_mul,map_mul,add,Finset.sum_add_distrib]
    exact congrArg (· + ∑ i, (expHom n (dropB y i)).toAdd)
      (Equiv.sum_comp (posPerm y) (fun i => (expHom n (dropB x i)).toAdd))

theorem total_sigma (j : Fin n) :
    total (sigma (n:=n+1) j) = (n:ℤ)-1 := by
  have hi (i : Fin (n+1)) : (expHom n (dropB (sigma (n:=n+1) j) i)).toAdd =
      (1:ℤ) - (if i = j.castSucc then 1 else 0) - (if i = j.succ then 1 else 0) := by
    rw [dropB,act_sigma]
    have hne : j.castSucc ≠ j.succ := by intro e; have := congrArg Fin.val e; simp at this
    by_cases he : i = j.castSucc
    · subst i
      simp [hne]
    by_cases hs : i = j.succ
    · subst i
      simp [hne.symm]
    rw [if_neg he,if_neg hs]
    have ha : i.val ≠ j.val := fun h => he (Fin.ext h)
    have hb : i.val ≠ j.val+1 := fun h => hs (Fin.ext h)
    rcases (show i.val < j.val ∨ j.val+1 < i.val from by omega) with h|h
    · rw [gen_low j i _ h]
      simp [expHom_sigma]
    · rw [gen_high j i _ h]
      simp [expHom_sigma]
  simp only [total,hi,Finset.sum_sub_distrib]
  simp

theorem total_eq (n : ℕ) : totalHom n =
    (zpowersHom (Multiplicative ℤ) (Multiplicative.ofAdd ((n:ℤ)-1))).comp (expHom (n+1)) := by
  refine PresentedGroup.ext fun j => ?_
  change Multiplicative.ofAdd (total (sigma (n:=n+1) j)) =
    zpowersHom (Multiplicative ℤ) (Multiplicative.ofAdd ((n:ℤ)-1)) (expHom (n+1) (sigma j))
  rw [total_sigma,expHom_sigma]
  simp

theorem total_zero (z : ArtinBraidGroup (n+1)) (he : (expHom (n+1) z).toAdd = 0) :
    total z = 0 := by
  change totalHom n z = 1
  rw [total_eq,MonoidHom.comp_apply,show expHom (n+1) z = 1 from he,map_one]

end
end Delete

namespace Delete
open BraidsLinksMCG BurauAux
noncomputable section
variable {n : ℕ}

theorem comm_gen (z : ArtinBraidGroup (n+1)) (hz : z ∈ Subgroup.center _)
    (j : Fin n) (i : Fin (n+1)) (v : ArtinBraidGroup n) :
    gen j (act n z (i,v)) = act n z (gen j (i,v)) := by
  have h := congrArg (act n) (Subgroup.mem_center_iff.mp hz (sigma (n:=n+1) j))
  rw [map_mul,map_mul,act_sigma] at h
  exact congrArg (fun f : Equiv.Perm (Fin (n+1) × ArtinBraidGroup n) => f (i,v)) h

theorem fixed_last (hn : 2 ≤ n) (z : ArtinBraidGroup (n+1)) (hz : z ∈ Subgroup.center _) :
    pos z (Fin.last n) = Fin.last n := by
  let k := pos z (Fin.last n)
  have fixed (j : Fin n) (hj : j.val + 1 < n) : Equiv.swap j.castSucc j.succ k = k := by
    have hc := comm_gen z hz j (Fin.last n) 1
    rw [gen_high j (Fin.last n) _ hj] at hc
    have he := congrArg Prod.fst hc
    rw [act_eq z (Fin.last n) (sigma (n:=n) ⟨j.val,by omega⟩ * 1)] at he
    exact he
  change k = Fin.last n
  by_cases h : k.val = n
  · exact Fin.ext h
  by_cases hs : k.val+1 < n
  · let j : Fin n := ⟨k.val,by omega⟩
    have hj : k = j.castSucc := rfl
    have hf := fixed j hs
    rw [hj,Equiv.swap_apply_left] at hf
    have := congrArg Fin.val hf
    simp at this
  · let j : Fin n := ⟨k.val-1,by omega⟩
    have hj : k = j.succ := by apply Fin.ext; simp [j]; omega
    have hf := fixed j (by dsimp [j]; omega)
    rw [hj,Equiv.swap_apply_right] at hf
    have := congrArg Fin.val hf
    simp at this

theorem uniform (hn : 2 ≤ n) (z : ArtinBraidGroup (n+1)) (hz : z ∈ Subgroup.center _)
    (i : Fin (n+1)) : act n z (i,1) = (i,dropB z (Fin.last n)) := by
  have base : act n z (Fin.last n,1) = (Fin.last n,dropB z (Fin.last n)) :=
    Prod.ext (fixed_last hn z hz) rfl
  suffices ∀ m : ℕ, ∀ k : Fin (n+1), n-k.val ≤ m →
      act n z (k,1) = (k,dropB z (Fin.last n)) from this n i (by omega)
  intro m
  induction m with
  | zero =>
    intro k hk
    have e : k = Fin.last n := by apply Fin.ext; simp; omega
    rwa [e]
  | succ m ih =>
    intro k hk
    by_cases h : k.val = n
    · have e : k = Fin.last n := Fin.ext h
      rwa [e]
    let j : Fin n := ⟨k.val,by omega⟩
    have hc := comm_gen z hz j j.succ 1
    rw [ih j.succ (by simp [j]; omega),gen_right,gen_right] at hc
    exact hc.symm

end
end Delete

namespace Delete
open BraidsLinksMCG BurauAux
noncomputable section
variable {n : ℕ}

theorem cent_delete (hn : 2 ≤ n) (z : ArtinBraidGroup (n+1)) (hz : z ∈ Subgroup.center _)
    (he : (BurauAux.expHom (n+1) z).toAdd = 0) :
    ∃ y : ArtinBraidGroup n, y ∈ Subgroup.center _ ∧ (BurauAux.expHom n y).toAdd = 0 ∧
      act n z (Fin.last n,1) = (Fin.last n,y) := by
  let y := dropB z (Fin.last n)
  have hall (i : Fin (n+1)) (w : ArtinBraidGroup n) : act n z (i,w) = (i,y*w) := by
    rw [act_eq,pos,dropB,uniform hn z hz]
  refine ⟨y,?_,?_,uniform hn z hz (Fin.last n)⟩
  · have hconj : (MulAut.conj y).toMonoidHom = MonoidHom.id (ArtinBraidGroup n) := by
      refine PresentedGroup.ext fun k => ?_
      change y * sigma (n:=n) k * y⁻¹ = sigma (n:=n) k
      rw [mul_inv_eq_iff_eq_mul]
      let j : Fin n := ⟨k.val,by omega⟩
      have hj : j.val+1 < (Fin.last n).val := by dsimp [j]; omega
      have hc := comm_gen z hz j (Fin.last n) 1
      rw [hall,gen_high j _ _ hj,gen_high j _ _ hj,hall] at hc
      simp only [mul_one] at hc
      exact (congrArg Prod.snd hc).symm
    apply Subgroup.mem_center_iff.mpr
    intro x
    have h := DFunLike.congr_fun hconj x
    change y*x*y⁻¹ = x at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  · have hd (i : Fin (n+1)) : dropB z i = y := by
      have h := congrArg Prod.snd (uniform hn z hz i)
      exact h
    have h := total_zero z he
    simp only [total,hd,Finset.sum_const,Finset.card_univ,Fintype.card_fin, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)

end
end Delete

open BraidsLinksMCG
namespace Combing

noncomputable section

variable {n : ℕ}

def smaller (j : Fin (n-1)) : Fin n := ⟨j.val, by omega⟩

private theorem inclusion_rels (w) (hw : w ∈ braidRels n) :
    FreeGroup.lift (fun j : Fin (n-1) => s (smaller j)) w = 1 := by
  rcases hw with ⟨i,j,h,rfl⟩ | ⟨i,j,h,rfl⟩
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [far (smaller i) (smaller j) (by dsimp [smaller]; omega)]
    group
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.mpr (adjacent (smaller i) (smaller j) h.symm)

def inclusion (n : ℕ) : ArtinBraidGroup n →* G n :=
  PresentedGroup.toGroup (inclusion_rels (n := n))

@[simp] theorem inclusion_sigma (i : Fin (n-1)) :
    inclusion n (sigma (n := n) i) = s (smaller i) :=
  PresentedGroup.toGroup.of (inclusion_rels (n := n)) (x := i)

/-- Factorization through a strand path, then a word in loops of the marked
strand, and finally the inclusion of the braid obtained by deletion. -/
def form (y : G n) (a : Fin (n+1) × ArtinBraidGroup n) : Prop :=
  ∃ w, y = T a.1 * embed n w * inclusion n a.2

private theorem outside (g y : G n) (i : Fin (n+1)) (x : ArtinBraidGroup n)
    (j : Fin (n-1)) (h : g * T i = T i * s (smaller j)) :
    form y (i,x) ↔ form (g*y) (i,sigma (n := n) j * x) := by
  have hj : (smaller j).val+1 < n := by dsimp [smaller]; omega
  have move (w v : K n) (he : s (smaller j)*embed n w = embed n v*s (smaller j)) :
      g * (T i * embed n w * inclusion n x) =
        T i * embed n v * inclusion n (sigma (n := n) j * x) := by
    rw [map_mul, inclusion_sigma, ← mul_assoc, ← mul_assoc, h,
      mul_assoc (T i) (s (smaller j)), he]
    simp only [mul_assoc]
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨v,hv⟩ := shift (smaller j) hj w
    exact ⟨v,move _ _ hv⟩
  · rintro ⟨v,hv⟩
    obtain ⟨w,hw⟩ := shift_inv (smaller j) hj v
    have he : s (smaller j)*embed n w = embed n v*s (smaller j) := by
      calc
        _ = s (smaller j)*(embed n w*(s (smaller j))⁻¹)*s (smaller j) := by group
        _ = _ := by rw [← hw]; group
    exact ⟨w,mul_left_cancel (hv.trans (move _ _ he).symm)⟩

private theorem marked_left (j : Fin n) (y : G n) (x : ArtinBraidGroup n) :
    form y (j.castSucc,x) ↔ form (s j*y) (j.succ,x) := by
  have move (w : K n) :
      s j * (T j.castSucc * embed n w * inclusion n x) =
        T j.succ * embed n (FreeGroup.of j * w) * inclusion n x := by
    rw [T_step, map_mul, embed_of, A, pow_two]
    group
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,move w⟩
  · rintro ⟨v,hv⟩
    have he := move ((FreeGroup.of j)⁻¹ * v)
    rw [mul_inv_cancel_left] at he
    exact ⟨_,mul_left_cancel (hv.trans he.symm)⟩

private theorem marked_right (j : Fin n) (y : G n) (x : ArtinBraidGroup n) :
    form y (j.succ,x) ↔ form (s j*y) (j.castSucc,x) := by
  have move (w : K n) :
      s j * (T j.succ * embed n w * inclusion n x) =
        T j.castSucc * embed n w * inclusion n x := by
    rw [T_step]
    simp only [mul_assoc]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w,move w⟩
  · rintro ⟨v,hv⟩
    exact ⟨v,mul_left_cancel (hv.trans (move v).symm)⟩

theorem form_gen (j : Fin n) (y : G n) (a : Fin (n+1) × ArtinBraidGroup n) :
    form y a ↔ form (s j*y) (Delete.gen j a) := by
  obtain ⟨i,x⟩ := a
  by_cases hl : i.val < j.val
  · rw [Delete.gen_low j i x hl]
    apply outside
    symm
    exact late _ _ _ (by dsimp [smaller]; omega) (by dsimp [smaller]; omega)
  by_cases hh : j.val+1 < i.val
  · rw [Delete.gen_high j i x hh]
    apply outside
    exact early j i hh
  by_cases he : i.val = j.val
  · have eq : i = j.castSucc := Fin.ext he
    rw [eq, Delete.gen_left]
    exact marked_left j y x
  · have eq : i = j.succ := Fin.ext (by simp; omega)
    rw [eq, Delete.gen_right]
    exact marked_right j y x

private def preserves_form (act : G n →* Equiv.Perm (Fin (n+1) × ArtinBraidGroup n)) :
    Subgroup (G n) where
  carrier := {z | ∀ y a, form y a ↔ form (z*y) (act z a)}
  one_mem' := by
    intro y a
    simp
  mul_mem' := by
    intro x z hx hz y a
    rw [map_mul, Equiv.Perm.mul_apply, mul_assoc]
    exact (hz y a).trans (hx _ _)
  inv_mem' := by
    intro x hx y a
    rw [map_inv]
    have h := hx (x⁻¹*y) ((act x)⁻¹ a)
    simpa using h.symm

theorem represented_of_action
    (act : G n →* Equiv.Perm (Fin (n+1) × ArtinBraidGroup n))
    (hact : ∀ j : Fin n, act (s j) = Delete.gen j)
    (z : G n) (h : act z (Fin.last n,1) = (Fin.last n,1)) : ∃ w, embed n w = z := by
  have hall : z ∈ preserves_form act := by
    apply PresentedGroup.generated_by (braidRels (n+1)) (preserves_form act)
    intro j
    change s j ∈ preserves_form act
    intro y a
    rw [hact]
    exact form_gen j y a
  have he : form (1 : G n) (Fin.last n,1) := ⟨1,by simp⟩
  have hh := (hall 1 (Fin.last n,1)).mp he
  rw [mul_one,h] at hh
  obtain ⟨w,hw⟩ := hh
  exact ⟨w, by simpa using hw.symm⟩

theorem represented (z : G n)
    (h : Delete.act n z (Fin.last n,1) = (Fin.last n,1)) : ∃ w, embed n w = z :=
  represented_of_action (Delete.act n) Delete.act_sigma z h

end
end Combing

namespace Combing
open BraidsLinksMCG BurauAux

/-- The exponent sum separates central braids, by deleting one marked strand. -/
theorem central (n : ℕ) (z : ArtinBraidGroup n) (hz : z ∈ Subgroup.center _)
    (he : (expHom n z).toAdd = 0) : z = 1 := by
  induction n with
  | zero => exact Tiny.below_two 0 (by decide) z
  | succ n ih =>
    by_cases h : 2 ≤ n
    · obtain ⟨y,hy,ey,del⟩ := Delete.cent_delete h z hz he
      rw [ih y hy ey] at del
      obtain ⟨w,rfl⟩ := represented z del
      have hw : w = 1 := by
        apply MarkedFree.center_bot h w
        intro v
        have e := congrArg (MarkedFree.action n) (Subgroup.mem_center_iff.mp hz (embed n v))
        rw [map_mul,map_mul] at e
        have hv := DFunLike.congr_fun e (Fin.last n,1)
        simp only [Equiv.Perm.mul_apply,translate,mul_one,Prod.mk.injEq,true_and] at hv
        exact hv
      rw [hw,map_one]
    · have hn : n = 0 ∨ n = 1 := by omega
      rcases hn with rfl | rfl
      · exact Tiny.below_two 1 (by decide) z
      · exact Tiny.two z he

theorem result (n : ℕ) (z : ArtinBraidGroup n)
    (hz : z ∈ Subgroup.center (ArtinBraidGroup n))
    (hρ : BurauFaithful.burauRep n z = 1) : z = 1 :=
  central n z hz (exp_zero n z hρ)

end Combing


open BurauFaithful

theorem solution (n : ℕ) (z : BraidsLinksMCG.ArtinBraidGroup n)
    (hz : z ∈ Subgroup.center (BraidsLinksMCG.ArtinBraidGroup n))
    (hρ : burauRep n z = 1) : z = 1 := by
  exact Combing.result n z hz hρ
