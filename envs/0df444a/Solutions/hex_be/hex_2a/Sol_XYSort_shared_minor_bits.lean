-- Prove2me | solution 1 for XYSort.shared_minor_bits
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T21:36:33.915678+00:00
-- url     : https://prove2.me/submissions/7ce80646-881f-4a30-91e1-6e6de08319bd

import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Matrix Finset
namespace XYSort
open Finset
noncomputable section
variable {m q : ℕ} (F : Fin m → Fin q → ℝ)

private def minorValues : Finset ℝ :=
  insert (1:ℝ) (((range (q+1)).biUnion fun r =>
    (univ : Finset ((Fin r ↪ Fin m) × (Fin r ↪ Fin q))).image fun e =>
      |(Matrix.of (fun i j => F (e.1 i) (e.2 j))).det|).filter (fun x => 0 < x))

private theorem mem_minorValues (x : ℝ) :
    x ∈ minorValues F ↔ 0 < x ∧
      ∃ (r : ℕ) (f : Fin r → Fin m) (c : Fin r → Fin q),
        Function.Injective f ∧ Function.Injective c ∧
          |(Matrix.of (fun i j => F (f i) (c j))).det| = x := by
  constructor
  · intro hx
    rcases mem_insert.mp hx with rfl|hx
    · refine ⟨zero_lt_one,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
      rw [Matrix.det_isEmpty,abs_one]
    obtain ⟨mem,pos⟩ := mem_filter.mp hx
    obtain ⟨r,_,h⟩ := mem_biUnion.mp mem
    obtain ⟨⟨f,c⟩,_,eq⟩ := mem_image.mp h
    exact ⟨pos,r,f,c,f.injective,c.injective,eq⟩
  · rintro ⟨pos,r,f,c,hf,hc,eq⟩
    have hr : r ≤ q := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective c hc
    apply mem_insert_of_mem
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨r,mem_range.mpr (Nat.lt_succ_of_le hr),
      mem_image.mpr ⟨(⟨f,hf⟩,⟨c,hc⟩),mem_univ _,eq⟩⟩,pos⟩

private theorem empty_minor : 1 ∈ minorValues F := by
  exact mem_insert_self ..

private def minMinor : ℝ := (minorValues F).min' ⟨1,empty_minor F⟩
private def maxMinor : ℝ := (minorValues F).max' ⟨1,empty_minor F⟩
private def minorRatio : ℝ := maxMinor F / minMinor F

private theorem minMinor_mem : minMinor F ∈ minorValues F := min'_mem _ _
private theorem maxMinor_mem : maxMinor F ∈ minorValues F := max'_mem _ _
private theorem minMinor_pos : 0 < minMinor F := ((mem_minorValues F _).mp (minMinor_mem F)).1
private theorem minMinor_le_one : minMinor F ≤ 1 := min'_le _ _ (empty_minor F)
private theorem one_le_maxMinor : 1 ≤ maxMinor F := le_max' _ _ (empty_minor F)
private theorem one_le_minorRatio : 1 ≤ minorRatio F := by
  rw [minorRatio,le_div_iff₀ (minMinor_pos F),one_mul]
  exact (minMinor_le_one F).trans (one_le_maxMinor F)

private theorem minorRatio_attained :
    ∃ (r t : ℕ) (f : Fin r → Fin m) (c : Fin r → Fin q)
        (g : Fin t → Fin m) (b : Fin t → Fin q),
      Function.Injective f ∧ Function.Injective c ∧ Function.Injective g ∧
      Function.Injective b ∧ (Matrix.of (fun i j => F (g i) (b j))).det ≠ 0 ∧
      minorRatio F = |(Matrix.of (fun i j => F (f i) (c j))).det| /
        |(Matrix.of (fun i j => F (g i) (b j))).det| := by
  obtain ⟨_,r,f,c,hf,hc,eq₁⟩ := (mem_minorValues F _).mp (maxMinor_mem F)
  obtain ⟨pos,t,g,b,hg,hb,eq₂⟩ := (mem_minorValues F _).mp (minMinor_mem F)
  refine ⟨r,t,f,c,g,b,hf,hc,hg,hb,abs_pos.mp (eq₂.symm ▸ pos),?_⟩
  rw [eq₁,eq₂,minorRatio]

end
end XYSort

namespace XYSort
private def ell (n : ℕ) := Nat.clog 2 (2*n)
namespace NormalSolve
private noncomputable def minorBits (n : ℕ) (D : ℝ) := ell n + Nat.clog 2 ⌈D⌉₊

private theorem minorBits_iff (n t : ℕ) (D : ℝ) :
    minorBits n D ≤ ell n + t ↔ D ≤ 2^t := by
  rw [minorBits,Nat.add_le_add_iff_left,Nat.clog_le_iff_le_pow (by decide : 1 < 2),Nat.ceil_le]
  simp
end NormalSolve
end XYSort

namespace XYSort.Claim55
open Finset Matrix NormalSolve

private theorem det_nat_bound {J : Type} [Fintype J] [DecidableEq J] {n w b : ℕ}
    (_hn : 2 ≤ n) (size : Fintype.card J ≤ n^w) (A : Matrix J J ℤ)
    (ha : ∀ i j, (A i j).natAbs ≤ n^b) : A.det.natAbs ≤ n^((w+b)*Fintype.card J) := by
  let N := Fintype.card J
  let absHom : ℤ →* ℕ :=
    { toFun := Int.natAbs, map_one' := Int.natAbs_one, map_mul' := Int.natAbs_mul }
  rw [Matrix.det_apply']
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm J, ∏ _ : J, n^b := by
      apply sum_le_sum
      intro σ _
      rw [Int.cast_id,Int.natAbs_mul,Int.units_natAbs,one_mul]
      exact (map_prod absHom (fun i => A (σ i) i) univ).le.trans
        (prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => ha (σ i) i))
    _ = N.factorial * (n^b)^N := by simp [Fintype.card_perm,N]
    _ ≤ (n^w)^N * (n^b)^N :=
      Nat.mul_le_mul_right _ ((Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left size N))
    _ = _ := by rw [← mul_pow,← pow_add,← pow_mul]

variable {ι : Type} [Fintype ι]

private theorem factor_bound (x : ℝ) (hx : 1 ≤ x) :
    (2:ℝ)^(Nat.clog 2 ⌈x⌉₊) ≤ 2*x := by
  cases eq : Nat.clog 2 ⌈x⌉₊ with
  | zero => rw [pow_zero]; linarith
  | succ k =>
    have h : (2:ℝ)^k < x := by
      by_contra! le
      have t := (minorBits_iff 1 k x).mpr le
      rw [minorBits,eq] at t
      omega
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left h.le (by norm_num)

private theorem bit_sum (D : ι → ℝ) (n a : ℕ) (hn : 2 ≤ n)
    (hd : ∀ i, 1 ≤ D i) (h : ∏ i, D i ≤ (n:ℝ)^a) :
    ∑ i, minorBits n (D i) ≤ (2*Fintype.card ι + a)*ell n := by
  let N := Fintype.card ι
  have he : 1 ≤ ell n := Nat.clog_pos (by decide) (by omega : 1 < 2*n)
  have hn' : (n:ℝ) ≤ 2^(ell n) := by
    exact_mod_cast (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) (2*n))
  have hlog : (∑ i, Nat.clog 2 ⌈D i⌉₊) ≤ N + a*ell n := by
    apply (pow_le_pow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp
    calc
      _ = ∏ i, (2:ℝ)^Nat.clog 2 ⌈D i⌉₊ := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ i, 2 * D i := prod_le_prod (fun _ _ => by positivity) (fun i _ => factor_bound _ (hd i))
      _ = (2:ℝ)^N * ∏ i, D i := by rw [prod_mul_distrib,prod_const,card_univ]
      _ ≤ (2:ℝ)^N * (2^(ell n))^a :=
        mul_le_mul_of_nonneg_left (h.trans (pow_le_pow_left₀ (by positivity) hn' _)) (by positivity)
      _ = (2:ℝ)^(N+a*ell n) := by rw [← pow_mul,Nat.mul_comm (ell n),pow_add]
  simp only [minorBits,sum_add_distrib,sum_const,card_univ,smul_eq_mul]
  have : N ≤ N * ell n := Nat.le_mul_of_pos_right N he
  change N * ell n + _ ≤ (2*N+a)*ell n
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

end XYSort.Claim55

namespace XYSort.Claim55
open Matrix Finset
variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {m q : ι → ℕ}

private noncomputable def component (P : Matrix κ κ ℤ) (g e : κ → ℤ) :=
  ∑ j, (∑ t, (g t:ℝ) * (P.map (Int.cast : ℤ → ℝ))⁻¹ t j) * (e j:ℝ)

private structure Shared (κ : Type) [Fintype κ] [DecidableEq κ]
    (F : ∀ i, Fin (m i) → Fin (q i) → ℝ) (L : ℕ) where
  P : Matrix κ κ ℤ
  unit : IsUnit (P.map (Int.cast : ℤ → ℝ))
  label : ι → ℕ
  unique : Function.Injective label
  G : ∀ i, Fin (m i) → κ → ℤ
  E : ∀ i, Fin (q i) → κ → ℤ
  R : ∀ i, Fin (m i) → Fin (q i) → ℤ
  bp : ∀ i j, (P i j).natAbs ≤ L
  bg : ∀ i j a, (G i j a).natAbs ≤ L
  be : ∀ i k a, (E i k a).natAbs ≤ L
  br : ∀ i j k, (R i j k).natAbs ≤ L
  entry : ∀ i j k, F i j k = (R i j k:ℝ) + component P (G i j) (E i k)
  upper : ∀ i h, label i < label h → ∀ j k, component P (G i j) (E h k) = 0

namespace Shared
variable {F : ∀ i, Fin (m i) → Fin (q i) → ℝ} {L : ℕ}
    (A : Shared κ F L) {r : ι → ℕ}
    (f : ∀ i, Fin (r i) → Fin (m i)) (c : ∀ i, Fin (r i) → Fin (q i))

private abbrev Index (r : ι → ℕ) := Σ i, Fin (r i)
private def left : Matrix (Index r) κ ℤ := Matrix.of fun x => A.G x.1 (f x.1 x.2)
private def top : Matrix κ (Index r) ℤ := Matrix.of fun t x => - A.E x.1 (c x.1 x.2) t

variable [DecidableEq ι]
private def localPart : Matrix (Index r) (Index r) ℤ :=
  Matrix.of fun x y => if h : x.1 = y.1 then
    A.R x.1 (f x.1 x.2) (h.symm ▸ (c y.1 y.2)) else 0

private def augmented : Matrix (κ ⊕ Index r) (κ ⊕ Index r) ℤ :=
  fromBlocks A.P (A.top c) (A.left f) (A.localPart f c)

private theorem augmented_bound (x y : κ ⊕ Index r) : (A.augmented f c x y).natAbs ≤ L := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact A.bp x y
    | inr y =>
      change (-A.E y.1 (c y.1 y.2) x).natAbs ≤ L
      rw [Int.natAbs_neg]
      exact A.be _ _ _
  | inr x =>
    cases y with
    | inl y => exact A.bg _ _ _
    | inr y =>
      change (A.localPart f c x y).natAbs ≤ L
      rw [localPart,of_apply]
      split
      · exact A.br _ _ _
      · exact Nat.zero_le _

omit [DecidableEq ι] in
private theorem mul_entry (i h : ι) (j : Fin (r i)) (k : Fin (r h)) :
    (((A.left f).map (Int.cast : ℤ → ℝ) * (A.P.map (Int.cast : ℤ → ℝ))⁻¹) *
      (A.top c).map (Int.cast : ℤ → ℝ)) ⟨i,j⟩ ⟨h,k⟩ =
      -component A.P (A.G i (f i j)) (A.E h (c h k)) := by
  simp only [Matrix.mul_apply,left,top,Matrix.map_apply,of_apply,
    Int.cast_neg,mul_neg,sum_neg_distrib,component]

end Shared
end XYSort.Claim55

namespace XYSort.Claim55
open Matrix Finset

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {r : ι → ℕ}

private noncomputable def schur {μ : Type} (P : Matrix κ κ ℤ)
    (E : Matrix κ μ ℤ) (G : Matrix μ κ ℤ) (R : Matrix μ μ ℤ) : Matrix μ μ ℝ :=
  R.map (Int.cast : ℤ → ℝ) - G.map (Int.cast : ℤ → ℝ) *
    (P.map (Int.cast : ℤ → ℝ))⁻¹ * E.map (Int.cast : ℤ → ℝ)

private def fiberEquiv (r : ι → ℕ) (i : ι) :
    Fin (r i) ≃ {a : Σ i, Fin (r i) // a.1 = i} where
  toFun x := ⟨⟨i,x⟩,rfl⟩
  invFun a := Fin.cast (congrArg r a.2) a.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨j,x⟩,h⟩
    change j = i at h
    subst j
    rfl

private theorem blocks_det (S : Matrix (Σ i, Fin (r i)) (Σ i, Fin (r i)) ℝ)
    (label : ι → ℕ) (inj : Function.Injective label)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (diag : ∀ i x y, S ⟨i,x⟩ ⟨i,y⟩ = B i x y)
    (tri : ∀ i j, label i < label j → ∀ x y, S ⟨i,x⟩ ⟨j,y⟩ = 0) :
    S.det = ∏ i, (B i).det := by
  let : LinearOrder ι := LinearOrder.lift' (fun i => OrderDual.toDual (label i)) inj
  have upper : S.BlockTriangular Sigma.fst := by
    intro i j h
    exact tri i.1 j.1 h i.2 j.2
  refine upper.det_fintype.trans (prod_congr rfl ?_)
  intro i _
  rw [← det_submatrix_equiv_self (fiberEquiv r i)]
  congr 1
  ext x y
  exact diag i x y

private theorem shared_det (P : Matrix κ κ ℤ) (u : IsUnit (P.map (Int.cast : ℤ → ℝ)))
    (E : Matrix κ (Σ i, Fin (r i)) ℤ) (G : Matrix (Σ i, Fin (r i)) κ ℤ)
    (R : Matrix (Σ i, Fin (r i)) (Σ i, Fin (r i)) ℤ)
    (label : ι → ℕ) (inj : Function.Injective label)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (diag : ∀ i x y, schur P E G R ⟨i,x⟩ ⟨i,y⟩ = B i x y)
    (tri : ∀ i j, label i < label j → ∀ x y, schur P E G R ⟨i,x⟩ ⟨j,y⟩ = 0) :
    ((Matrix.fromBlocks P E G R).det:ℝ) = (P.det:ℝ) * ∏ i, (B i).det := by
  let f := (Int.cast : ℤ → ℝ)
  let : Invertible (P.map f) := u.invertible
  have cast : (Matrix.fromBlocks P E G R).map f =
      Matrix.fromBlocks (P.map f) (E.map f) (G.map f) (R.map f) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [Int.cast_det, Int.cast_det, cast, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  exact congrArg (fun d => (P.map f).det * d) (blocks_det _ label inj B diag tri)

end XYSort.Claim55

namespace XYSort.Claim55
open Finset

private theorem minor_product {ι : Type} [Fintype ι] [DecidableEq ι] {m q : ι → ℕ}
    (F : ∀ i, Fin (m i) → Fin (q i) → ℝ) (p : ℝ) (hp : p ≠ 0) (U : ℕ)
    (lift : ∀ (r : ι → ℕ) (f : ∀ i, Fin (r i) → Fin (m i))
        (c : ∀ i, Fin (r i) → Fin (q i)),
      (∀ i, Function.Injective (f i)) → (∀ i, Function.Injective (c i)) →
      ∃ z : ℤ, (z:ℝ) = p * ∏ i, (Matrix.of (fun j k => F i (f i j) (c i k))).det ∧
        z.natAbs ≤ U) :
    ∏ i, minorRatio (F i) ≤ (U:ℝ) := by
  choose r t f c g b h using fun i => minorRatio_attained (F i)
  let num := fun i => (Matrix.of (fun j k => F i (f i j) (c i k))).det
  let den := fun i => (Matrix.of (fun j k => F i (g i j) (b i k))).det
  obtain ⟨x,ex,hx⟩ := lift r f c (fun i => (h i).1) (fun i => (h i).2.1)
  obtain ⟨y,ey,_⟩ := lift t g b (fun i => (h i).2.2.1) (fun i => (h i).2.2.2.1)
  change (x:ℝ) = p * ∏ i, num i at ex
  change (y:ℝ) = p * ∏ i, den i at ey
  have ny : (y:ℝ) ≠ 0 := by
    rw [ey]
    exact mul_ne_zero hp (prod_ne_zero_iff.mpr fun i _ => (h i).2.2.2.2.1)
  have yr : (1:ℝ) ≤ |(y:ℝ)| := by
    have nz : y ≠ 0 := by exact_mod_cast ny
    have lb : 1 ≤ y.natAbs := Int.natAbs_pos.mpr nz
    have cast := Nat.cast_le (α := ℝ) |>.mpr lb
    rwa [Nat.cast_one,Nat.cast_natAbs,Int.cast_abs] at cast
  have xr : |(x:ℝ)| ≤ (U:ℝ) := by
    have cast := Nat.cast_le (α := ℝ) |>.mpr hx
    rwa [Nat.cast_natAbs,Int.cast_abs] at cast
  calc
    ∏ i, minorRatio (F i) = ∏ i, |num i| / |den i| :=
      prod_congr rfl fun i _ => (h i).2.2.2.2.2
    _ = |(x:ℝ)| / |(y:ℝ)| := by
      rw [prod_div_distrib,← abs_prod,← abs_prod,ex,ey,abs_mul,abs_mul,
        mul_div_mul_left _ _ (abs_pos.mpr hp).ne']
    _ ≤ (U:ℝ) := (div_le_self (abs_nonneg _) yr).trans xr

end XYSort.Claim55

namespace XYSort.Claim55
open Matrix Finset NormalSolve
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {m q : ι → ℕ} {F : ∀ i, Fin (m i) → Fin (q i) → ℝ} {n b w : ℕ}

namespace Shared

private theorem sum_bound (A : Shared κ F (n^b)) (hn : 2 ≤ n)
    (size : Fintype.card κ + ∑ i, q i ≤ n^w) :
    (∑ i, minorBits n (minorRatio (F i))) ≤
      (2*Fintype.card ι+(w+b)*(Fintype.card κ+∑i, q i))*ell n := by
  apply bit_sum (fun i => minorRatio (F i)) n _ hn (fun i => one_le_minorRatio _)
  have hp : (A.P.det : ℝ) ≠ 0 := by
    rw [Int.cast_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp A.unit).ne_zero
  rw [← Nat.cast_pow]
  apply minor_product F (A.P.det:ℝ) hp
  intro r f c _ hf
  refine ⟨(A.augmented f c).det, ?_, ?_⟩
  · apply shared_det A.P A.unit (A.top c) (A.left f) (A.localPart f c)
      A.label A.unique (fun i => Matrix.of fun x y => F i (f i x) (c i y))
    · intro i x y
      rw [schur, Matrix.sub_apply, A.mul_entry f c]
      simp [localPart, A.entry]
    · intro i j lt x y
      have ne : i ≠ j := ne_of_apply_ne A.label lt.ne
      rw [schur, Matrix.sub_apply, A.mul_entry f c, A.upper i j lt]
      simp [localPart, ne]
  · have bound : Fintype.card (κ ⊕ Index r) ≤ Fintype.card κ + ∑ i, q i := by
      simp only [Index,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
      exact Nat.add_le_add_left (sum_le_sum fun i _ => by
        simpa using Fintype.card_le_of_injective (c i) (hf i)) _
    exact (det_nat_bound hn (bound.trans size) (A.augmented f c)
      (A.augmented_bound f c)).trans (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ bound))
end Shared
end XYSort.Claim55

theorem solution {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {m q : ι → ℕ} (F : ∀ i, Fin (m i) → Fin (q i) → ℝ)
    {n b w : ℕ} (hn : 2 ≤ n) (size : Fintype.card κ + ∑ i, q i ≤ n^w)
    (P : Matrix κ κ ℤ) (unit : IsUnit (P.map (Int.cast : ℤ → ℝ)))
    (label : ι → ℕ) (unique : Function.Injective label)
    (G : ∀ i, Fin (m i) → κ → ℤ) (E : ∀ i, Fin (q i) → κ → ℤ)
    (R : ∀ i, Fin (m i) → Fin (q i) → ℤ)
    (bp : ∀ i j, (P i j).natAbs ≤ n^b)
    (bg : ∀ i j a, (G i j a).natAbs ≤ n^b)
    (be : ∀ i k a, (E i k a).natAbs ≤ n^b)
    (br : ∀ i j k, (R i j k).natAbs ≤ n^b) :
    let C := fun (g e : κ → ℤ) =>
      ∑ j, (∑ t, (g t:ℝ) * (P.map (Int.cast : ℤ → ℝ))⁻¹ t j) * (e j:ℝ)
    (∀ i j k, F i j k = (R i j k:ℝ) + C (G i j) (E i k)) →
    (∀ i h, label i < label h → ∀ j k, C (G i j) (E h k) = 0) →
    let V := fun i => insert (1:ℝ)
      (((range (q i + 1)).biUnion fun r =>
        (univ : Finset ((Fin r ↪ Fin (m i)) × (Fin r ↪ Fin (q i)))).image fun e =>
          |(Matrix.of (fun x y => F i (e.1 x) (e.2 y))).det|).filter (fun x => 0 < x))
    let D := fun i => (V i).max' ⟨1, mem_insert_self ..⟩ / (V i).min' ⟨1, mem_insert_self ..⟩
    (∑ i, (Nat.clog 2 (2*n) + Nat.clog 2 ⌈D i⌉₊)) ≤
      (2*Fintype.card ι + (w+b)*(Fintype.card κ + ∑ i, q i))*Nat.clog 2 (2*n) := by
  intro C entry upper
  let A : XYSort.Claim55.Shared κ F (n^b) :=
    ⟨P, unit, label, unique, G, E, R, bp, bg, be, br, entry, upper⟩
  exact XYSort.Claim55.Shared.sum_bound A hn size
