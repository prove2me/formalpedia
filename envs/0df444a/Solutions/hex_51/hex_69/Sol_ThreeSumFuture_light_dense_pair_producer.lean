-- Prove2me | solution 1 for ThreeSumFuture.light_dense_pair_producer
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T08:57:55.071134+00:00
-- url     : https://prove2.me/submissions/384fa957-7d69-4a68-93e4-ac1808c3fa43

import Theorems.hex_43.hex_02.Thm_ThreeSum_LightHistogram_histogram_meets
import Theorems.hex_e9.hex_4c.Thm_ThreeSum_LightKaratsuba_meets
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- The Light language originates with Anthropic. Histogram and Karatsuba solver contracts come from the 3SUM baseline. This proof composes their verified procedures into a raw-key sumset producer. -/

namespace ThreeSumFuture.DensePairRegistry


open Light ThreeSum
open scoped BigOperators

set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

/-- A and B are raw arrays of nonnegative integer keys, with no ordering or
distinctness condition. The output is the dense multiplicity table. The two
histograms occupy the next two windows, followed by Karatsuba scratch. -/
def body (hist mul : ℕ) : Stmt :=
  .call hist [v 0, v 5 +' k 2 *' v 4, v 1, v 4] 6 ;;
  .call hist [v 2, v 5 +' k 3 *' v 4, v 3, v 4] 6 ;;
  .call mul [v 4, v 5 +' k 2 *' v 4, v 5 +' k 3 *' v 4,
    v 5, v 5 +' k 4 *' v 4] 6 ;; .skip

/-- A call followed by a continuation, directly from the Light execution
relation. All three calls leave their return value in an unused local. -/
private theorem callNext {lim : Limits} {P : Program} {d entry ret T sub : ℕ}
    {args : List Expr} {vals : List ℤ} {loc μ : ℕ → ℤ} {s : Stmt}
    {R : ℤ → (ℕ → ℤ) → Prop} {Q : State → Prop}
    (callee : Meets lim P entry (d+1) vals μ sub R)
    (next : ∀ r ν, R r ν → Ends lim P d s ⟨Function.update loc ret r,ν⟩
      (T-((args.map Expr.cost).sum+2+sub)) Q)
    (safe : (∀ e∈args, e.Safe lim ⟨loc,μ⟩) ∧ args.map (·.val ⟨loc,μ⟩)=vals)
    (depth : d<lim.depth) (time : (args.map Expr.cost).sum+2+sub≤T) :
    Ends lim P d (.call entry args ret ;; s) ⟨loc,μ⟩ T Q := by
  obtain ⟨fn,found,temporary,t₁,execution,bound,post⟩ := callee
  obtain ⟨final,t₂,run₂,h₂,hQ⟩ := next _ _ post
  have run₁ : Exec lim P d (.call entry args ret) ⟨loc,μ⟩
      ⟨Function.update loc ret (temporary.loc 0),temporary.mem⟩ ((args.map Expr.cost).sum+2+t₁) :=
    Exec.call safe.1 found depth (by simpa only [safe.2] using execution)
  exact ⟨final,_,Exec.seq run₁ run₂,by omega,hQ⟩

private theorem histogram_le (x : ℕ → ℕ) (t n : ℕ) : LightHistogram.count x t n≤n :=
  (Finset.card_filter_le _ _).trans (by simp)

-- These two estimates are the coefficient semantics and time recurrence of
-- the baseline Karatsuba implementation (Wang and the original authors).
private theorem listCoeff (a : List ℤ) (n : ℕ) :
    (Karatsuba.asPolynomial a).coeff n = a.getD n 0 := by
  induction a generalizing n with
  | nil => simp [Karatsuba.asPolynomial]
  | cons b bs ih =>
    cases n with
    | zero => simp [Karatsuba.asPolynomial]
    | succ n =>
      rw [Karatsuba.asPolynomial,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_X_mul,ih]
      simp

private theorem karaTime (k : ℕ) : LightKaratsuba.time k + 2500*2^k≤2530*3^k := by
  induction k with
  | zero => norm_num [LightKaratsuba.time]
  | succ k ih => simp only [LightKaratsuba.time,pow_succ]; nlinarith

def frequencies (x : ℕ → ℕ) (n L : ℕ) : List ℤ :=
  List.ofFn fun i : Fin L => ((LightHistogram.count x i n : ℕ) : ℤ)

theorem frequencies_get (x : ℕ → ℕ) (n L j : ℕ) (hx : ∀ i<n, x i<L) :
    (frequencies x n L).getD j 0 = (LightHistogram.count x j n : ℤ) := by
  by_cases hj : j<L
  · rw [List.getD_eq_getElem _ _ (by simpa [frequencies] using hj)]
    simp [frequencies]
  · rw [List.getD_eq_default _ _ (by simp [frequencies]; omega)]
    have empty : ((Finset.range n).filter fun i => x i=j) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨lt,eq⟩ := Finset.mem_filter.mp hi
      have := hx i (Finset.mem_range.mp lt)
      omega
    simp [LightHistogram.count,empty]

theorem count_pos (x : ℕ → ℕ) (n t : ℕ) :
    0<LightHistogram.count x t n ↔ ∃ i<n, x i=t := by
  simp [LightHistogram.count,Finset.card_pos,Finset.Nonempty]

theorem product_pos (x y : ℕ → ℕ) (nx ny L t : ℕ)
    (hx : ∀ i<nx, x i<L) (hy : ∀ j<ny, y j<L) :
    0<(Karatsuba.asPolynomial (frequencies x nx L)*
      Karatsuba.asPolynomial (frequencies y ny L)).coeff t ↔
      ∃ i<nx, ∃ j<ny, x i+y j=t := by
  rw [Polynomial.coeff_mul]
  simp only [listCoeff,frequencies_get x nx L _ hx,
    frequencies_get y ny L _ hy]
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => mul_nonneg (by positivity) (by positivity))]
  constructor
  · rintro ⟨⟨a,b⟩,hs,hmul⟩
    have hab : a+b=t := Finset.mem_antidiagonal.mp hs
    have hprod : 0<LightHistogram.count x a nx * LightHistogram.count y b ny := by exact_mod_cast hmul
    have hp : 0<LightHistogram.count x a nx := by
      by_cases h : LightHistogram.count x a nx=0
      · simp [h] at hprod
      · omega
    have hq : 0<LightHistogram.count y b ny := by
      by_cases h : LightHistogram.count y b ny=0
      · simp [h] at hprod
      · omega
    obtain ⟨i,hi,ha⟩ := (count_pos x nx a).mp hp
    obtain ⟨j,hj,hb⟩ := (count_pos y ny b).mp hq
    exact ⟨i,hi,j,hj,by simpa only [ha,hb] using hab⟩
  · rintro ⟨i,hi,j,hj,h⟩
    refine ⟨(x i,y j),Finset.mem_antidiagonal.mpr h,?_⟩
    have hp := (count_pos x nx (x i)).mpr ⟨i,hi,rfl⟩
    have hq := (count_pos y ny (y j)).mpr ⟨j,hj,rfl⟩
    exact_mod_cast Nat.mul_pos hp hq

theorem run {P : Program} {entry hist mul half linear fill d : ℕ} {lim : Limits}
    (self : P[entry]?=some (body hist mul))
    (histOK : P[hist]?=some (LightHistogram.histogramBody fill))
    (procs : LightKaratsuba.Procs P mul half linear fill)
    (μ : ℕ → ℤ) (x y : ℕ → ℕ) (sx nx sy ny k dst : ℕ)
    (hsrcX : sx+nx≤dst) (hsrcY : sy+ny≤dst)
    (hX : ∀ i<nx, μ (sx+i)=(x i:ℤ)) (hY : ∀ j<ny, μ (sy+j)=(y j:ℤ))
    (hx : ∀ i<nx, x i<2^k) (hy : ∀ j<ny, y j<2^k)
    (hspace : dst+12*2^k≤lim.space) (hw : (lim.space:ℤ)≤lim.word)
    (hword : (LightKaratsuba.wordBound (2^k) (max nx ny):ℤ)≤lim.word)
    (hd : d+k+2≤lim.depth) :
    Meets lim P entry d [sx,nx,sy,ny,2^k,dst] μ
      (LightHistogram.histogramTime nx (2^k)+LightHistogram.histogramTime ny (2^k)+
        LightKaratsuba.time k+300)
      (fun _ ν => Kept μ ν dst ∧ ∀ t<2*2^k,
        (0<ν (dst+t) ↔ ∃ i<nx, ∃ j<ny, x i+y j=t)) := by
  let L := 2^k
  change Meets lim P entry d _ μ
    (LightHistogram.histogramTime nx L+LightHistogram.histogramTime ny L+
      LightKaratsuba.time k+300) _
  rw [show (2:ℤ)^k=(L:ℤ) by simp [L]]
  have hL : 0<L := Nat.two_pow_pos k
  have fit : dst+12*L≤lim.space := hspace
  have depthCalls : d+1<lim.depth := by omega
  have four : (4:ℤ)≤lim.word := by omega
  have runX := LightHistogram.histogram_meets (d:=d+1) (μ:=μ) (src:=sx) (dst:=dst+2*L)
    (n:=nx) (p:=L) histOK procs.fill x hw depthCalls (by omega) (by omega)
    (Or.inl (by omega)) hX hx
  refine ⟨_,self,?_⟩
  unfold body
  refine callNext runX ?_ ?_ (by omega) ?_
  on_goal -1 => (simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> omega)
  on_goal -1 => (simp [Expr.Safe,Expr.val,Op.eval,frame,Function.update,abs_le,-abs_mul] <;> omega)
  rintro unused ν₁ ⟨readX,keepX⟩
  have yReads (j : ℕ) (hj : j<ny) : ν₁ (sy+j)=(y j:ℤ) :=
    (keepX _ (Or.inl (by omega))).trans (hY j hj)
  have runY := LightHistogram.histogram_meets (d:=d+1) (μ:=ν₁) (src:=sy) (dst:=dst+3*L)
    (n:=ny) (p:=L) histOK procs.fill y hw depthCalls (by omega) (by omega)
    (Or.inl (by omega)) yReads hy
  refine callNext runY ?_ ?_ (by omega) ?_
  on_goal -1 => (simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> omega)
  on_goal -1 => (simp [Expr.Safe,Expr.val,Op.eval,frame,Function.update,abs_le,-abs_mul] <;> omega)
  rintro unused₂ ν₂ ⟨readY,keepY⟩
  let A := frequencies x nx L
  let B := frequencies y ny L
  have lenA : A.length=2^k := by simp [A,frequencies,L]
  have lenB : B.length=2^k := by simp [B,frequencies,L]
  have segA : Seg ν₂ (dst+2*L) A := by
    intro j hj
    have hj' : j<L := by simpa [A,frequencies] using hj
    rw [keepY _ (Or.inl (by omega)),readX j hj']
    simp [A,frequencies]
  have segB : Seg ν₂ (dst+3*L) B := by
    intro j hj
    have hj' : j<L := by simpa [B,frequencies] using hj
    rw [readY j hj']
    simp [B,frequencies]
  have coeffA : Karatsuba.CoeffBound A ((max nx ny:ℕ):ℤ) := by
    intro j
    rw [show A=frequencies x nx L from rfl,frequencies_get _ _ _ _ hx,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (histogram_le x j nx).trans (Nat.le_max_left nx ny)
  have coeffB : Karatsuba.CoeffBound B ((max nx ny:ℕ):ℤ) := by
    intro j
    rw [show B=frequencies y ny L from rfl,frequencies_get _ _ _ _ hy,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (histogram_le y j ny).trans (Nat.le_max_right nx ny)
  have calcProd := LightKaratsuba.meets (out:=dst) (work:=dst+4*L)
    procs hw lenA lenB segA segB coeffA coeffB (by change dst+2*L+L≤dst+4*L; omega)
    (by change dst+3*L+L≤dst+4*L; omega) (by change dst+2*L≤dst+4*L; omega)
    (by change dst+4*L+8*L≤lim.space; omega) hword (d+1) (by omega)
  rw [show (2:ℤ)^k=(L:ℤ) by simp [L]] at calcProd
  refine callNext calcProd ?_ ?_ (by omega) ?_
  on_goal -1 => (simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> omega)
  on_goal -1 => (simp [Expr.Safe,Expr.val,Op.eval,frame,Function.update,abs_le,-abs_mul] <;> omega)
  rintro unused₃ ν₃ ⟨prod,keepProd⟩
  refine ⟨_,0,Exec.skip,Nat.zero_le _,?_⟩
  constructor
  · intro j hj
    exact (keepProd _ ⟨by omega,Or.inl (by omega)⟩).trans
      ((keepY _ (Or.inl (by omega))).trans (keepX _ (Or.inl (by omega))))
  · intro t ht
    change (0<ν₃ (dst+t)) ↔ _
    rw [prod t ht]
    exact product_pos x y nx ny L t hx hy



end ThreeSumFuture.DensePairRegistry

open Light ThreeSum

theorem solution :
  ∀ hist mul : ℕ, ∃ stmt : Stmt,
    ∀ {P : Program} {entry half linear fill d : ℕ} {lim : Limits}
    (self : P[entry]?=some stmt)
    (histOK : P[hist]?=some (LightHistogram.histogramBody fill))
    (procs : LightKaratsuba.Procs P mul half linear fill)
    (μ : ℕ → ℤ) (x y : ℕ → ℕ) (sx nx sy ny k dst : ℕ)
    (hsrcX : sx+nx≤dst) (hsrcY : sy+ny≤dst)
    (hX : ∀ i<nx, μ (sx+i)=(x i:ℤ)) (hY : ∀ j<ny, μ (sy+j)=(y j:ℤ))
    (hx : ∀ i<nx, x i<2^k) (hy : ∀ j<ny, y j<2^k)
    (hspace : dst+12*2^k≤lim.space) (hw : (lim.space:ℤ)≤lim.word)
    (hword : (LightKaratsuba.wordBound (2^k) (max nx ny):ℤ)≤lim.word)
    (hd : d+k+2≤lim.depth),
    Meets lim P entry d [sx,nx,sy,ny,2^k,dst] μ
      (24*(nx+ny)+26*2^k+2530*3^k+334)
      (fun _ ν => Kept μ ν dst ∧ ∀ t<2*2^k,
        (0<ν (dst+t) ↔ ∃ i<nx, ∃ j<ny, x i+y j=t)) := by
  intro hist mul
  refine ⟨ThreeSumFuture.DensePairRegistry.body hist mul,?_⟩
  intro P entry half linear fill d lim self histOK procs μ x y sx nx sy ny k dst sX sY X Y hx hy hs hw hword hd
  obtain ⟨fn,found,final,c,execution,bound,post⟩ :=
    ThreeSumFuture.DensePairRegistry.run self histOK procs μ x y sx nx sy ny k dst sX sY X Y hx hy hs hw hword hd
  have kar := ThreeSumFuture.DensePairRegistry.karaTime k
  unfold LightHistogram.histogramTime LightHistogram.countTime fillTime at bound
  exact ⟨fn,found,final,c,execution,by omega,post⟩
