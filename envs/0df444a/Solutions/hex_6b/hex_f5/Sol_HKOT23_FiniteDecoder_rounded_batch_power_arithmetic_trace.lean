-- Prove2me | solution 1 for HKOT23.FiniteDecoder.rounded_batch_power_arithmetic_trace
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T10:12:50.074339+00:00
-- url     : https://prove2.me/submissions/6214f252-21e7-409c-81e8-98db147fed37

import Theorems.hex_d6.hex_d2.Thm_HKOT23_FiniteDecoder_power_and_max_score_arithmetic_trace
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_00.hex_94.Def_Section5Verified_Section5IntegerMatrixBounds
import Mathlib
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.all false

open Section5Verified.HermiteArithmetic

namespace HKOT23.FiniteDecoder

def gaussianMultiplyAdd (r a b c d x y : ℕ) : List Instruction :=
  [⟨.mul a c,r⟩, ⟨.mul b d,r+1⟩, ⟨.neg (r+1),r+2⟩,
   ⟨.add r (r+2),r+3⟩, ⟨.mul a d,r+4⟩, ⟨.mul b c,r+5⟩,
   ⟨.add (r+4) (r+5),r+6⟩, ⟨.add x (r+3),r+7⟩, ⟨.add y (r+6),r+8⟩]

theorem gaussianMultiplyAdd_certificate (r a b c d x y : ℕ)
    (ha : a < r) (hb : b < r) (hc : c < r) (hd : d < r) (hx : x < r) (hy : y < r)
    (u : ℕ → ℤ) (M N A w : ℕ)
    (ham : (u a).natAbs ≤ M) (hbm : (u b).natAbs ≤ M)
    (hcn : (u c).natAbs ≤ N) (hdn : (u d).natAbs ≤ N)
    (hxa : (u x).natAbs ≤ A) (hya : (u y).natAbs ≤ A)
    (hfit : A+2*(M*N) < 2^w) :
    let code := gaussianMultiplyAdd r a b c d x y
    code.length = 9 ∧ safe w u code ∧
    (∀ i < r, run u code i = u i) ∧
    run u code (r+7) = u x + (u a*u c-u b*u d) ∧
    run u code (r+8) = u y + (u a*u d+u b*u c) := by
  intro code
  have A0 : (u a).natAbs*(u c).natAbs ≤ M*N := Nat.mul_le_mul ham hcn
  have A1 : (u b).natAbs*(u d).natAbs ≤ M*N := Nat.mul_le_mul hbm hdn
  have A2 : (u a).natAbs*(u d).natAbs ≤ M*N := Nat.mul_le_mul ham hdn
  have A3 : (u b).natAbs*(u c).natAbs ≤ M*N := Nat.mul_le_mul hbm hcn
  have hreal : (u a*u c + -(u b*u d)).natAbs ≤ 2*(M*N) := by
    refine (Int.natAbs_add_le ..).trans ?_
    rw [Int.natAbs_neg,Int.natAbs_mul, Int.natAbs_mul]
    omega
  have himag : (u a*u d + u b*u c).natAbs ≤ 2*(M*N) := by
    refine (Int.natAbs_add_le ..).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_mul]
    omega
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp only [code,gaussianMultiplyAdd,safe,Instruction.step,Operation.fits,Operation.eval]
    simp (config := {maxSteps := 200000}) (disch := omega) only [Function.update_self,Function.update_of_ne,Int.natAbs_neg,
      Int.natAbs_mul,and_true]
    exact ⟨by omega,by omega,trivial,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · intro i hi
    simp (disch := omega) only [code,gaussianMultiplyAdd,run,List.foldl_cons,List.foldl_nil,
      Instruction.step,Function.update_of_ne]
  · simp (disch := omega) only [code,gaussianMultiplyAdd,run,List.foldl_cons,List.foldl_nil,
      Instruction.step,Operation.eval,Function.update_self,Function.update_of_ne,sub_eq_add_neg]
  · simp (disch := omega) only [code,gaussianMultiplyAdd,run,List.foldl_cons,List.foldl_nil,
      Instruction.step,Operation.eval,Function.update_self,Function.update_of_ne]

end HKOT23.FiniteDecoder

namespace HKOT23.FiniteDecoder

structure GaussianTerm where
  reLeft : ℕ
  imLeft : ℕ
  reRight : ℕ
  imRight : ℕ

def GaussianTerm.value (u : ℕ → ℤ) (t : GaussianTerm) : ℤ × ℤ :=
  (u t.reLeft*u t.reRight - u t.imLeft*u t.imRight,
   u t.reLeft*u t.imRight + u t.imLeft*u t.reRight)

def GaussianTerm.sourceBounds (u : ℕ → ℤ) (r M N : ℕ) (t : GaussianTerm) : Prop :=
  t.reLeft < r ∧ t.imLeft < r ∧ t.reRight < r ∧ t.imRight < r ∧
  (u t.reLeft).natAbs ≤ M ∧ (u t.imLeft).natAbs ≤ M ∧
  (u t.reRight).natAbs ≤ N ∧ (u t.imRight).natAbs ≤ N

def gaussianDotCode (r x y : ℕ) : List GaussianTerm → List Instruction
  | [] => []
  | t::ts => gaussianMultiplyAdd r t.reLeft t.imLeft t.reRight t.imRight x y ++
      gaussianDotCode (r+9) (r+7) (r+8) ts

def gaussianDotOutputs (r x y : ℕ) : List GaussianTerm → ℕ × ℕ
  | [] => (x,y)
  | _::ts => gaussianDotOutputs (r+9) (r+7) (r+8) ts

def gaussianDotValue (u : ℕ → ℤ) : List GaussianTerm → ℤ × ℤ
  | [] => (0,0)
  | t::ts => ((t.value u).1+(gaussianDotValue u ts).1,
       (t.value u).2+(gaussianDotValue u ts).2)

private theorem dot_value_congr {u v : ℕ → ℤ} (ts : List GaussianTerm)
    (h : ∀ t ∈ ts, t.value u = t.value v) :
    gaussianDotValue u ts = gaussianDotValue v ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [gaussianDotValue,gaussianDotValue,h t (by simp),
      ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]

private theorem local_run_append (u : ℕ → ℤ) (a b : List Instruction) :
    run u (a++b) = run (run u a) b := by simp [run,List.foldl_append]

private theorem local_safe_append (w : ℕ) (u : ℕ → ℤ) (a b : List Instruction) :
    safe w u (a++b) ↔ safe w u a ∧ safe w (run u a) b := by
  induction a generalizing u with
  | nil => simp [safe,run]
  | cons i is ih =>
    change i.op.fits w u ∧ safe w (i.step u) (is++b) ↔
      (i.op.fits w u ∧ safe w (i.step u) is) ∧ safe w (run (i.step u) is) b
    rw [ih,and_assoc]

theorem gaussianDot_certificate (r x y : ℕ) (hx : x < r) (hy : y < r)
    (ts : List GaussianTerm) (u : ℕ → ℤ) (M N A w : ℕ)
    (ht : ∀ t ∈ ts, t.sourceBounds u r M N)
    (hxa : (u x).natAbs ≤ A) (hya : (u y).natAbs ≤ A)
    (hfit : A+(ts.length*2)*(M*N) < 2^w) :
    let code := gaussianDotCode r x y ts
    let out := gaussianDotOutputs r x y ts
    code.length = 9*ts.length ∧ safe w u code ∧
    (∀ i < r, run u code i = u i) ∧ out.1 < r+9*ts.length ∧ out.2 < r+9*ts.length ∧
    run u code out.1 = u x + (gaussianDotValue u ts).1 ∧
    run u code out.2 = u y + (gaussianDotValue u ts).2 := by
  induction ts generalizing r x y u A with
  | nil => exact ⟨rfl,trivial,fun _ _ => rfl,by simpa [gaussianDotOutputs] using hx,by simpa [gaussianDotOutputs] using hy,by simp [gaussianDotCode, gaussianDotValue,gaussianDotOutputs,run],by simp [gaussianDotCode, gaussianDotValue,gaussianDotOutputs,run]⟩
  | cons t ts ih =>
    let step := gaussianMultiplyAdd r t.reLeft t.imLeft t.reRight t.imRight x y
    let v := run u step
    obtain ⟨h₁,h₂,h₃,h₄,hm₁,hm₂,hn₁,hn₂⟩ := ht t (by simp)
    have HF : A+2*(M*N)+(ts.length*2)*(M*N) < 2^w := by
      rwa [show A+2*(M*N)+(ts.length*2)*(M*N) = A+((t::ts).length*2)*(M*N) by simp; ring]
    obtain ⟨hslen,hss,hskeep,hre,him⟩ := gaussianMultiplyAdd_certificate r _ _ _ _ x y
      h₁ h₂ h₃ h₄ hx hy u M N A w hm₁ hm₂ hn₁ hn₂ hxa hya (by omega)
    change v (r+7) = _ at hre
    change v (r+8) = _ at him
    have Hkeep (i : ℕ) (hi : i < r) : v i = u i := hskeep i hi
    have htail (p : GaussianTerm) (hp : p ∈ ts) : p.sourceBounds v (r+9) M N := by
      obtain ⟨H₁,H₂,H₃,H₄,H₅,H₆,H₇,H₈⟩ := ht p (List.mem_cons_of_mem _ hp)
      exact ⟨by omega,by omega,by omega,by omega,by simpa [Hkeep _ H₁] using H₅,
        by simpa [Hkeep _ H₂] using H₆,by simpa [Hkeep _ H₃] using H₇,
        by simpa [Hkeep _ H₄] using H₈⟩
    have hvr : (v (r+7)).natAbs ≤ A+2*(M*N) := by
      rw [hre]
      apply (Int.natAbs_add_le ..).trans
      apply Nat.add_le_add hxa
      rw [sub_eq_add_neg]
      apply (Int.natAbs_add_le ..).trans
      rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul,two_mul]
      exact Nat.add_le_add (Nat.mul_le_mul hm₁ hn₁) (Nat.mul_le_mul hm₂ hn₂)
    have hvi : (v (r+8)).natAbs ≤ A+2*(M*N) := by
      rw [him]
      apply (Int.natAbs_add_le ..).trans
      apply Nat.add_le_add hya
      apply (Int.natAbs_add_le ..).trans
      rw [Int.natAbs_mul,Int.natAbs_mul,two_mul]
      exact Nat.add_le_add (Nat.mul_le_mul hm₁ hn₂) (Nat.mul_le_mul hm₂ hn₁)
    obtain ⟨hlen,hs,hkeep,ho₁,ho₂,hr,hi⟩ :=
      ih (r+9) (r+7) (r+8) (by omega) (by omega) v (A+2*(M*N)) htail hvr hvi HF
    have vals : gaussianDotValue v ts = gaussianDotValue u ts := by
      apply dot_value_congr
      intro p hp
      obtain ⟨H₁,H₂,H₃,H₄,_,_,_,_⟩ := ht p (List.mem_cons_of_mem _ hp)
      simp only [GaussianTerm.value,Hkeep _ H₁,Hkeep _ H₂,Hkeep _ H₃,Hkeep _ H₄]
    dsimp only [gaussianDotCode,gaussianDotOutputs,gaussianDotValue]
    change (step ++ _).length = _ ∧ _ 
    rw [List.length_append,show step.length = 9 from hslen, hlen,local_safe_append,local_run_append]
    refine ⟨by simp; omega, ⟨hss,hs⟩, ?_, by simp; omega,by simp; omega, ?_, ?_⟩
    · intro i hi
      exact (hkeep i (by omega)).trans (Hkeep i hi)
    · rw [hr,hre,vals]
      simp [GaussianTerm.value,add_assoc]
    · rw [hi,him,vals]
      simp [GaussianTerm.value,add_assoc]

end HKOT23.FiniteDecoder

namespace HKOT23.FiniteDecoder

structure GaussianWires (d : ℕ) where
  re : Fin d → Fin d → ℕ
  im : Fin d → Fin d → ℕ

def GaussianWires.read {d : ℕ} (u : ℕ → ℤ) (A : GaussianWires d) : Section5IntegerMatrix d :=
  ⟨fun i j => u (A.re i j),fun i j => u (A.im i j)⟩

def GaussianWires.prior {d : ℕ} (r : ℕ) (A : GaussianWires d) : Prop :=
  ∀ i j, A.re i j < r ∧ A.im i j < r

def GaussianWires.bounded {d : ℕ} (u : ℕ → ℤ) (M : ℕ) (A : GaussianWires d) : Prop :=
  ∀ i j, (u (A.re i j)).natAbs ≤ M ∧ (u (A.im i j)).natAbs ≤ M

private def dotTerms {d : ℕ} (A B : GaussianWires d) (i j : Fin d) : List GaussianTerm :=
  List.ofFn fun k => ⟨A.re i k,A.im i k,B.re k j,B.im k j⟩

private theorem dotTerms_re_im {d : ℕ} (A B : GaussianWires d) (u : ℕ → ℤ) (i j : Fin d) :
    gaussianDotValue u (dotTerms A B i j) =
      (((A.read u).mul (B.read u)).re i j,((A.read u).mul (B.read u)).im i j) := by
  have H (l : List GaussianTerm) : gaussianDotValue u l =
      ((l.map fun t => (t.value u).1).sum,(l.map fun t => (t.value u).2).sum) := by
    induction l with
    | nil => rfl
    | cons t ts ih => simp [gaussianDotValue,ih]
  rw [H]
  simp only [dotTerms,List.map_ofFn,List.sum_ofFn,GaussianTerm.value,Section5IntegerMatrix.mul,
    GaussianWires.read, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Function.comp_def,Finset.sum_sub_distrib,Finset.sum_add_distrib,Prod.mk.injEq]
  constructor <;> rfl

private theorem same_integer_matrix {d : ℕ} (X Y : Section5IntegerMatrix d)
    (hre : X.re = Y.re) (him : X.im = Y.im) : X = Y := by
  cases X
  cases Y
  cases hre
  cases him
  rfl

/-- Every requested matrix entry is appended on fresh addresses. Earlier results
    remain available for the next matrix product. -/
theorem gaussianMatrix_schedule {d : ℕ} (A B : GaussianWires d) (cells : List (Fin d × Fin d))
    (r zero M N w : ℕ) (hz : zero < r) (ha : A.prior r) (hb : B.prior r)
    (hfit : (2*d)*(M*N) < 2^w) :
    ∃ (code : List Instruction) (out : Fin d × Fin d → ℕ × ℕ),
      code.length = (9*d)*cells.length ∧
        ∀ u : ℕ → ℤ, u zero = 0 → A.bounded u M → B.bounded u N →
          safe w u code ∧ (∀ i < r, run u code i = u i) ∧
          ∀ p ∈ cells, (out p).1 < r+code.length ∧ (out p).2 < r+code.length ∧
            run u code (out p).1 = ((A.read u).mul (B.read u)).re p.1 p.2 ∧
            run u code (out p).2 = ((A.read u).mul (B.read u)).im p.1 p.2 := by
  classical
  induction cells generalizing r with
  | nil => exact ⟨[],fun _ => (0,0),by simp,fun _ _ _ _ => ⟨trivial,fun _ _ => rfl,by simp⟩⟩
  | cons p ps ih =>
    let S := dotTerms A B p.1 p.2
    have hS : S.length = d := by simp [S,dotTerms]
    let step := gaussianDotCode r zero zero S
    let dest := gaussianDotOutputs r zero zero S
    obtain ⟨tail,out,hlen,htail⟩ := ih (r+9*d) (by omega)
      (fun i j => ⟨(ha i j).1.trans_le (Nat.le_add_right ..),(ha i j).2.trans_le (Nat.le_add_right ..)⟩)
      (fun i j => ⟨(hb i j).1.trans_le (Nat.le_add_right ..),(hb i j).2.trans_le (Nat.le_add_right ..)⟩)
    let out' (cell : Fin d × Fin d) := if cell = p then dest else out cell
    have hstep : step.length = 9*d := by
      have H := gaussianDot_certificate r zero zero hz hz S (fun _ => 0) 0 0 0 w
        (by
          intro t ht
          obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ht
          exact ⟨(ha _ _).1,(ha _ _).2,(hb _ _).1,(hb _ _).2,by simp,by simp,by simp,by simp⟩)
        (by simp) (by simp) (by simp)
      exact H.1.trans (by rw [hS])
    have hlen' : (step++tail).length = 9*d*(p::ps).length := by
      rw [List.length_append,hstep,hlen,List.length_cons,Nat.mul_succ,Nat.add_comm]
    refine ⟨step++tail,out',hlen',?_⟩
    intro u hzero hA hB
    let v := run u step
    have hterms (t : GaussianTerm) (ht : t ∈ S) : t.sourceBounds u r M N := by
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ht
      exact ⟨(ha _ _).1,(ha _ _).2,(hb _ _).1,(hb _ _).2,
        (hA _ _).1,(hA _ _).2,(hB _ _).1,(hB _ _).2⟩
    obtain ⟨_,hs,hkeep,hd₁,hd₂,hr,hi⟩ := gaussianDot_certificate r zero zero hz hz S u M N 0 w
        hterms (by simp [hzero]) (by simp [hzero]) (by simpa [hS,Nat.mul_comm] using hfit)
    change ∀ i < r, v i = u i at hkeep
    have HvA : A.read v = A.read u := by
      have Hr : (A.read v).re = (A.read u).re := by ext i j; exact hkeep _ (ha i j).1
      have Hi : (A.read v).im = (A.read u).im := by ext i j; exact hkeep _ (ha i j).2
      exact same_integer_matrix _ _ Hr Hi
    have HvB : B.read v = B.read u := by
      have Hr : (B.read v).re = (B.read u).re := by ext i j; exact hkeep _ (hb i j).1
      have Hi : (B.read v).im = (B.read u).im := by ext i j; exact hkeep _ (hb i j).2
      exact same_integer_matrix _ _ Hr Hi
    have hvA : A.bounded v M := by
      intro i j
      simpa only [hkeep _ (ha i j).1, hkeep _ (ha i j).2] using hA i j
    have hvB : B.bounded v N := by
      intro i j
      simpa only [hkeep _ (hb i j).1, hkeep _ (hb i j).2] using hB i j
    obtain ⟨hSafe,hPrior,hCell⟩ := htail v ((hkeep _ hz).trans hzero) hvA hvB
    rw [local_safe_append,local_run_append]
    refine ⟨⟨hs,hSafe⟩,fun i hi' => (hPrior i (by omega)).trans (hkeep i hi'),?_⟩
    intro q hq
    have hlength : r+9*d ≤ r+(step++tail).length := by rw [List.length_append,hstep]; omega
    by_cases hqp : q = p
    · subst q
      simp only [out',if_pos rfl]
      have hd₁' : dest.1 < r+9*d := by simpa [dest,hS] using hd₁
      have hd₂' : dest.2 < r+9*d := by simpa [dest,hS] using hd₂
      refine ⟨hd₁'.trans_le hlength,hd₂'.trans_le hlength,?_ ,?_⟩
      · rw [hPrior _ hd₁']
        simpa [S, step, hzero, dotTerms_re_im] using hr
      · rw [hPrior _ hd₂']
        simpa [S, step, hzero, dotTerms_re_im] using hi
    · have hq' := (List.mem_cons.mp hq).resolve_left hqp
      obtain ⟨hq₁,hq₂,hqr,hqi⟩ := hCell q hq'
      simp only [out',if_neg hqp]
      rw [List.length_append,hstep,← Nat.add_assoc]
      exact ⟨hq₁,hq₂,by simpa [HvA,HvB] using hqr,by simpa [HvA,HvB] using hqi⟩

end HKOT23.FiniteDecoder

namespace HKOT23.FiniteDecoder

private theorem product_bound {d : ℕ} (X Y : Section5IntegerMatrix d) (M N : ℕ)
    (hx : ∀ i j, (X.re i j).natAbs ≤ M ∧ (X.im i j).natAbs ≤ M)
    (hy : ∀ i j, (Y.re i j).natAbs ≤ N ∧ (Y.im i j).natAbs ≤ N) (i j : Fin d) :
    ((X.mul Y).re i j).natAbs ≤ (2*d)*(M*N) ∧
    ((X.mul Y).im i j).natAbs ≤ (2*d)*(M*N) := by
  have bound (z : Fin d → ℤ) (hz : ∀ k, (z k).natAbs ≤ 2*(M*N)) :
      (∑ k,z k).natAbs ≤ (2*d)*(M*N) := by
    have H : |∑ k,z k| ≤ ((2*d)*(M*N) : ℕ) := calc
      _ ≤ ∑ k, |z k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin d, ((2*(M*N) : ℕ):ℤ) := Finset.sum_le_sum fun k _ => by
        simpa [Int.natCast_natAbs] using (show (((z k).natAbs:ℕ):ℤ) ≤ ((2*(M*N):ℕ):ℤ) by exact_mod_cast hz k)
      _ = _ := by simp; ring
    exact_mod_cast (show (((∑ k,z k).natAbs:ℕ):ℤ) ≤ (((2*d)*(M*N):ℕ):ℤ) by simpa [Int.natCast_natAbs] using H)
  constructor
  · have H : (X.mul Y).re i j = ∑ k, (X.re i k*Y.re k j-X.im i k*Y.im k j) := by
      simp only [Section5IntegerMatrix.mul,Matrix.sub_apply,Matrix.mul_apply,Finset.sum_sub_distrib]
    rw [H]
    apply bound
    intro k
    rw [sub_eq_add_neg]
    refine (Int.natAbs_add_le ..).trans ?_
    rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (hx i k).1 (hy k j).1) (Nat.mul_le_mul (hx i k).2 (hy k j).2)
  · have H : (X.mul Y).im i j = ∑ k, (X.re i k*Y.im k j+X.im i k*Y.re k j) := by
      simp only [Section5IntegerMatrix.mul,Matrix.add_apply,Matrix.mul_apply,Finset.sum_add_distrib]
    rw [H]
    apply bound
    intro k
    refine (Int.natAbs_add_le ..).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (hx i k).1 (hy k j).2) (Nat.mul_le_mul (hx i k).2 (hy k j).1)

private theorem local_foldl_congr {α β : Type*} (l : List α) (init : β) (f g : β → α → β)
    (h : ∀ b a, a ∈ l → f b a = g b a) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons,h _ a (by simp)]
    exact ih _ (fun b x hx => h b x (List.mem_cons_of_mem _ hx))

theorem gaussianFold_schedule {d : ℕ} (A : GaussianWires d) (factors : List (GaussianWires d))
    (r zero N w : ℕ) (hz : zero < r) (ha : A.prior r)
    (hf : ∀ B ∈ factors, B.prior r) (hN : 1 ≤ (2*d)*N)
    (M : ℕ) (hfit : M*((2*d)*N)^factors.length < 2^w) :
    ∃ (code : List Instruction) (out : GaussianWires d),
      code.length = (9*d^3)*factors.length ∧ out.prior (r+code.length) ∧
      ∀ u : ℕ → ℤ, u zero = 0 → A.bounded u M → (∀ B ∈ factors, B.bounded u N) →
        safe w u code ∧ (∀ i < r, run u code i = u i) ∧
        out.read (run u code) = factors.foldl (fun X Y => X.mul (Y.read u)) (A.read u) := by
  classical
  induction factors generalizing r A M with
  | nil =>
    exact ⟨[],A,rfl,by simpa using ha,fun _ _ _ _ => ⟨trivial,fun _ _ => rfl,rfl⟩⟩
  | cons B Bs ih =>
    let cells := (Finset.univ : Finset (Fin d × Fin d)).toList
    let size := 9*d^3
    let next := r+size
    let M' := M*((2*d)*N)
    have hfit' : M'*((2*d)*N)^Bs.length < 2^w := by
      have H : M'*((2*d)*N)^Bs.length = M*((2*d)*N)^(B::Bs).length := by
        rw [List.length_cons,pow_succ]; dsimp [M']; ring
      rw [H]
      exact hfit
    have Hstep : (2*d)*(M*N) < 2^w := by
      have H : (2*d)*(M*N) = M' := by dsimp [M']; ring
      rw [H]
      exact (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans_lt hfit'
    obtain ⟨step, ws, hstepLen, hStep⟩ := gaussianMatrix_schedule A B cells r zero M N w hz ha
      (hf B (by simp)) Hstep
    have hsize : step.length = size := by rw [hstepLen]; simp [cells,size,Fintype.card_prod]; ring
    let C : GaussianWires d := ⟨fun i j => (ws (i,j)).1,fun i j => (ws (i,j)).2⟩
    have hc : C.prior next := by
      intro i j
      obtain ⟨_,_,hq⟩ := hStep (fun _ => 0) rfl (fun _ _ => by simp [Nat.zero_le])
        (fun _ _ => by simp [Nat.zero_le])
      obtain ⟨h₁,h₂,_,_⟩ := hq (i,j) (by simp [cells])
      exact ⟨by simpa [C,next,hsize] using h₁,by simpa [C,next,hsize] using h₂⟩
    obtain ⟨tail,out,hlen,hprior,hTail⟩ := ih C next (by dsimp [next]; omega) hc
      (fun B hB i j => ⟨(hf B (List.mem_cons_of_mem _ hB) i j).1.trans_le (Nat.le_add_right ..),
        (hf B (List.mem_cons_of_mem _ hB) i j).2.trans_le (Nat.le_add_right ..)⟩) M' hfit'
    refine ⟨step++tail,out,by rw [List.length_append,hsize,hlen,List.length_cons,Nat.mul_succ,Nat.add_comm],
      by simpa [next,hsize,Nat.add_assoc] using hprior,?_⟩
    intro u hzero hA hB
    let v := run u step
    obtain ⟨hS,hkeep,hentries⟩ := hStep u hzero hA (hB _ (by simp))
    have hC : C.read v = (A.read u).mul (B.read u) := by
      apply same_integer_matrix
      · ext i j
        exact (hentries (i,j) (by simp [cells])).2.2.1
      · ext i j
        exact (hentries (i,j) (by simp [cells])).2.2.2
    have hCB : C.bounded v M' := by
      intro i j
      have H := product_bound (A.read u) (B.read u) M N hA (hB B (by simp)) i j
      have Hr : (2*d)*(M*N) = M' := by dsimp [M']; ring
      rw [Hr,← hC] at H
      exact H
    have hBv (T : GaussianWires d) (hT : T ∈ Bs) : T.read v = T.read u := by
      have H := hf T (List.mem_cons_of_mem _ hT)
      apply same_integer_matrix
      · ext i j
        exact hkeep _ (H i j).1
      · ext i j
        exact hkeep _ (H i j).2
    have hbv (T : GaussianWires d) (hT : T ∈ Bs) : T.bounded v N := by
      intro i j
      have H := hB T (List.mem_cons_of_mem _ hT) i j
      have E := hBv T hT
      exact ⟨(congrArg (fun M => (M.re i j).natAbs) E).trans_le H.1,
        (congrArg (fun M => (M.im i j).natAbs) E).trans_le H.2⟩
    obtain ⟨HS,HP,HE⟩ := hTail v ((hkeep _ hz).trans hzero) hCB hbv
    rw [local_safe_append,local_run_append]
    refine ⟨⟨hS,HS⟩,fun i hi => (HP _ (by dsimp [next]; omega)).trans (hkeep _ hi),?_⟩
    rw [HE,hC,List.foldl_cons]
    apply local_foldl_congr
    intro X T hT
    rw [hBv T hT]

end HKOT23.FiniteDecoder

private theorem seed_run_append (u : ℕ → ℤ) (a b : List Instruction) :
    run u (a++b) = run (run u a) b := by simp [run,List.foldl_append]

private theorem seed_safe_append (w : ℕ) (u : ℕ → ℤ) (a b : List Instruction) :
    safe w u (a++b) ↔ safe w u a ∧ safe w (run u a) b := by
  induction a generalizing u with
  | nil => simp [safe,run]
  | cons i is ih =>
    change i.op.fits w u ∧ safe w (i.step u) (is++b) ↔
      (i.op.fits w u ∧ safe w (i.step u) is) ∧ safe w (run (i.step u) is) b
    rw [ih,and_assoc]

private theorem seed_table (h : ℕ) (table : (Fin h → Bool) → ℤ) (bits : Fin h → ℕ)
    (r w : ℕ) (hb : ∀ i, bits i < r) (ht : ∀ x, (table x).natAbs < 2^w) :
    ∃ (code : List Instruction) (out : ℕ),
      code.length+1 = 2*2^h ∧ out < r+code.length ∧
        ∀ u : ℕ → ℤ, safe w u code ∧ (∀ j < r, run u code j = u j) ∧
          run u code out = table (fun i => decide (u (bits i) < 0)) := by
  induction h generalizing r with
  | zero =>
    let empty : Fin 0 → Bool := fun i => Fin.elim0 i
    refine ⟨[⟨.constant (table empty),r⟩],r,rfl,by simp,?_⟩
    intro u
    refine ⟨⟨ht _,trivial⟩,?_,?_⟩
    · intro j hj
      exact Function.update_of_ne (Nat.ne_of_lt hj) ..
    · change Function.update u r (table empty) r = _
      rw [Function.update_self]
      congr
      funext i
      exact Fin.elim0 i
  | succ h ih =>
    let tails : Fin h → ℕ := fun i => bits i.succ
    let ltable (x : Fin h → Bool) := table (Fin.cons false x)
    let rtable (x : Fin h → Bool) := table (Fin.cons true x)
    obtain ⟨left,lout,hl,hlo,hlrun⟩ := ih ltable tails r (fun i => hb i.succ)
      (fun x => ht (Fin.cons false x))
    let mid := r+left.length
    obtain ⟨right,rout,hr,hro,hrrun⟩ := ih rtable tails mid (fun i => (hb i.succ).trans_le (Nat.le_add_right ..))
      (fun x => ht (Fin.cons true x))
    let last := mid+right.length
    let pick : Instruction := ⟨.select (bits 0) rout lout,last⟩
    have Hlen : (left++right++[pick]).length+1 = 2*2^(h+1) := by
      simp only [List.length_append,List.length_cons,List.length_nil,pow_succ]
      omega
    refine ⟨left++right++[pick],last,Hlen,?_,?_⟩
    · simp [last,mid,Nat.add_assoc]
    · intro u
      let v := run u left
      let t := run v right
      obtain ⟨hls,hlk,hlv⟩ := hlrun u
      obtain ⟨hrs,hrk,hrv⟩ := hrrun v
      change v lout = _ at hlv
      change t rout = _ at hrv
      have hkeep (j : ℕ) (hj : j < r) : t j = u j :=
        (hrk j (hj.trans_le (Nat.le_add_right ..))).trans (hlk j hj)
      have ht0 : t (bits 0) = u (bits 0) := hkeep _ (hb 0)
      have htL : t lout = v lout := hrk lout hlo
      have hTail : (fun i => decide (v (tails i)<0)) = fun i => decide (u (tails i)<0) := by
        funext i
        have E : v (tails i) = u (tails i) := hlk _ (hb i.succ)
        rw [E]
      rw [hTail] at hrv
      simp only [seed_run_append,seed_safe_append]
      refine ⟨⟨⟨hls,hrs⟩,trivial,trivial⟩,?_,?_⟩
      · intro j hj
        have hne : j ≠ last := by dsimp [last,mid]; omega
        change Function.update t last _ j = _
        rw [Function.update_of_ne hne]
        exact hkeep j hj
      · change Function.update t last (if t (bits 0) < 0 then t rout else t lout) last = _
        rw [Function.update_self,ht0,htL,hlv,hrv]
        have hshape : (fun i => decide (u (bits i) < 0)) =
            Fin.cons (decide (u (bits 0) < 0)) (fun i : Fin h => decide (u (tails i) < 0)) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp [tails]
        rw [hshape]
        by_cases H : u (bits 0) < 0 <;> simp [H,ltable,rtable]

private theorem run_append' (u : ℕ → ℤ) (a b : List Instruction) :
    run u (a++b) = run (run u a) b := by simp [run,List.foldl_append]

private theorem safe_append' (w : ℕ) (u : ℕ → ℤ) (a b : List Instruction) :
    safe w u (a++b) ↔ safe w u a ∧ safe w (run u a) b := by
  induction a generalizing u with
  | nil => simp [safe,run]
  | cons i is ih =>
    change i.op.fits w u ∧ safe w (i.step u) (is++b) ↔
      (i.op.fits w u ∧ safe w (i.step u) is) ∧ safe w (run (i.step u) is) b
    rw [ih,and_assoc]

private theorem compose_traces {α β : Type*} (tasks : List α) (r w : ℕ) (cost : α → ℕ)
    (Valid : (ℕ → ℤ) → Prop) (value : α → (ℕ → ℤ) → β → ℤ)
    (hValid : ∀ (u v : ℕ → ℤ), (∀ i < r, v i = u i) → Valid u → Valid v)
    (hvalue : ∀ a (u v : ℕ → ℤ), (∀ i < r, v i = u i) → value a v = value a u)
    (hTask : ∀ a ∈ tasks, ∀ start, r ≤ start →
      ∃ (code : List Instruction) (out : β → ℕ),
        code.length ≤ cost a ∧ (∀ b, out b < start+code.length) ∧
        ∀ u, Valid u → safe w u code ∧ (∀ i < start, run u code i = u i) ∧
          ∀ b, run u code (out b) = value a u b) :
    ∃ (code : List Instruction) (out : α → β → ℕ),
      code.length ≤ (tasks.map cost).sum ∧
      (∀ a ∈ tasks, ∀ b, out a b < r+code.length) ∧
      ∀ u, Valid u → safe w u code ∧ (∀ i < r, run u code i = u i) ∧
        ∀ a ∈ tasks, ∀ b, run u code (out a b) = value a u b := by
  classical
  have H (start : ℕ) (hstart : r ≤ start) :
      ∃ (code : List Instruction) (out : α → β → ℕ),
        code.length ≤ (tasks.map cost).sum ∧
        (∀ a ∈ tasks, ∀ b, out a b < start+code.length) ∧
        ∀ u, Valid u → safe w u code ∧ (∀ i < start, run u code i = u i) ∧
          ∀ a ∈ tasks, ∀ b, run u code (out a b) = value a u b := by
    induction tasks generalizing start with
    | nil =>
      exact ⟨[],fun _ _ => 0,by simp,by simp,fun _ _ => ⟨trivial,fun _ _ => rfl,by simp⟩⟩
    | cons a ts ih =>
      have hin : a ∈ a::ts := by simp
      obtain ⟨head,headOut,headCost,headAddr,headSpec⟩ := hTask a hin start hstart
      let mid := start+head.length
      obtain ⟨tail,tailOut,tailCost,tailAddr,tailSpec⟩ := ih
        (fun a ha => hTask a (List.mem_cons_of_mem _ ha)) mid (by dsimp [mid]; omega)
      let out (c : α) (b : β) := if c = a then headOut b else tailOut c b
      have hlen : (head++tail).length = head.length+tail.length := List.length_append ..
      refine ⟨head++tail,out,?_,?_,?_⟩
      · rw [hlen]
        exact Nat.add_le_add headCost tailCost
      · intro c hc b
        by_cases H : c = a
        · rw [show out c b = headOut b by simp [out,H],hlen,← Nat.add_assoc]
          exact (headAddr b).trans_le (Nat.le_add_right ..)
        · rw [show out c b = tailOut c b by simp [out,H],hlen,← Nat.add_assoc]
          exact tailAddr c ((List.mem_cons.mp hc).resolve_left H) b
      · intro u hu
        let v := run u head
        obtain ⟨hh,hkeep,hread⟩ := headSpec u hu
        have hscope (i : ℕ) (hi : i < r) : v i = u i := hkeep i (hi.trans_le hstart)
        obtain ⟨ht,htkeep,htread⟩ := tailSpec v (hValid u v hscope hu)
        rw [safe_append',run_append']
        refine ⟨⟨hh,ht⟩,fun i hi => (htkeep i (by dsimp [mid]; omega)).trans (hkeep i hi),?_⟩
        intro c hc b
        by_cases H : c = a
        · subst c
          rw [show out a b = headOut b by simp [out],htkeep _ (headAddr b)]
          exact hread b
        · rw [show out c b = tailOut c b by simp [out,H],
            htread c ((List.mem_cons.mp hc).resolve_left H) b,hvalue c u v hscope]
  exact H r le_rfl

open HKOT23.FiniteDecoder

private theorem gauss_assoc {d : ℕ} (X Y Z : Section5IntegerMatrix d) :
    (X.mul Y).mul Z = X.mul (Y.mul Z) := by
  apply same_integer_matrix <;> simp only [Section5IntegerMatrix.mul] <;> noncomm_ring

private theorem gauss_one_mul {d : ℕ} (X : Section5IntegerMatrix d) :
    (Section5IntegerMatrix.one d).mul X = X := by
  apply same_integer_matrix <;> simp [Section5IntegerMatrix.one,Section5IntegerMatrix.mul]

private theorem gauss_mul_one {d : ℕ} (X : Section5IntegerMatrix d) :
    X.mul (Section5IntegerMatrix.one d) = X := by
  apply same_integer_matrix <;> simp [Section5IntegerMatrix.one,Section5IntegerMatrix.mul]

private theorem walk_fold {d : ℕ} (l : List (Section5IntegerMatrix d)) :
    l.reverse.foldl Section5IntegerMatrix.mul (Section5IntegerMatrix.one d) =
      l.foldl (fun A B => B.mul A) (Section5IntegerMatrix.one d) := by
  have E (xs : List (Section5IntegerMatrix d)) (A : Section5IntegerMatrix d) :
      xs.foldl (fun Q B => B.mul Q) A =
        (xs.foldl (fun Q B => B.mul Q) (Section5IntegerMatrix.one d)).mul A := by
    induction xs generalizing A with
    | nil => simp [gauss_one_mul]
    | cons h t ih =>
      simp only [List.foldl_cons,gauss_mul_one]
      rw [ih (h.mul A),ih h,gauss_assoc]
  induction l with
  | nil => rfl
  | cons h t ih =>
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,gauss_mul_one]
    rw [ih]
    exact (E t h).symm

private theorem walk_numerator {d L h : ℕ} (hd : 0 < d) (num : (Fin h → Bool) → Section5IntegerMatrix d)
    (loc : Fin L → Fin h → ℕ) (ar ai : Fin d → Fin d → ℕ)
    (r zero w : ℕ) (hz : zero < r) (ha : ∀ i j, ar i j < r ∧ ai i j < r)
    (hloc : ∀ t i, loc t i < r)
    (hnum : ∀ b i j, ((num b).re i j).natAbs ≤ 5 ∧ ((num b).im i j).natAbs ≤ 5)
    (hsmall : 5 < 2^w) (hfit : (10*d)^L < 2^w) :
    ∃ (code : List Instruction) (ore oim : Fin d → Fin d → ℕ),
      code.length ≤ L*2*d*d*(2*2^h)+9*d^3*L ∧
        (∀ i j, ore i j < r+code.length ∧ oim i j < r+code.length) ∧
        ∀ u : ℕ → ℤ, u zero = 0 →
          (∀ i j, u (ar i j) = (Section5IntegerMatrix.one d).re i j ∧
            u (ai i j) = (Section5IntegerMatrix.one d).im i j) →
          let W := (List.ofFn (fun t : Fin L => num (fun i => decide (u (loc t i)<0)))).foldl
            (fun A B => B.mul A) (Section5IntegerMatrix.one d)
          safe w u code ∧ (∀ i<r, run u code i = u i) ∧
          ∀ i j, run u code (ore i j) = W.re i j ∧ run u code (oim i j) = W.im i j := by
  classical
  let T := Fin L × Bool × Fin d × Fin d
  let tasks := (Finset.univ : Finset T).toList
  let table (s : T) (b : Fin h → Bool) :=
    if s.2.1 then (num b).im s.2.2.1 s.2.2.2 else (num b).re s.2.2.1 s.2.2.2
  let value (s : T) (u : ℕ → ℤ) (_ : Unit) := table s (fun i => decide (u (loc s.1 i) < 0))
  have hs_table (s : T) (b : Fin h → Bool) : (table s b).natAbs ≤ 5 := by
    dsimp [table]
    split
    · exact (hnum _ _ _).2
    · exact (hnum _ _ _).1
  obtain ⟨tab,out,htab,hout,htable⟩ :=
    compose_traces (β := Unit) tasks r w (fun _ => 2*2^h) (fun _ => True) value (by simp)
      (by intro s u v H; funext j; apply congrArg (table s); funext i; rw [H _ (hloc _ _)])
      (by
        intro s _ start hstart
        obtain ⟨code,out,hlen,hout,hsem⟩ := seed_table h (table s) (loc s.1) start w
          (fun i => (hloc _ _).trans_le hstart) (fun b => (hs_table _ _).trans_lt hsmall)
        exact ⟨code,fun _ => out, by omega,fun _ => hout,fun u _ =>
          ⟨(hsem u).1,(hsem u).2.1,fun _ => (hsem u).2.2⟩⟩)
  let next := r+tab.length
  let A : GaussianWires d := ⟨ar,ai⟩
  let get (t : Fin L) : GaussianWires d :=
    ⟨fun i j => out (t,false,i,j) (),fun i j => out (t,true,i,j) ()⟩
  let seq := (List.ofFn get).reverse
  have Hprior (t : Fin L) : (get t).prior next := fun i j =>
    ⟨hout _ (by simp [tasks]) (),hout _ (by simp [tasks]) ()⟩
  have Aloc : A.prior next := fun i j =>
    ⟨(ha i j).1.trans_le (Nat.le_add_right ..),(ha i j).2.trans_le (Nat.le_add_right ..)⟩
  have hz' : zero < next := hz.trans_le (Nat.le_add_right ..)
  have fprior (F : GaussianWires d) (hF : F ∈ seq) : F.prior next := by
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hF)
    exact Hprior t
  obtain ⟨mul,final,hlen,hfin,hmul⟩ := gaussianFold_schedule A seq next zero 5 w hz' Aloc fprior
    (by omega) 1 (by simpa [seq,show 2*d*5 = 10*d by ring] using hfit)
  have hlen' : mul.length = 9*d^3*L := by simpa [seq] using hlen
  have htab' : tab.length ≤ L*2*d*d*(2*2^h) := by
    simpa [tasks,T,Fintype.card_prod,Nat.mul_assoc] using htab
  refine ⟨tab++mul,final.re,final.im,?_,?_,?_⟩
  · rw [List.length_append,hlen']; omega
  · intro i j
    simpa [List.length_append,next,Nat.add_assoc] using hfin i j
  intro u hzero hin W
  let v := run u tab
  obtain ⟨hSafe,hprev,hout'⟩ := htable u trivial
  have hA : A.read v = Section5IntegerMatrix.one d := by
    apply same_integer_matrix
    · ext i j
      exact (hprev _ (ha i j).1).trans (hin i j).1
    · ext i j
      exact (hprev _ (ha i j).2).trans (hin i j).2
  have hA' : A.bounded v 1 := by
    intro i j
    change ((A.read v).re i j).natAbs ≤ 1 ∧ ((A.read v).im i j).natAbs ≤ 1
    rw [hA]
    by_cases h : i=j <;> simp [Section5IntegerMatrix.one,Matrix.one_apply,h]
  have hv (t : Fin L) : (get t).read v = num (fun i => decide (u (loc t i)<0)) := by
    apply same_integer_matrix
    · ext i j
      simpa [value,table,get,GaussianWires.read,v] using hout' (t,false,i,j) (by simp [tasks]) ()
    · ext i j
      simpa [value,table,get,GaussianWires.read,v] using hout' (t,true,i,j) (by simp [tasks]) ()
  have hB (F : GaussianWires d) (hF : F ∈ seq) : F.bounded v 5 := by
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hF)
    intro i j
    change (((get t).read v).re i j).natAbs ≤ 5 ∧ (((get t).read v).im i j).natAbs ≤ 5
    rw [hv]
    exact hnum _ _ _
  obtain ⟨hs,hp,he⟩ := hmul v ((hprev _ hz).trans hzero) hA' hB
  have H : final.read (run v mul) = W := by
    rw [he,hA]
    rw [← List.foldl_map]
    have hmap : seq.map (GaussianWires.read v) =
        (List.ofFn (fun t : Fin L => num (fun i => decide (u (loc t i)<0)))).reverse := by
      simp only [seq,List.map_reverse,List.map_ofFn,Function.comp_def,hv]
    rw [hmap]
    exact walk_fold _
  rw [local_safe_append,local_run_append]
  exact ⟨⟨hSafe,hs⟩,fun i hi => (hp i (hi.trans_le (Nat.le_add_right ..))).trans (hprev _ hi),
    fun i j => ⟨congrArg (fun M => M.re i j) H,congrArg (fun M => M.im i j) H⟩⟩

private theorem register_run_append (u : ℕ → ℤ) (a b : List Instruction) :
    run u (a++b) = run (run u a) b := by simp [run,List.foldl_append]

private theorem register_safe_append (w : ℕ) (u : ℕ → ℤ) (a b : List Instruction) :
    safe w u (a++b) ↔ safe w u a ∧ safe w (run u a) b := by
  induction a generalizing u with
  | nil => simp [safe,run]
  | cons i is ih =>
    change i.op.fits w u ∧ safe w (i.step u) (is++b) ↔
      (i.op.fits w u ∧ safe w (i.step u) is) ∧ safe w (run (i.step u) is) b
    rw [ih,and_assoc]

private theorem register_table (h : ℕ) (table : (Fin h → Bool) → ℕ) (bits : Fin h → ℕ)
    (r w : ℕ) (hb : ∀ i, bits i < r) (ht : ∀ x, table x < r) :
    ∃ (code : List Instruction) (out : ℕ),
      code.length+1 = 2*2^h ∧ out < r+code.length ∧
        ∀ u : ℕ → ℤ, safe w u code ∧ (∀ j < r, run u code j = u j) ∧
          run u code out = u (table (fun i => decide (u (bits i) < 0))) := by
  induction h generalizing r with
  | zero =>
    let empty : Fin 0 → Bool := fun i => Fin.elim0 i
    refine ⟨[⟨.select (table empty) (table empty) (table empty),r⟩],r,rfl,by simp,?_⟩
    intro u
    refine ⟨⟨trivial,trivial⟩,?_,?_⟩
    · intro j hj
      exact Function.update_of_ne (Nat.ne_of_lt hj) ..
    · change Function.update u r (if u (table empty) < 0 then u (table empty) else u (table empty)) r = _
      rw [Function.update_self,ite_self]
      congr
      funext i
      exact Fin.elim0 i
  | succ h ih =>
    let tails : Fin h → ℕ := fun i => bits i.succ
    let ltable (x : Fin h → Bool) := table (Fin.cons false x)
    let rtable (x : Fin h → Bool) := table (Fin.cons true x)
    obtain ⟨left,lout,hl,hlo,hlrun⟩ := ih ltable tails r (fun i => hb i.succ)
      (fun x => ht (Fin.cons false x))
    let mid := r+left.length
    obtain ⟨right,rout,hr,hro,hrrun⟩ := ih rtable tails mid (fun i => (hb i.succ).trans_le (Nat.le_add_right ..))
      (fun x => (ht (Fin.cons true x)).trans_le (Nat.le_add_right ..))
    let last := mid+right.length
    let pick : Instruction := ⟨.select (bits 0) rout lout,last⟩
    have Hlen : (left++right++[pick]).length+1 = 2*2^(h+1) := by
      simp only [List.length_append,List.length_cons,List.length_nil,pow_succ]
      omega
    refine ⟨left++right++[pick],last,Hlen,?_,?_⟩
    · simp [last,mid,Nat.add_assoc]
    · intro u
      let v := run u left
      let t := run v right
      obtain ⟨hls,hlk,hlv⟩ := hlrun u
      obtain ⟨hrs,hrk,hrv⟩ := hrrun v
      change v lout = _ at hlv
      change t rout = _ at hrv
      have hkeep (j : ℕ) (hj : j < r) : t j = u j :=
        (hrk j (hj.trans_le (Nat.le_add_right ..))).trans (hlk j hj)
      have ht0 : t (bits 0) = u (bits 0) := hkeep _ (hb 0)
      have htL : t lout = v lout := hrk lout hlo
      have hTail : (fun i => decide (v (tails i)<0)) = fun i => decide (u (tails i)<0) := by
        funext i
        have E : v (tails i) = u (tails i) := hlk _ (hb i.succ)
        rw [E]
      rw [hTail] at hrv
      have HR : v (rtable (fun i => decide (u (tails i)<0))) = u (rtable (fun i => decide (u (tails i)<0))) := hlk _ (ht _)
      rw [HR] at hrv
      simp only [register_run_append,register_safe_append]
      refine ⟨⟨⟨hls,hrs⟩,trivial,trivial⟩,?_,?_⟩
      · intro j hj
        have hne : j ≠ last := by dsimp [last,mid]; omega
        change Function.update t last _ j = _
        rw [Function.update_of_ne hne]
        exact hkeep j hj
      · change Function.update t last (if t (bits 0) < 0 then t rout else t lout) last = _
        rw [Function.update_self,ht0,htL,hlv,hrv]
        have hshape : (fun i => decide (u (bits i) < 0)) =
            Fin.cons (decide (u (bits 0) < 0)) (fun i : Fin h => decide (u (tails i) < 0)) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp [tails]
        rw [hshape]
        by_cases H : u (bits 0) < 0 <;> simp [H,ltable,rtable]

private def roundedDivisionCode (r a scale denominator : ℕ) : List Instruction :=
  [⟨.neg a,r⟩,⟨.select a r a,r+1⟩,⟨.mul scale (r+1),r+2⟩,
    ⟨.div (r+2) denominator,r+3⟩,⟨.neg (r+3),r+4⟩,
    ⟨.select a (r+4) (r+3),r+5⟩]

private theorem signed_scaled_division_trace (r a scale denominator w : ℕ) (ha : a < r) (hs : scale < r) (hd : denominator < r) :
    ∃ code : List Instruction, code.length = 6 ∧
      ∀ u : ℕ → ℤ, 0 < u denominator → 2*(u denominator).natAbs ≤ 2^w →
        (u scale).natAbs*(u a).natAbs+1 < 2^w →
        safe w u code ∧ (∀ j < r, run u code j = u j) ∧
        run u code (r+5) =
          if u a < 0 then -((u scale)*(-u a) / (u denominator))
          else (u scale)*(u a) / (u denominator) := by
  refine ⟨roundedDivisionCode r a scale denominator,rfl,?_⟩
  intro u hdpos hden hscale
  have H : (if u a < 0 then -u a else u a).natAbs = (u a).natAbs := by
    split <;> simp
  refine ⟨?_,?_,?_⟩
  · simp only [roundedDivisionCode,safe,Instruction.step,Operation.fits,Operation.eval]
    simp (disch := omega) only [Function.update_self,Function.update_of_ne,Int.natAbs_mul,H,true_and,and_true]
    exact ⟨by omega,hdpos,hden,hscale⟩
  · intro j hj
    simp (disch := omega) only [roundedDivisionCode,run,List.foldl_cons,List.foldl_nil,
      Instruction.step,Function.update_of_ne]
  · simp (disch := omega) only [roundedDivisionCode,run,List.foldl_cons,List.foldl_nil,
      Instruction.step,Operation.eval,Function.update_self,Function.update_of_ne]
    split <;> simp_all

open HKOT23.FiniteDecoder

private theorem projector_entry (r a b c d zero scale den M S D w : ℕ)
    (ha : a < r) (hb : b < r) (hc : c < r) (hd : d < r)
    (hz : zero < r) (hs : scale < r) (hden : den < r)
    (hprod : 2*(M*M) < 2^w) (hdiv : S*(2*(M*M))+1 < 2^w) (hD : 2*D ≤ 2^w) :
    ∃ (code : List Instruction) (outRe outIm : ℕ), code.length = 22 ∧
      outRe < r+22 ∧ outIm < r+22 ∧
      ∀ u : ℕ → ℤ, u zero = 0 →
        (u a).natAbs ≤ M → (u b).natAbs ≤ M → (u c).natAbs ≤ M → (u d).natAbs ≤ M →
        (u scale).natAbs ≤ S → 0 < u den → (u den).natAbs ≤ D →
        let rounded (x : ℤ) := if x < 0 then -((u scale)*(-x)/(u den)) else (u scale)*x/(u den)
        safe w u code ∧ (∀ i < r, run u code i = u i) ∧
        run u code outRe = rounded (u a*u c+u b*u d) ∧
        run u code outIm = rounded (u b*u c-u a*u d) := by
  let neg : List Instruction := [⟨.neg d,r⟩]
  let mul := gaussianMultiplyAdd (r+1) a b c r zero zero
  let divReStart := r+10
  let divImStart := r+16
  obtain ⟨qr,hlenR,hR⟩ := signed_scaled_division_trace divReStart (r+8) scale den w
    (by dsimp [divReStart]; omega) (by dsimp [divReStart]; omega) (by dsimp [divReStart]; omega)
  obtain ⟨qi,hlenI,hI⟩ := signed_scaled_division_trace divImStart (r+9) scale den w
    (by dsimp [divImStart]; omega) (by dsimp [divImStart]; omega) (by dsimp [divImStart]; omega)
  refine ⟨neg++mul++qr++qi,divReStart+5,divImStart+5,?_,by dsimp [divReStart]; omega,
    by dsimp [divImStart]; omega,?_⟩
  · simp [neg,mul,gaussianMultiplyAdd,hlenR,hlenI]
  intro u hzero ham hbm hcm hdm hSM hdz hdM rounded
  let v := run u neg
  have H (i : ℕ) (hi : i < r) : v i = u i := Function.update_of_ne (Nat.ne_of_lt hi) ..
  have Hneg : v r = -u d := Function.update_self ..
  have Hsz (i : ℕ) (hi : i < r) (hiM : (u i).natAbs ≤ M) : (v i).natAbs ≤ M := by
    rwa [H i hi]
  obtain ⟨_,hM,hMr,hre,him⟩ := gaussianMultiplyAdd_certificate (r+1) a b c r zero zero
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) v M M 0 w
    (Hsz _ ha ham) (Hsz _ hb hbm) (Hsz _ hc hcm) (by simpa [Hneg] using hdm)
    (by simp [H _ hz,hzero]) (by simp [H _ hz,hzero]) (by simpa using hprod)
  let t := run v mul
  have hkeep (i : ℕ) (hi : i < r) : t i = u i := (hMr i (by omega)).trans (H i hi)
  have exRe : t (r+8) = u a*u c+u b*u d := by
    change t (r+1+7) = _ at hre
    rw [H _ ha,H _ hb,H _ hc,Hneg,H _ hz,hzero] at hre
    simpa [add_assoc,sub_neg_eq_add] using hre
  have exIm : t (r+9) = u b*u c-u a*u d := by
    change t (r+1+8) = _ at him
    rw [H _ ha,H _ hb,H _ hc,Hneg,H _ hz,hzero] at him
    simpa [add_assoc,mul_neg,sub_eq_add_neg,add_comm] using him
  have bR : (t (r+8)).natAbs ≤ 2*(M*M) := by
    rw [exRe]
    exact (Int.natAbs_add_le ..).trans (by
      rw [Int.natAbs_mul,Int.natAbs_mul,two_mul]
      exact Nat.add_le_add (Nat.mul_le_mul ham hcm) (Nat.mul_le_mul hbm hdm))
  have bI : (t (r+9)).natAbs ≤ 2*(M*M) := by
    rw [exIm,sub_eq_add_neg]
    exact (Int.natAbs_add_le ..).trans (by
      rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_mul,two_mul]
      exact Nat.add_le_add (Nat.mul_le_mul hbm hcm) (Nat.mul_le_mul ham hdm))
  have boundS (x : ℤ) (hx : x.natAbs ≤ 2*(M*M)) : (u scale).natAbs*x.natAbs+1 < 2^w :=
    (Nat.add_le_add_right (Nat.mul_le_mul hSM hx) 1).trans_lt hdiv
  have boundD : 2*(u den).natAbs ≤ 2^w := (Nat.mul_le_mul_left 2 hdM).trans hD
  obtain ⟨safeR,keepR,outR⟩ := hR t (by rwa [hkeep _ hden]) (by rwa [hkeep _ hden])
    (by rw [hkeep _ hs]; exact boundS _ bR)
  let t' := run t qr
  have Ikeep (i : ℕ) (hi : i < r) : t' i = u i :=
    (keepR _ (by dsimp [divReStart]; omega)).trans (hkeep _ hi)
  have hTI : t' (r+9) = t (r+9) := keepR _ (by dsimp [divReStart]; omega)
  obtain ⟨safeI,keepI,outI⟩ := hI t' (by rwa [Ikeep _ hden]) (by rwa [Ikeep _ hden])
    (by rw [Ikeep _ hs,hTI]; exact boundS _ bI)
  simp only [local_safe_append,local_run_append]
  refine ⟨⟨⟨⟨⟨trivial,trivial⟩,hM⟩,safeR⟩,safeI⟩,?_,?_,?_⟩
  · intro i hi
    exact (keepI _ (by dsimp [divImStart]; omega)).trans (Ikeep _ hi)
  · change run t' qi (divReStart+5) = _
    rw [keepI _ (by dsimp [divReStart,divImStart]; omega)]
    change t' (divReStart+5) = _
    change t' (divReStart+5) = _ at outR
    rw [outR,hkeep _ hs,hkeep _ hden,exRe]
  · change run t' qi (divImStart+5) = _
    rw [outI,Ikeep _ hs,Ikeep _ hden,hTI,exIm]

private theorem agg_run_append (u : ℕ → ℤ) (a b : List Instruction) :
    run u (a++b) = run (run u a) b := by simp [run,List.foldl_append]

private theorem agg_safe_append (w : ℕ) (u : ℕ → ℤ) (a b : List Instruction) :
    safe w u (a++b) ↔ safe w u a ∧ safe w (run u a) b := by
  induction a generalizing u with
  | nil => simp [safe,run]
  | cons i is ih =>
    change i.op.fits w u ∧ safe w (i.step u) (is++b) ↔
      (i.op.fits w u ∧ safe w (i.step u) is) ∧ safe w (run (i.step u) is) b
    rw [ih,and_assoc]


open QAlgorithms

private theorem selected_projector {b : ℕ} (ar ai : Fin (2^b) → Fin (2^b) → ℕ)
    (bits : Fin b → ℕ) (r zero scale den M S D w : ℕ)
    (hz : zero < r) (hs : scale < r) (hd : den < r)
    (hb : ∀ i, bits i < r) (hA : ∀ i j, ar i j < r ∧ ai i j < r)
    (hprod : 2*(M*M) < 2^w) (hdiv : S*(2*(M*M))+1 < 2^w) (hD : 2*D ≤ 2^w) :
    let d := 2^b
    ∃ (code : List Instruction) (ore oim : Fin d → Fin d → ℕ),
      code.length ≤ 26*d*d ∧ (∀ i j, ore i j < r+code.length ∧ oim i j < r+code.length) ∧
      ∀ u : ℕ → ℤ, u zero = 0 →
        (u scale).natAbs ≤ S → 0 < u den → (u den).natAbs ≤ D →
        (∀ i j, (u (ar i j)).natAbs ≤ M ∧ (u (ai i j)).natAbs ≤ M) →
        let k := bitsEquivFin b (fun i => decide (u (bits i) < 0))
        let re := fun i => u (ar i k)
        let im := fun i => u (ai i k)
        let rounded (x : ℤ) := if x < 0 then -((u scale)*(-x)/(u den)) else (u scale)*x/(u den)
        safe w u code ∧ (∀ i < r, run u code i = u i) ∧
        ∀ i j, run u code (ore i j) = rounded (re i*re j+im i*im j) ∧
          run u code (oim i j) = rounded (im i*re j-re i*im j) := by
  classical
  intro d
  let k (u : ℕ → ℤ) := bitsEquivFin b (fun i => decide (u (bits i)<0))
  let rowTasks := (Finset.univ : Finset (Bool × Fin d)).toList
  let addr (a : Bool × Fin d) (x : Fin b → Bool) : ℕ :=
    if a.1 then ai a.2 (bitsEquivFin b x) else ar a.2 (bitsEquivFin b x)
  let rowVal (a : Bool × Fin d) (u : ℕ → ℤ) (_ : Unit) :=
    u (addr a (fun i => decide (u (bits i)<0)))
  have ha (a : Bool × Fin d) (x : Fin b → Bool) : addr a x < r := by
    rcases a with ⟨a,i⟩
    cases a
    · exact (hA _ _).1
    · exact (hA _ _).2
  obtain ⟨tab,tabOut,tabLen,tabAddr,tabSpec⟩ :=
    compose_traces (β := Unit) rowTasks r w (fun _ => 2*d) (fun _ => True) rowVal (by simp)
      (by
        intro a u v h
        funext j
        have E : (fun i => decide (v (bits i)<0)) = fun i => decide (u (bits i)<0) := by
          funext i; rw [h _ (hb _)]
        change v (addr a _) = u (addr a _)
        rw [E,h _ (ha _ _)])
      (by
        intro a _ start hstart
        obtain ⟨code,out,hlen,hout,hsem⟩ := register_table b (addr a) bits start w
          (fun i => (hb i).trans_le hstart) (fun x => (ha a x).trans_le hstart)
        exact ⟨code,fun _ => out, by dsimp [d]; omega,fun _ => hout,fun u _ =>
          ⟨(hsem u).1,(hsem u).2.1,fun _ => (hsem u).2.2⟩⟩)
  let next := r+tab.length
  let re (i : Fin d) := tabOut (false,i) ()
  let im (i : Fin d) := tabOut (true,i) ()
  have hr (i : Fin d) : re i < next := tabAddr _ (by simp [rowTasks]) ()
  have hi (i : Fin d) : im i < next := tabAddr _ (by simp [rowTasks]) ()
  let tasks := (Finset.univ : Finset (Fin d × Fin d)).toList
  let Valid (u : ℕ → ℤ) :=
    u zero = 0 ∧ (u scale).natAbs ≤ S ∧ 0 < u den ∧ (u den).natAbs ≤ D ∧
      ∀ i : Fin d, (u (re i)).natAbs ≤ M ∧ (u (im i)).natAbs ≤ M
  let val (cell : Fin d × Fin d) (u : ℕ → ℤ) (i : Bool) :=
    let rounded (x : ℤ) := if x < 0 then -((u scale)*(-x)/(u den)) else (u scale)*x/(u den)
    if i then rounded (u (im cell.1)*u (re cell.2)-u (re cell.1)*u (im cell.2))
    else rounded (u (re cell.1)*u (re cell.2)+u (im cell.1)*u (im cell.2))
  have hz' : zero < next := hz.trans_le (Nat.le_add_right ..)
  have hs' : scale < next := hs.trans_le (Nat.le_add_right ..)
  have hd' : den < next := hd.trans_le (Nat.le_add_right ..)
  obtain ⟨proj,projOut,projLen,projAddr,projSpec⟩ := compose_traces tasks next w (fun _ => 22) Valid val
    (by intro u v H h; simpa [Valid,H _ hz',H _ hs',H _ hd',H _ (hr _),H _ (hi _)] using h)
    (by intro a u v H; funext j; simp [val,H _ hs',H _ hd',H _ (hr _),H _ (hi _)])
    (by
      intro c _ top ht
      obtain ⟨code,x,y,hc,hx,hy,hsem⟩ := projector_entry top
        (re c.1) (im c.1) (re c.2) (im c.2) zero scale den M S D w
        ((hr _).trans_le ht) ((hi _).trans_le ht) ((hr _).trans_le ht) ((hi _).trans_le ht)
        (hz'.trans_le ht) (hs'.trans_le ht) (hd'.trans_le ht) hprod hdiv hD
      let out (b : Bool) := if b then y else x
      refine ⟨code,out,hc.le,?_,?_⟩
      · intro b
        rw [hc]
        cases b <;> simpa [out]
      · intro u hu
        obtain ⟨h0,hS,hD,hDen,hv⟩ := hu
        obtain ⟨hsa,hp,he₁,he₂⟩ := hsem u h0 (hv _).1 (hv _).2 (hv _).1 (hv _).2 hS hD hDen
        exact ⟨hsa,hp,fun b => by cases b; exact he₁; exact he₂⟩)
  have tabLen' : tab.length ≤ (2*d)*(2*d) := by simpa [rowTasks,Fintype.card_prod] using tabLen
  have projLen' : proj.length ≤ d*d*22 := by simpa [tasks,Fintype.card_prod] using projLen
  refine ⟨tab++proj,fun i j => projOut (i,j) false,fun i j => projOut (i,j) true,?_,?_,?_⟩
  · rw [List.length_append]
    exact (Nat.add_le_add tabLen' projLen').trans_eq (by ring)
  · intro i j
    have H := projAddr (i,j) (by simp [tasks])
    simpa [next,List.length_append,Nat.add_assoc] using And.intro (H false) (H true)
  intro u h0 hS hD hDen hU j re0 im0 rounded
  let v := run u tab
  obtain ⟨hT,hkeep,hread⟩ := tabSpec u trivial
  have vRe (i : Fin d) : v (re i) = re0 i := by
    simpa [re,re0,rowVal,addr,v,k,j] using hread (false,i) (by simp [rowTasks]) ()
  have vIm (i : Fin d) : v (im i) = im0 i := by
    simpa [im,im0,rowVal,addr,v,k,j] using hread (true,i) (by simp [rowTasks]) ()
  have Hkeep (i : ℕ) (hi : i < r) : v i = u i := hkeep i hi
  have vV : Valid v := by
    refine ⟨(hkeep _ hz).trans h0,by rwa [Hkeep _ hs],by rwa [Hkeep _ hd],by rwa [Hkeep _ hd],?_⟩
    intro i
    rw [vRe,vIm]
    exact hU i j
  obtain ⟨hP,hPk,hPout⟩ := projSpec v vV
  rw [agg_safe_append,agg_run_append]
  refine ⟨⟨hT,hP⟩,fun i hi => (hPk _ (hi.trans_le (Nat.le_add_right ..))).trans (hkeep _ hi),?_⟩
  intro i j
  have H := hPout (i,j) (by simp [tasks])
  refine ⟨?_,?_⟩
  · simpa only [val, Bool.false_eq_true, if_false, rounded,Hkeep _ hs,Hkeep _ hd,vRe,vIm] using H false
  · simpa only [val, Bool.true_eq, if_true, rounded,Hkeep _ hs,Hkeep _ hd,vRe,vIm] using H true

private theorem walk_coefficient_bound {d : ℕ} (factors : List (Section5IntegerMatrix d))
    (hf : ∀ F ∈ factors, ∀ i j, (F.re i j).natAbs ≤ 5 ∧ (F.im i j).natAbs ≤ 5) :
    let A := factors.foldl (fun Q R => R.mul Q) (Section5IntegerMatrix.one d)
    ∀ i j, (A.re i j).natAbs ≤ (10*d)^factors.length ∧ (A.im i j).natAbs ≤ (10*d)^factors.length := by
  have H (A : Section5IntegerMatrix d) (M : ℕ)
      (hA : ∀ i j, (A.re i j).natAbs ≤ M ∧ (A.im i j).natAbs ≤ M) :
      ∀ i j, (((factors.foldl (fun Q R => R.mul Q) A).re i j).natAbs ≤ M*(10*d)^factors.length) ∧
        ((factors.foldl (fun Q R => R.mul Q) A).im i j).natAbs ≤ M*(10*d)^factors.length := by
    induction factors generalizing A M with
    | nil => simpa
    | cons F Fs ih =>
      have hf' : ∀ B ∈ Fs, ∀ i j, (B.re i j).natAbs ≤ 5 ∧ (B.im i j).natAbs ≤ 5 :=
        fun B h => hf B (List.mem_cons_of_mem _ h)
      have hB (i j : Fin d) : ((F.mul A).re i j).natAbs ≤ M*(10*d) ∧
          ((F.mul A).im i j).natAbs ≤ M*(10*d) := by
        convert product_bound F A 5 M (hf F (by simp)) hA i j using 1 <;> ring
      have W := ih hf' (F.mul A) (M*(10*d)) hB
      simpa only [List.foldl_cons,List.length_cons,pow_succ,Nat.mul_assoc,Nat.mul_comm (10*d)] using W
  simpa only [one_mul] using H (Section5IntegerMatrix.one d) 1 (by
    intro i j
    by_cases h : i=j <;> simp [Section5IntegerMatrix.one,Matrix.one_apply,h])

private theorem walk_projector (b L h : ℕ) (num : (Fin h → Bool) → Section5IntegerMatrix (2^b))
    (loc : Fin L → Fin h → ℕ) (bits : Fin b → ℕ)
    (ar ai : Fin (2^b) → Fin (2^b) → ℕ) (r zero scale den S D w : ℕ)
    (hz : zero < r) (hs : scale < r) (hd : den < r)
    (hA : ∀ i j, ar i j < r ∧ ai i j < r)
    (hloc : ∀ t i, loc t i < r) (hbits : ∀ i, bits i < r)
    (hnum : ∀ b' i j, ((num b').re i j).natAbs ≤ 5 ∧ ((num b').im i j).natAbs ≤ 5) :
    let d := 2^b
    let M := (10*d)^L
    5 < 2^w → M < 2^w → 2*(M*M) < 2^w → S*(2*(M*M))+1 < 2^w → 2*D ≤ 2^w →
    ∃ (code : List Instruction) (ore oim : Fin d → Fin d → ℕ),
      code.length ≤ L*2*d*d*(2*2^h)+9*d^3*L+26*d*d ∧
        (∀ i j, ore i j < r+code.length ∧ oim i j < r+code.length) ∧
        ∀ u : ℕ → ℤ, u zero = 0 →
          (∀ i j, u (ar i j) = (Section5IntegerMatrix.one d).re i j ∧
            u (ai i j) = (Section5IntegerMatrix.one d).im i j) →
          (u scale).natAbs ≤ S → 0 < u den → (u den).natAbs ≤ D →
          let W := (List.ofFn (fun t : Fin L => num (fun i => decide (u (loc t i)<0)))).foldl
            (fun A B => B.mul A) (Section5IntegerMatrix.one d)
          let k := bitsEquivFin b (fun i => decide (u (bits i) < 0))
          let re := fun i => W.re i k
          let im := fun i => W.im i k
          let rounded (x : ℤ) := if x < 0 then -((u scale)*(-x)/(u den)) else (u scale)*x/(u den)
          safe w u code ∧ (∀ i < r, run u code i = u i) ∧
            ∀ i j, run u code (ore i j) = rounded (re i*re j+im i*im j) ∧
              run u code (oim i j) = rounded (im i*re j-re i*im j) := by
  intro d M hsmall hfit hprod hdiv hD
  obtain ⟨walk,wre,wim,hwalk,haddr,hW⟩ := walk_numerator (by positivity : 0 < d) num loc ar ai
    r zero w hz hA hloc hnum hsmall hfit
  let next := r+walk.length
  have inside {i : ℕ} (hi : i < r) : i < next := hi.trans_le (Nat.le_add_right ..)
  obtain ⟨proj,ore,oim,hproj,hout,hP⟩ := selected_projector wre wim bits next zero scale den M S D w
    (inside hz) (inside hs) (inside hd) (fun i => inside (hbits i)) haddr hprod hdiv hD
  refine ⟨walk++proj,ore,oim,?_,?_,?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add hwalk hproj
  · intro i j
    simpa [List.length_append,next,Nat.add_assoc] using hout i j
  intro u hzero hin hS hden hD0 W k re im rounded
  let v := run u walk
  obtain ⟨hSafe,hkeep,hRead⟩ := hW u hzero hin
  have hv (i : ℕ) (hi : i < r) : v i = u i := hkeep i hi
  have hB (i j : Fin d) : (W.re i j).natAbs ≤ M ∧ (W.im i j).natAbs ≤ M := by
    let F := List.ofFn (fun t : Fin L => num (fun i => decide (u (loc t i)<0)))
    have hh (A : Section5IntegerMatrix d) (h : A ∈ F) :
        ∀ i j, (A.re i j).natAbs ≤ 5 ∧ (A.im i j).natAbs ≤ 5 := by
      obtain ⟨t,rfl⟩ := List.mem_ofFn.mp h
      exact hnum _
    simpa [W,M,F] using walk_coefficient_bound F hh i j
  have hV (i j : Fin d) : (v (wre i j)).natAbs ≤ M ∧ (v (wim i j)).natAbs ≤ M := by
    have H₁ : v (wre i j) = W.re i j := (hRead i j).1
    have H₂ : v (wim i j) = W.im i j := (hRead i j).2
    exact ⟨by rw [H₁]; exact (hB i j).1,by rw [H₂]; exact (hB i j).2⟩
  obtain ⟨hps,hpk,hread⟩ := hP v ((hv _ hz).trans hzero) (by rwa [hv _ hs])
    (by rwa [hv _ hd]) (by rwa [hv _ hd]) hV
  have hKey : bitsEquivFin b (fun i => decide (v (bits i)<0)) = k := by
    dsimp [k]
    apply congrArg (bitsEquivFin b)
    funext j
    rw [hv _ (hbits j)]
  simp only [hKey] at hread
  rw [agg_safe_append,agg_run_append]
  refine ⟨⟨hSafe,hps⟩, fun i hi => (hpk _ (inside hi)).trans (hv _ hi),?_⟩
  intro i j
  have hr (q : Fin d) : v (wre q k) = re q := (hRead q k).1
  have hi (q : Fin d) : v (wim q k) = im q := (hRead q k).2
  exact ⟨by simpa only [hv _ hs,hv _ hd,hr,hi,rounded] using (hread i j).1,
    by simpa only [hv _ hs,hv _ hd,hr,hi,rounded] using (hread i j).2⟩

private theorem sum_schedule (xs : List ℕ) (r init w M A : ℕ)
    (hx : ∀ i ∈ xs, i < r) (hi : init < r) (hfit : A+xs.length*M < 2^w) :
    ∃ (code : List Instruction) (out : ℕ), code.length = xs.length ∧ out < r+xs.length ∧
      ∀ u : ℕ → ℤ, (u init).natAbs ≤ A → (∀ i ∈ xs, (u i).natAbs ≤ M) →
        safe w u code ∧ (∀ i<r, run u code i = u i) ∧
        run u code out = u init+(xs.map u).sum ∧ (run u code out).natAbs ≤ A+xs.length*M := by
  induction xs generalizing r init A with
  | nil =>
    refine ⟨[],init,rfl,by simpa using hi,fun u hu _ => ?_⟩
    exact ⟨trivial,fun _ _ => rfl,by simp [run],by simpa [run] using hu⟩
  | cons i xs ih =>
    have hir := hx i (by simp)
    let step : Instruction := ⟨.add init i,r⟩
    obtain ⟨tail,out,hlen,hout,hsem⟩ := ih (r+1) r (A+M)
      (fun j hj => (hx j (List.mem_cons_of_mem _ hj)).trans_le (Nat.le_succ r))
      (by omega) (by simp [List.length_cons,Nat.succ_mul] at hfit; omega)
    refine ⟨step::tail,out,by simp [hlen],by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hout,?_⟩
    intro u hu hb
    let v := step.step u
    have H (j : ℕ) (hj : j < r) : v j = u j := Function.update_of_ne (Nat.ne_of_lt hj) ..
    have hc : v r = u init+u i := Function.update_self ..
    have hM := hb i (by simp)
    have hval : (v r).natAbs ≤ A+M := by
      rw [hc]
      exact (Int.natAbs_add_le ..).trans (Nat.add_le_add hu hM)
    obtain ⟨hv,hkeep,hr,hB⟩ := hsem v hval (fun j hj => by
      rw [H _ (hx _ (List.mem_cons_of_mem _ hj))]
      exact hb _ (List.mem_cons_of_mem _ hj))
    refine ⟨⟨?_,hv⟩,fun j hj => (hkeep _ (by omega)).trans (H _ hj), ?_,?_⟩
    · change (u init).natAbs+(u i).natAbs < 2^w
      simp only [List.length_cons,Nat.succ_mul] at hfit
      omega
    · change run v tail out = _
      rw [hr,hc,List.map_cons,List.sum_cons,add_assoc]
      have E : xs.map v = xs.map u := List.map_congr_left
        (fun j hj => H _ (hx _ (List.mem_cons_of_mem _ hj)))
      rw [E]
    · change (run v tail out).natAbs ≤ _ 
      simpa [List.length_cons,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hB

private theorem aggregate_entry (xs : List ℕ) (r zero scale offset M S O w : ℕ)
    (hx : ∀ i ∈ xs, i < r) (hz : zero < r) (hs : scale < r) (ho : offset < r)
    (hfit₁ : xs.length*M < 2^w) (hfit₂ : S*(xs.length*M)+O < 2^w) :
    ∃ (code : List Instruction) (out : ℕ), code.length = xs.length+2 ∧ out < r+code.length ∧
      ∀ u : ℕ → ℤ, u zero = 0 → (u scale).natAbs ≤ S → (u offset).natAbs ≤ O →
        (∀ i ∈ xs, (u i).natAbs ≤ M) →
        safe w u code ∧ (∀ i < r, run u code i = u i) ∧
          run u code out = u scale*(xs.map u).sum+u offset ∧
          (run u code out).natAbs ≤ S*(xs.length*M)+O := by
  obtain ⟨sum,result,hsize,hresult,hsem⟩ := sum_schedule xs r zero w M 0 hx hz (by simpa using hfit₁)
  let next := r+xs.length
  let code : List Instruction := [⟨.mul scale result,next⟩,⟨.add next offset,next+1⟩]
  refine ⟨sum++code,next+1,by simp [code,hsize],by simp [code,next,hsize,Nat.add_assoc],?_⟩
  intro u hzero hsO hoO hb
  obtain ⟨hsafe,hkeep,hread,hB⟩ := hsem u (by simp [hzero]) hb
  let v := run u sum
  have E : v result = (xs.map u).sum := by simpa [hzero] using hread
  have H (i : ℕ) (hi : i < r) : v i = u i := hkeep i hi
  have B : (v scale).natAbs*(v result).natAbs ≤ S*(xs.length*M) :=
    Nat.mul_le_mul (by rwa [H _ hs]) (by simpa using hB)
  have ho' : offset < next := ho.trans_le (Nat.le_add_right ..)
  have Hout : run v code (next+1) = v scale*v result+v offset := by
    simp (disch := omega) [run,code,Instruction.step,Operation.eval,Function.update_of_ne]
  have hsc : safe w v code := by
    simp (disch := omega) [safe,code,Instruction.step,Operation.fits,Operation.eval,
      Function.update_of_ne,Int.natAbs_mul]
    have HO : (v offset).natAbs ≤ O := by rwa [H _ ho]
    exact ⟨by omega,by omega⟩
  rw [agg_safe_append,agg_run_append]
  refine ⟨⟨hsafe,hsc⟩,?_,?_,?_⟩
  · intro j hj
    have hj' : j < next := hj.trans_le (Nat.le_add_right ..)
    simp (disch := omega) [run,code,Instruction.step,Function.update_of_ne,H _ hj]
    exact H j hj
  · rw [Hout,E,H _ hs,H _ ho]
  · rw [Hout]
    exact (Int.natAbs_add_le ..).trans (by rw [Int.natAbs_mul,H _ ho]; exact Nat.add_le_add B hoO)

private theorem abs_round_le (s d x : ℤ) :
    (if x < 0 then -(s*(-x)/d) else s*x/d).natAbs ≤ s.natAbs*x.natAbs := by
  split
  · rw [Int.natAbs_neg]
    exact (Int.natAbs_ediv_le_natAbs _ _).trans_eq (by rw [Int.natAbs_mul,Int.natAbs_neg])
  · exact (Int.natAbs_ediv_le_natAbs _ _).trans_eq (Int.natAbs_mul _ _)

private noncomputable def sampleEntry (b L h : ℕ) {m : ℕ}
    (num : Qubits h → Section5IntegerMatrix (2^b)) (loc : Fin m → Fin L → Fin h → ℕ)
    (bits : Fin m → Fin b → ℕ) (u : ℕ → ℤ) (scale den : ℕ) (t : Fin m) (imag : Bool) (x y : Fin (2^b)) : ℤ :=
  let W := (List.ofFn (fun j : Fin L => num (fun i => decide (u (loc t j i)<0)))).foldl
    (fun A B => B.mul A) (Section5IntegerMatrix.one (2^b))
  let k := bitsEquivFin b (fun i => decide (u (bits t i)<0))
  let real i := W.re i k
  let im i := W.im i k
  let x := if imag then im x*real y-real x*im y else real x*real y+im x*im y
  if x < 0 then -(u scale*(-x)/u den) else u scale*x/u den

private theorem abs_sample_entry (b L h : ℕ) {m : ℕ}
    (num : Qubits h → Section5IntegerMatrix (2^b)) (loc : Fin m → Fin L → Fin h → ℕ)
    (bits : Fin m → Fin b → ℕ) (u : ℕ → ℤ) (scale den S : ℕ) (t : Fin m) (imag : Bool) (x y : Fin (2^b))
    (hnum : ∀ b' i j, ((num b').re i j).natAbs ≤ 5 ∧ ((num b').im i j).natAbs ≤ 5)
    (hscale : (u scale).natAbs ≤ S) :
    (sampleEntry b L h num loc bits u scale den t imag x y).natAbs ≤
      S*(2*(((10*2^b)^L)*((10*2^b)^L))) := by
  let l := List.ofFn (fun j : Fin L => num (fun i => decide (u (loc t j i)<0)))
  let W := l.foldl (fun Q R => R.mul Q) (Section5IntegerMatrix.one (2^b))
  let k := bitsEquivFin b (fun i => decide (u (bits t i)<0))
  have hl (A : Section5IntegerMatrix (2^b)) (ha : A ∈ l) :
      ∀ i j, (A.re i j).natAbs ≤ 5 ∧ (A.im i j).natAbs ≤ 5 := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact hnum _
  have B (i : Fin (2^b)) := walk_coefficient_bound l hl i k
  dsimp only [sampleEntry]
  apply (abs_round_le ..).trans
  apply Nat.mul_le_mul hscale
  change (if imag then W.im x k*W.re y k-W.re x k*W.im y k
    else W.re x k*W.re y k+W.im x k*W.im y k).natAbs ≤ _
  have H (a c b' d : ℤ)
      (ha : a.natAbs ≤ (10*2^b)^L) (hc : c.natAbs ≤ (10*2^b)^L)
      (hb : b'.natAbs ≤ (10*2^b)^L) (hd : d.natAbs ≤ (10*2^b)^L) :
      (a*c+b'*d).natAbs ≤ 2*(((10*2^b)^L)*((10*2^b)^L)) := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul ha hc) (Nat.mul_le_mul hb hd)
  have CX : (W.re x k).natAbs ≤ (10*2^b)^L ∧ (W.im x k).natAbs ≤ (10*2^b)^L := by
    simpa [l,W] using B x
  have CY : (W.re y k).natAbs ≤ (10*2^b)^L ∧ (W.im y k).natAbs ≤ (10*2^b)^L := by
    simpa [l,W] using B y
  cases imag
  · exact H _ _ _ _ CX.1 CY.1 CX.2 CY.2
  · change (W.im x k*W.re y k-W.re x k*W.im y k).natAbs ≤ _
    rw [sub_eq_add_neg, ← neg_mul]
    exact H _ _ _ _ CX.2 CY.1 (by simpa using CX.1) CY.2

private theorem batch_matrix_trace (b L h m : ℕ) (num : Qubits h → Section5IntegerMatrix (2^b))
    (loc : Fin m → Fin L → Fin h → ℕ) (bits : Fin m → Fin b → ℕ)
    (ar ai : Fin (2^b) → Fin (2^b) → ℕ)
    (r zero scale den mult offset S D C O w : ℕ)
    (hz : zero < r) (hs : scale < r) (hd : den < r) (hc : mult < r) (ho : offset < r)
    (hA : ∀ i j, ar i j < r ∧ ai i j < r)
    (hloc : ∀ t j i, loc t j i < r) (hbits : ∀ t i, bits t i < r)
    (hnum : ∀ b' i j, ((num b').re i j).natAbs ≤ 5 ∧ ((num b').im i j).natAbs ≤ 5) :
    let d := 2^b
    let M := (10*d)^L
    let G := S*(2*(M*M))
    5 < 2^w → M < 2^w → 2*(M*M) < 2^w → G+1 < 2^w → 2*D ≤ 2^w →
    m*G < 2^w → C*(m*G)+O < 2^w →
    ∃ (code : List Instruction) (ore oim : Fin d → Fin d → ℕ),
      code.length ≤ m*(L*2*d*d*(2*2^h)+9*d^3*L+26*d*d)+2*d*d*(m+2) ∧
        (∀ i j, ore i j < r+code.length ∧ oim i j < r+code.length) ∧
        ∀ u : ℕ → ℤ, u zero = 0 →
          (∀ i j, u (ar i j) = (Section5IntegerMatrix.one d).re i j ∧
            u (ai i j) = (Section5IntegerMatrix.one d).im i j) →
          (u scale).natAbs ≤ S → 0 < u den → (u den).natAbs ≤ D →
          (u mult).natAbs ≤ C → (u offset).natAbs ≤ O →
          let R (t : Fin m) (imag : Bool) (x y : Fin d) :=
            sampleEntry b L h num loc bits u scale den t imag x y
          safe w u code ∧ (∀ i < r, run u code i = u i) ∧
          ∀ i j, run u code (ore i j) = u mult*(∑ t, R t false i j) + (if i=j then u offset else 0) ∧
            run u code (oim i j) = u mult*(∑ t, R t true i j) := by
  classical
  intro d M G hsmall hfit hprod hdiv hD hsum hagg
  let n₁ := L*2*d*d*(2*2^h)+9*d^3*L+26*d*d
  let projTasks := (Finset.univ : Finset (Fin m)).toList
  let Valid (u : ℕ → ℤ) :=
    u zero = 0 ∧
    (∀ i j, u (ar i j) = (Section5IntegerMatrix.one d).re i j ∧ u (ai i j) = (Section5IntegerMatrix.one d).im i j) ∧
    (u scale).natAbs ≤ S ∧ 0 < u den ∧ (u den).natAbs ≤ D
  let projVal (t : Fin m) (u : ℕ → ℤ) (k : Bool × Fin d × Fin d) :=
    sampleEntry b L h num loc bits u scale den t k.1 k.2.1 k.2.2
  have depends (u v : ℕ → ℤ) (H : ∀ i < r, v i=u i) (t : Fin m) : projVal t v = projVal t u := by
    funext j
    have H₁ (x : Fin L) : (fun i => decide (v (loc t x i)<0)) = (fun i => decide (u (loc t x i)<0)) := by
      funext i; rw [H _ (hloc _ _ _)]
    have H₂ : (fun i => decide (v (bits t i)<0)) = (fun i => decide (u (bits t i)<0)) := by
      funext i; rw [H _ (hbits _ _)]
    simp only [projVal,sampleEntry,H₁,H₂,H _ hs,H _ hd]
  obtain ⟨samples,sampOut,sampLen,sampAddr,samp⟩ :=
    compose_traces projTasks r w (fun _ => n₁) Valid projVal
      (by intro u v H hh; simpa [Valid,H _ hz,H _ hs,H _ hd,H _ (hA _ _).1,H _ (hA _ _).2] using hh)
      (fun t u v H => depends u v H t)
      (by
        intro t _ sr H
        have below (i : ℕ) (hi : i < r) : i < sr := hi.trans_le H
        obtain ⟨code,pre,pim,hc,hfit,hsf⟩ := walk_projector b L h num (loc t) (bits t) ar ai
          sr zero scale den S D w (below _ hz) (below _ hs) (below _ hd)
          (fun i j => ⟨below _ (hA i j).1,below _ (hA i j).2⟩)
          (fun j i => below _ (hloc t j i)) (fun i => below _ (hbits t i)) hnum hsmall hfit hprod hdiv hD
        let O (a : Bool × Fin d × Fin d) := if a.1 then pim a.2.1 a.2.2 else pre a.2.1 a.2.2
        refine ⟨code,O,hc,?_,?_⟩
        · rintro ⟨isIm,i,j⟩
          cases isIm
          · exact (hfit i j).1
          · exact (hfit i j).2
        · intro u hu
          obtain ⟨h0,hA,hS,hD,hDen⟩ := hu
          obtain ⟨hs,hp,hout⟩ := hsf u h0 hA hS hD hDen
          refine ⟨hs,hp,?_⟩
          rintro ⟨isIm,i,j⟩
          cases isIm
          · exact (hout i j).1
          · exact (hout i j).2)
  let next := r+samples.length
  let offsets (i : Bool × Fin d × Fin d) : ℕ :=
    if ¬ i.1 ∧ i.2.1=i.2.2 then offset else zero
  have ho' (i : Bool × Fin d × Fin d) : offsets i < next := by
    dsimp [offsets]
    split <;> exact Nat.lt_of_lt_of_le (by assumption) (Nat.le_add_right ..)
  let cells := (Finset.univ : Finset (Bool × Fin d × Fin d)).toList
  let src (i : Bool × Fin d × Fin d) := List.ofFn (fun t : Fin m => sampOut t i)
  have hsrc (i : Bool × Fin d × Fin d) (j : ℕ) (hj : j ∈ src i) : j < next := by
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hj
    exact sampAddr t (by simp [projTasks]) i
  let V (v : ℕ → ℤ) :=
    v zero = 0 ∧ (v mult).natAbs ≤ C ∧ (v offset).natAbs ≤ O ∧
      ∀ i t, (v (sampOut t i)).natAbs ≤ G
  let aggregate (i : Bool × Fin d × Fin d) (v : ℕ → ℤ) (_ : Unit) :=
    v mult * ((src i).map v).sum+v (offsets i)
  have z' : zero < next := hz.trans_le (Nat.le_add_right ..)
  have c' : mult < next := hc.trans_le (Nat.le_add_right ..)
  have o' : offset < next := ho.trans_le (Nat.le_add_right ..)
  obtain ⟨sum,outputs,hlen,ha,hout⟩ := compose_traces (β := Unit) cells next w (fun _ => m+2) V aggregate
    (by intro u v H hu; simpa [V,H _ z',H _ c',H _ o',H _ (sampAddr _ (by simp [projTasks]) _)] using hu)
    (by
      intro i u v H
      funext j
      have E : (src i).map v = (src i).map u :=
        List.map_congr_left (fun j hj => H _ (hsrc _ _ hj))
      simp only [aggregate,E,H _ c',H _ (ho' i)])
    (by
      intro i _ top htop
      have below (j : ℕ) (hj : j < next) : j < top := hj.trans_le htop
      obtain ⟨code,out,hlen,hout,proof⟩ := aggregate_entry (src i) top zero mult (offsets i) G C O w
        (fun j hj => below _ (hsrc _ _ hj)) (below _ z') (below _ c') (below _ (ho' i))
        (by simpa [src] using hsum) (by simpa [src] using hagg)
      refine ⟨code,fun _ => out,by simpa [src] using hlen.le,fun _ => hout,?_⟩
      intro u hv
      have Hoff : (u (offsets i)).natAbs ≤ O := by
        dsimp [offsets]
        split
        · exact hv.2.2.1
        · simp [hv.1]
      obtain ⟨hs,hp,he,_⟩ := proof u hv.1 hv.2.1 Hoff (fun j hj => by
        obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hj
        exact hv.2.2.2 i t)
      exact ⟨hs,hp,fun _ => he⟩)
  have hsize₁ : samples.length ≤ m*n₁ := by simpa [projTasks] using sampLen
  have hsize₂ : sum.length ≤ 2*d*d*(m+2) := by
    simpa [cells,Fintype.card_prod,Nat.mul_assoc] using hlen
  refine ⟨samples++sum,fun i j => outputs (false,i,j) (),fun i j => outputs (true,i,j) (),?_,?_,?_⟩
  · rw [List.length_append]; exact Nat.add_le_add hsize₁ hsize₂
  · intro i j
    simpa [next,List.length_append,Nat.add_assoc] using
      And.intro (ha (false,i,j) (by simp [cells]) ()) (ha (true,i,j) (by simp [cells]) ())
  intro u hz0 hinit hs0 hd0 hD0 hc0 ho0 R
  let v := run u samples
  obtain ⟨hs,hkeep,hread⟩ := samp u ⟨hz0,hinit,hs0,hd0,hD0⟩
  have hv (i : ℕ) (hi : i < r) : v i = u i := hkeep i hi
  have hvG : V v := by
    refine ⟨(hv _ hz).trans hz0,by rwa [hv _ hc],by rwa [hv _ ho],?_⟩
    rintro ⟨im,i,j⟩ t
    have H : v (sampOut t (im,i,j)) = sampleEntry b L h num loc bits u scale den t im i j :=
      hread t (by simp [projTasks]) _
    rw [H]
    exact abs_sample_entry b L h num loc bits u scale den S t im i j hnum hs0
  obtain ⟨hsum,hpres,hend⟩ := hout v hvG
  rw [agg_safe_append,agg_run_append]
  refine ⟨⟨hs,hsum⟩,fun i hi => (hpres _ (hi.trans_le (Nat.le_add_right ..))).trans (hv _ hi),?_⟩
  intro i j
  have E (im : Bool) : ((src (im,i,j)).map v).sum = ∑ t, R t im i j := by
    rw [show (src (im,i,j)).map v = List.ofFn (fun t => R t im i j) by
      change (List.ofFn (fun t : Fin m => sampOut t (im,i,j))).map v = _
      rw [List.map_ofFn]
      congr
      funext t
      exact hread t (by simp [projTasks]) _]
    rw [List.sum_ofFn]
  have atEnd (im : Bool) :
      run v sum (outputs (im,i,j) ()) = u mult*(∑ t,R t im i j) + v (offsets (im,i,j)) := by
    have H := hend (im,i,j) (by simp [cells]) ()
    simpa only [aggregate,hv _ hc,E] using H
  refine ⟨?_,?_⟩
  · rw [atEnd false]
    by_cases H : i=j <;> simp [offsets,H,hv _ ho,hv _ hz,hz0]
  · rw [atEnd true]
    simp [offsets,hv _ hz,hz0]

open QAlgorithms HKOT23.FiniteDecoder

private theorem bounded_power {d : ℕ} (T : Section5IntegerMatrix d) (B v : ℕ)
    (hT : ∀ i j, (T.re i j).natAbs ≤ B ∧ (T.im i j).natAbs ≤ B) :
    ∀ i j, ((T.power v).re i j).natAbs ≤ (2*d*B)^v ∧
      ((T.power v).im i j).natAbs ≤ (2*d*B)^v := by
  induction v with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [Section5IntegerMatrix.power,Section5IntegerMatrix.one,Matrix.one_apply,h]
  | succ v ih =>
    intro i j
    have H := product_bound (T.power v) T ((2*d*B)^v) B ih hT i j
    rwa [show 2*d*((2*d*B)^v*B) = (2*d*B)^(v+1) by rw [pow_succ]; ring] at H


private theorem abs_sum_natAbs {ι : Type*} [Fintype ι] (f : ι → ℤ) (M : ℕ)
    (h : ∀ i, (f i).natAbs ≤ M) :
    (∑ i, f i).natAbs ≤ Fintype.card ι * M := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs]
  calc
    _ ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, (M : ℤ) := Finset.sum_le_sum (fun i _ => by rw [← Int.natCast_natAbs]; exact_mod_cast h i)
    _ = _ := by simp

theorem solution (b L h m : ℕ) (num : Qubits h → Section5IntegerMatrix (2^b))
    (loc : Fin m → Fin L → Fin h → ℕ) (bits : Fin m → Fin b → ℕ)
    (ar ai : Fin (2^b) → Fin (2^b) → ℕ)
    (r zero scale den mult offset S D C O w v : ℕ)
    (hz : zero < r) (hs : scale < r) (hd : den < r) (hc : mult < r) (ho : offset < r)
    (hA : ∀ i j, ar i j < r ∧ ai i j < r)
    (hloc : ∀ t j i, loc t j i < r) (hbits : ∀ t i, bits t i < r)
    (hnum : ∀ b' i j, ((num b').re i j).natAbs ≤ 5 ∧ ((num b').im i j).natAbs ≤ 5) :
    let d := 2^b
    let M := (10*d)^L
    let G := S*(2*(M*M))
    let B := C*(m*G)+O
    let P := (2*d*B)^v
    0 < B → 5 < 2^w → M < 2^w → 2*(M*M) < 2^w → G+1 < 2^w → 2*D ≤ 2^w →
    m*G < 2^w → B < 2^w → P < 2^w → 2*((2*d)*(P*P)) < 2^w →
    ∃ (code : List Instruction) (ore oim : Fin d → ℕ),
      code.length ≤ m*(L*2*d*d*(2*2^h)+9*d^3*L+26*d*d)+2*d*d*(m+2) +
        (9*d^3*v + d*(4*d) + (2*d+3)*d) ∧
        (∀ i, ore i < r+code.length ∧ oim i < r+code.length) ∧
        ∀ u : ℕ → ℤ, u zero = 0 →
          (∀ i j, u (ar i j) = (Section5IntegerMatrix.one d).re i j ∧
            u (ai i j) = (Section5IntegerMatrix.one d).im i j) →
          (u scale).natAbs ≤ S → 0 < u den → (u den).natAbs ≤ D →
          (u mult).natAbs ≤ C → (u offset).natAbs ≤ O →
          let R (t : Fin m) (imag : Bool) (x y : Fin d) :=
            let W := (List.ofFn (fun j : Fin L => num (fun i => decide (u (loc t j i)<0)))).foldl
              (fun A B => B.mul A) (Section5IntegerMatrix.one (2^b))
            let k := bitsEquivFin b (fun i => decide (u (bits t i)<0))
            let a := if imag then W.im x k*W.re y k-W.re x k*W.im y k
              else W.re x k*W.re y k+W.im x k*W.im y k
            if a < 0 then -(u scale*(-a)/u den) else u scale*a/u den
          let T : Section5IntegerMatrix d :=
            ⟨fun i j => u mult*(∑ t, R t false i j) + (if i=j then u offset else 0),
              fun i j => u mult*(∑ t, R t true i j)⟩
          let Y := T.power v
          safe w u code ∧ (∀ i < r, run u code i = u i) ∧
          ∃ j : Fin d, (∀ k, Y.columnScore k ≤ Y.columnScore j) ∧
            ∀ i, (run u code (ore i) = Y.re i j ∧ run u code (oim i) = Y.im i j) ∧
              (Y.re i j).natAbs ≤ P ∧ (Y.im i j).natAbs ≤ P := by
  intro d M G B P hB h5 hM hProd hG hD hsum hagg hP hscore
  have hdpos : 0 < d := by dsimp [d]; positivity
  obtain ⟨bc,br,bi,hbl,hbr,hbc⟩ := batch_matrix_trace b L h m num loc bits ar ai r zero scale den mult offset
    S D C O w hz hs hd hc ho hA hloc hbits hnum h5 hM hProd hG hD hsum hagg
  let next := r+bc.length
  have lift (i : ℕ) (hi : i < r) : i < next := hi.trans_le (Nat.le_add_right ..)
  obtain ⟨pc,ore,oim,hpl,hout,hpc⟩ :=
    HKOT23.FiniteDecoder.power_and_max_score_arithmetic_trace hdpos br bi ar ai next zero B w v
      (lift _ hz) hbr (fun i j => ⟨lift _ (hA i j).1,lift _ (hA i j).2⟩) hB hP hscore
  refine ⟨bc++pc,ore,oim,?_,?_,?_⟩
  · rw [List.length_append]; exact Nat.add_le_add hbl hpl
  · intro i
    simpa [next,List.length_append,Nat.add_assoc] using hout i
  intro u hzero hId hS hden hD' hC hO R T Y
  obtain ⟨hbs,hkeep,hread⟩ := hbc u hzero hId hS hden hD' hC hO
  let z := run u bc
  change ∀ i j, z (br i j) = T.re i j ∧ z (bi i j) = T.im i j at hread
  have hRb (t : Fin m) (im : Bool) (i j : Fin d) : (R t im i j).natAbs ≤ G :=
    abs_sample_entry b L h num loc bits u scale den S t im i j hnum hS
  have hBound (i j : Fin d) : (z (br i j)).natAbs ≤ B ∧ (z (bi i j)).natAbs ≤ B := by
    rw [(hread i j).1,(hread i j).2]
    have H (im : Bool) : (∑ t, R t im i j).natAbs ≤ m*G := by
      simpa using abs_sum_natAbs (fun t => R t im i j) G (fun t => hRb t im i j)
    have hprod (im : Bool) : (u mult * ∑ t, R t im i j).natAbs ≤ C*(m*G) := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul hC (H im)
    have Hoff : (if i=j then u offset else 0).natAbs ≤ O := by split <;> simp_all
    refine ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add (hprod false) Hoff),?_⟩
    exact (hprod true).trans (Nat.le_add_right ..)
  have hId' (i j : Fin d) : z (ar i j) = (Section5IntegerMatrix.one d).re i j ∧
      z (ai i j) = (Section5IntegerMatrix.one d).im i j :=
    ⟨(hkeep _ (hA i j).1).trans (hId i j).1,(hkeep _ (hA i j).2).trans (hId i j).2⟩
  obtain ⟨hps,hkeep',j,hmax,heq⟩ := hpc z ((hkeep _ hz).trans hzero) hId' hBound
  let Z : Section5IntegerMatrix d := ⟨fun i j => z (br i j),fun i j => z (bi i j)⟩
  have he : Z = T := by
    exact same_integer_matrix _ _ (by ext i j; exact (hread i j).1) (by ext i j; exact (hread i j).2)
  change (∀ k, (Z.power v).columnScore k ≤ (Z.power v).columnScore j) at hmax
  change (∀ i, run z pc (ore i) = (Z.power v).re i j ∧ run z pc (oim i) = (Z.power v).im i j) at heq
  rw [he] at hmax heq
  rw [agg_safe_append, agg_run_append]
  have hTb (i j : Fin d) : (T.re i j).natAbs ≤ B ∧ (T.im i j).natAbs ≤ B := by
    simpa only [← (hread i j).1,← (hread i j).2] using hBound i j
  exact ⟨⟨hbs,hps⟩,fun i hi => (hkeep' i (lift _ hi)).trans (hkeep i hi),j,hmax,
    fun i => ⟨heq i,bounded_power T B v hTb i j⟩⟩
