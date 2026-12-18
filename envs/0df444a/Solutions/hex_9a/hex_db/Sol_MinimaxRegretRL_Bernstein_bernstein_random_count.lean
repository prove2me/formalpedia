-- Prove2me | solution 1 for MinimaxRegretRL.Bernstein.bernstein_random_count
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T00:08:35.040693+00:00
-- url     : https://prove2.me/submissions/92009213-d513-4d24-8549-bc360eff576b

import Mathlib
import Definitions.hex_f6.hex_7b.Def_MinimaxRegretRL_Bernstein_Process

open scoped Classical
open MinimaxRegretRL.Bernstein Finset Real MeasureTheory ProbabilityTheory
open MinimaxRegretRL.Hoeffding (MDP Outcomes)
noncomputable section
namespace Sequential
set_option maxHeartbeats 1500000
variable {S A : Type*} [Fintype S] [Nonempty S]
variable {K H : ℕ}

lemma quadratic (z r : ℝ) (hz : |z| ≤ 3*r) (hr : r < 1) :
    exp z ≤ 1 + z + z^2 / (2*(1-r)) := by
  have hr0 : 0 ≤ r := by linarith [abs_nonneg z]
  have h : HasSum (fun n : ℕ => z^(n+2) / ((n+2).factorial:ℝ)) (exp z - (1+z)) := by
    apply (hasSum_nat_add_iff (f:=fun n : ℕ => z^n / (n.factorial:ℝ)) 2).mpr
    rw [show ∑ i ∈ range 2, z^i / (i.factorial:ℝ) = 1+z by norm_num [sum_range_succ],
        sub_add_cancel,Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have b : HasSum (fun n : ℕ => z^2/2 * r^n) (z^2 / (2*(1-r))) := by
    rw [div_mul_eq_div_div,div_eq_mul_inv _ (1-r)]
    exact (hasSum_geometric_of_lt_one hr0 hr).mul_left _
  rw [add_comm (1+z),← sub_le_iff_le_add]
  apply hasSum_le _ h b
  intro i
  have hf : (2:ℝ)*3^i ≤ ((i+2).factorial:ℝ) := by
    induction i with
    | zero => norm_num [Nat.factorial]
    | succ i ih =>
      rw [show i+1+2 = (i+2)+1 by omega, Nat.factorial_succ, Nat.cast_mul, pow_succ,
        ← mul_assoc,mul_comm (((i+2+1:ℕ):ℝ))]
      exact mul_le_mul ih (by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) i)]) (by norm_num) (by positivity)
  calc
    _ ≤ |z|^(i+2) / ((i+2).factorial:ℝ) := by
      rw [← abs_pow]
      exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ ((3*r)^i * z^2) / (2*3^i) := by
      rw [pow_add,sq_abs]
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz _) (sq_nonneg _))
        (by positivity) hf
    _ = _ := by rw [mul_pow];field_simp

lemma centered (p f : S → ℝ) (hm : ∑ y, p y = 1) :
    (∑ y, p y * (f y - finiteExp p f)^2) = finiteVar p f := by
  simp only [finiteVar,sub_sq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  simp_rw [show ∀ y, p y * (2 * f y * finiteExp p f) = p y * f y * (2 * finiteExp p f) by intro y; ring]
  rw [← sum_mul, ← sum_mul,hm]
  unfold finiteExp
  ring

lemma mgf (p f : S → ℝ) (hp : ∀ y, 0 ≤ p y) (hm : ∑ y, p y = 1)
    (u r c : ℝ) (hr : r < 1) (hf : ∀ y, |u*(f y - finiteExp p f)| ≤ 3*r)
    (hc : u^2 / (2*(1-r)) * finiteVar p f ≤ c) :
    ∑ y, p y * exp (u*(f y - finiteExp p f) - c) ≤ 1 := by
  simp only [exp_sub,← mul_div_assoc,← sum_div]
  rw [div_le_iff₀ (exp_pos _),one_mul]
  let m := finiteExp p f
  let d := u^2 / (2*(1-r))
  calc
    _ ≤ ∑ y, (p y + u * (p y * f y - p y * m) + d * (p y * (f y - m)^2)) := by
      apply sum_le_sum
      intro y _
      refine (mul_le_mul_of_nonneg_left (quadratic _ r (hf y) hr) (hp y)).trans_eq ?_
      unfold d m
      ring
    _ = 1 + u * (m - 1*m) + d * finiteVar p f := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,← sum_mul,hm,
        centered p f hm]
      rfl
    _ ≤ _ := by linarith [Real.add_one_le_exp c,show d * finiteVar p f ≤ c from hc]

lemma parameter (n v B L : ℝ) (hn : 0 < n) (hv : 0 ≤ v) (hB : 0 < B) (hl : 0 < L) :
    ∃ t c : ℝ, 0 < t ∧ t*B/3 < 1 ∧ t^2 / (2*(1-t*B/3)) * v ≤ c ∧
      L ≤ t * (√(2*n*v*L) + 2*B*L/3) - n*c := by
  let s := √(2*n*v*L)
  have hs : 0 ≤ s := sqrt_nonneg _
  have sqs : s^2 = 2*n*v*L := sq_sqrt (by positivity)
  let t := 2*L / (s+4*B*L/3)
  have ht : 0 < t := by unfold t; positivity
  have id : t*(s+4*B*L/3) = 2*L := div_mul_cancel₀ _ (by positivity)
  have hr : t*B/3 < 1 := by
    apply lt_of_mul_lt_mul_right _ hl.le
    nlinarith [mul_nonneg ht.le hs]
  refine ⟨t,t*s/(2*n),ht,hr,?_,?_⟩
  · have key : t*n*v ≤ s*(1-t*B/3) := by
      apply le_of_mul_le_mul_right _ (show 0 < 2*L by positivity)
      linarith only [congrArg (fun z : ℝ => t*z) sqs,congrArg (fun z : ℝ => s*z) id,
        show 0 ≤ t*s*B*L by positivity]
    have h : 0 < 1-t*B/3 := by linarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left key ht.le]
  · change L ≤ t * (s + _) - _
    rw [show n*(t*s/(2*n)) = t*s/2 by field_simp]
    linarith only [id]

lemma protect (p f : S → ℝ) (hp : ∀ y, 0 ≤ p y) (hm : ∑ y, p y = 1)
    (B L n : ℝ) (hB : 0 < B) (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) B)
    (hL : 0 < L) (hn : 0 < n) :
    ∃ g : Bool → S → ℝ, (∀ b, ∑ y, p y * exp (g b y) ≤ 1) ∧
      ∀ w : S → ℝ, (∑ y, w y) = n →
        √(2*n*finiteVar p f*L) + 2*B*L/3 < |(∑ y, w y*f y) - n*finiteExp p f| →
        ∃ b, L ≤ ∑ y, w y*g b y := by
  have hv : 0 ≤ finiteVar p f := by
    rw [← centered p f hm]
    exact sum_nonneg fun y _ => mul_nonneg (hp _) (sq_nonneg _)
  obtain ⟨t,c,ht,hr,hc,key⟩ := parameter n _ B L hn hv hB hL
  let m := finiteExp p f
  have h₀ : 0 ≤ finiteExp p f := sum_nonneg fun y _ => mul_nonneg (hp y) (hf y).1
  have h₁ : finiteExp p f ≤ B := calc
    _ ≤ ∑ y, p y * B := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf y).2 (hp y)
    _ = B := by rw [← sum_mul,hm,one_mul]
  let u : Bool → ℝ := fun b => if b then t else -t
  refine ⟨fun b y => u b * (f y - m) - c,?_,?_⟩
  · intro b
    apply mgf p f hp hm (u b) _ _ hr
    · intro y
      rw [abs_mul,show |u b| = t by cases b <;> simp [u,abs_of_pos ht],show 3*(t*B/3) = t*B by ring]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [(hf y).1], by linarith [(hf y).2]⟩) ht.le
    · cases b <;> simpa [u] using hc
  intro w hw he
  let D := (∑ y, w y*f y) - n*m
  obtain ⟨b,hb⟩ : ∃ b, u b * D = t * |D| := by
    by_cases h : 0 ≤ D
    · exact ⟨true,by simp [u,abs_of_nonneg h]⟩
    · exact ⟨false,by simp [u,abs_of_neg (lt_of_not_ge h)]⟩
  refine ⟨b,key.trans ?_⟩
  simp_rw [show ∀ y, w y * (u b * (f y - m) - c) =
    u b * (w y * f y - w y * m) - w y*c by intro y;ring]
  rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,← sum_mul,← sum_mul, hw,hb]
  exact sub_le_sub (mul_le_mul_of_nonneg_left he.le ht.le) le_rfl
def swapAt (i : Fin K) : S × (Fin K → S) ≃ S × (Fin K → S) :=
  Function.Involutive.toPerm (fun z => (z.2 i,Function.update z.2 i z.1))
    (by rintro ⟨w,z⟩;simp)

lemma tree (p : (Fin K → S) → Fin K → ℝ) (hp : ∀ x i, 0 ≤ p x i)
    (past : ∀ x i j, j < i → ∀ y, p (Function.update x i y) j = p x j)
    (row : ∀ x i, ∑ y, p (Function.update x i y) i ≤ 1) :
    ∑ x, ∏ i, p x i ≤ 1 := by
  have hs : (0:ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  let d := (Fintype.card S : ℝ)
  have aux (s : Finset (Fin K)) : d^s.card * (∑ x, ∏ i ∈ s, p x i) ≤ d^K := by
    induction s using Finset.strongInductionOn
    · rename_i s ih
      by_cases he : s.Nonempty
      · let i := s.max' he
        let t := s.erase i
        have hi : i ∈ s := max'_mem _ _
        have a := ih t (erase_ssubset hi)
        have b : d * (∑ x, ∏ j ∈ s, p x j) ≤ ∑ x, ∏ j ∈ t, p x j := by
          let F := fun z : S × (Fin K → S) => ∏ j ∈ s, p z.2 j
          calc
            _ = ∑ z, F z := by
              rw [Fintype.sum_prod_type]
              simp [F,d]
            _ = ∑ z, F (swapAt i z) := ((swapAt i).sum_comp F).symm
            _ ≤ _ := by
              rw [Fintype.sum_prod_type,sum_comm]
              apply sum_le_sum
              intro x _
              have e (y : S) : F (swapAt i (y,x)) =
                  p (Function.update x i y) i * ∏ j ∈ t, p x j := by
                change (∏ j ∈ s, p (Function.update x i y) j) = _
                rw [← mul_prod_erase _ _ hi]
                congr 1
                apply prod_congr rfl
                intro j hj
                exact past x i j (lt_of_le_of_ne (le_max' s j (mem_erase.mp hj).2)
                  (mem_erase.mp hj).1) y
              simp_rw [e,← sum_mul]
              exact mul_le_of_le_one_left (prod_nonneg fun _ _ => hp x _) (row x i)
        rw [← card_erase_add_one hi,pow_succ,mul_assoc]
        exact (mul_le_mul_of_nonneg_left b (by unfold d;positivity)).trans a
      · simp [not_nonempty_iff_eq_empty.mp he,d,Fintype.card_fun]
  have h := aux univ
  rw [card_univ,Fintype.card_fin] at h
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact h) (pow_pos hs K)
variable [Fintype A] [Nonempty A] (M : MDP S A) (δ : ℝ)
    (sel : (A → ℝ) → A) (init : InitialRule S H)
    (x : S) (a : A)

lemma before (ω : Outcomes S K H) (i j : Fin K) (v : Fin H → S) (hij : j ≤ i)
    (h : Fin (H+1)) (h0 : j = i → h.val = 0) :
    stateAt init (Function.update ω i v) j h = stateAt init ω j h := by
  unfold stateAt
  split
  · congr 1
    apply List.ext_getElem
    · simp
    intro k h₁ h₂
    simp only [List.getElem_take,List.getElem_ofFn]
    rw [Function.update_of_ne]
    intro he
    simp only [List.length_take,List.length_ofFn] at h₁
    have := congrArg Fin.val he
    simp only at this
    omega
  · rw [Function.update_of_ne (show j ≠ i from fun e => by have := h0 e; contradiction)]

lemma pre (ω : Outcomes S K H) (i : Fin K) (v : Fin H → S) (j : ℕ) (hj : j ≤ i.val) :
    runState M δ K H sel init (Function.update ω i v) j = runState M δ K H sel init ω j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjk : j < K := by omega
    have lt : (⟨j,hjk⟩ : Fin K) < i := hj
    rw [runState,runState,ih (by omega),dif_pos hjk,dif_pos hjk]
    have e (h : Fin (H+1)) := before init ω i ⟨j,hjk⟩ v lt.le h (fun he => (lt.ne he).elim)
    simp only [advance,e,Function.update_of_ne lt.ne]

def factor (N : ℕ) (g : S → ℝ) (ω : Outcomes S K H) (i : Fin K) (j : Fin H) :=
  let b := stateAt init ω i j.castSucc
  let c := policyAt M δ K H sel init ω i b j
  M.P b c (ω i j) * exp (if countSA (runState M δ K H sel init ω i.val) x a < N ∧
    b = x ∧ c = a then g (ω i j) else 0)

lemma norm (N : ℕ) (g : S → ℝ) (hg : ∑ y, M.P x a y * exp (g y) ≤ 1) :
    ∑ ω : Outcomes S K H, ∏ i, ∏ j, factor M δ sel init x a N g ω i j ≤ 1 := by
  apply tree (fun ω i => ∏ j, factor M δ sel init x a N g ω i j)
  · intro ω i; apply prod_nonneg; intro j _
    exact mul_nonneg ((M.kernel _ _).1 _) (exp_pos _).le
  · intro ω i j hj v
    have e (h : Fin (H+1)) := before init ω i j v hj.le h (fun he => (hj.ne he).elim)
    simp only [factor,policyAt,e,pre M δ sel init ω i v j.val hj.le,Function.update_of_ne hj.ne]
    rfl
  intro ω i
  apply tree (fun v j => factor M δ sel init x a N g (Function.update ω i v) i j)
  · intro v j; exact mul_nonneg ((M.kernel _ _).1 _) (exp_pos _).le
  all_goals
    have e (v : Fin H → S) (j : Fin H) (y : S) (k : Fin H) (hk : k ≤ j) :
        stateAt init (Function.update ω i (Function.update v j y)) i k.castSucc =
        stateAt init (Function.update ω i v) i k.castSucc := by
      by_cases z : k.val = 0
      · rw [before init ω i i _ le_rfl _ (fun _ => z),before init ω i i _ le_rfl _ (fun _ => z)]
      simp only [stateAt,Fin.val_castSucc,dif_neg z,Function.update_self]
      rw [Function.update_of_ne (by intro he;have := congrArg Fin.val he;simp only at this;omega)]
  · intro v j k hk y
    simp only [factor,policyAt,e v j y k hk.le,pre M δ sel init ω i _ i.val le_rfl,
      Function.update_self, Function.update_of_ne hk.ne]
  · intro v j
    simp only [factor,policyAt,e v j _ j le_rfl,pre M δ sel init ω i _ i.val le_rfl,Function.update_self]
    split_ifs with h
    · rw [h.2.2,h.2.1]
      exact hg
    · simp only [exp_zero,mul_one]
      exact (M.kernel _ _).2.le

def hit (ω : Outcomes S K H) (i : Fin K) (j : Fin H) : Prop :=
  stateAt init ω i j.castSucc = x ∧ policyAt M δ K H sel init ω i (stateAt init ω i j.castSucc) j = a

def state (ω : Outcomes S K H) := runState M δ K H sel init ω
def C (ω : Outcomes S K H) (k : ℕ) := countSA (state M δ sel init ω k) x a
def V (ω : Outcomes S K H) (g : S → ℝ) (k : ℕ) :=
  ∑ y, ((state M δ sel init ω k).triples x a y : ℝ) * g y

lemma step (ω : Outcomes S K H) (i : Fin K) (g : S → ℝ) :
    V M δ sel init x a ω g (i.val+1) - V M δ sel init x a ω g i.val =
      ∑ j, if hit M δ sel init x a ω i j then g (ω i j) else 0 := by
  unfold V state
  rw [runState,dif_pos i.isLt,← sum_sub_distrib]
  simp only [advance,Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    add_mul,add_sub_cancel_left,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [hit,policyAt,Fin.eta,← and_assoc,ite_and]
  split <;> simp_all

lemma counts (ω : Outcomes S K H) (i : Fin K) :
    (C M δ sel init x a ω (i.val+1) : ℝ) - (C M δ sel init x a ω i.val : ℝ) =
      ∑ j, if hit M δ sel init x a ω i j then (1:ℝ) else 0 := by
  simpa [V,C,countSA] using step M δ sel init x a ω i (fun _ => 1)

lemma mono (ω : Outcomes S K H) : Monotone (C M δ sel init x a ω) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < K
  · have h := counts M δ sel init x a ω ⟨i,hi⟩
    have hh := sub_nonneg.mp (h.ge.trans' (sum_nonneg (fun j _ => by split <;> norm_num)))
    exact_mod_cast hh
  · simp [C,state,runState,hi]

lemma maxC (ω : Outcomes S K H) (k : ℕ) (h : k ≤ K) :
    C M δ sel init x a ω k ≤ k * H := by
  induction k with
  | zero => simp [C,state,runState,countSA,initialModel]
  | succ k ih =>
    have e := counts M δ sel init x a ω ⟨k,h⟩
    have b : (C M δ sel init x a ω (k+1) : ℝ) - C M δ sel init x a ω k ≤ H := by
      refine e.le.trans ?_
      exact (sum_le_sum (fun j _ => show (if hit M δ sel init x a ω ⟨k,h⟩ j then (1:ℝ) else 0) ≤ 1 by split <;> norm_num)).trans_eq (by simp)
    have c := sub_le_iff_le_add.mp b
    have l : C M δ sel init x a ω (k+1) ≤ H + C M δ sel init x a ω k := by exact_mod_cast c
    rw [Nat.succ_mul]
    exact l.trans (by have := ih (by omega);omega)

lemma freeze (ω : Outcomes S K H) (g : S → ℝ) (k : Fin K) :
    (∑ i : Fin K, ∑ j : Fin H, if C M δ sel init x a ω i.val < C M δ sel init x a ω k.val ∧
        hit M δ sel init x a ω i j then g (ω i j) else 0) = V M δ sel init x a ω g k.val := by
  let c := C M δ sel init x a ω
  let v := V M δ sel init x a ω g
  have cm : Monotone c := mono M δ sel init x a ω
  have q (i : Fin K) :
      (∑ j : Fin H, if c i.val < c k.val ∧ hit M δ sel init x a ω i j then g (ω i j) else 0) =
        v (min (i.val+1) k.val) - v (min i.val k.val) := by
    by_cases hi : i.val < k.val
    · rw [min_eq_left hi,min_eq_left hi.le]
      rw [show v (i.val+1) - v i.val = _ from step M δ sel init x a ω i g]
      apply sum_congr rfl
      intro j _
      by_cases hh : hit M δ sel init x a ω i j
      · have hh' : (1:ℝ) ≤ (c (i.val+1):ℝ) - c i.val := by
          rw [show (c (i.val+1):ℝ) - c i.val = _ from counts M δ sel init x a ω i]
          simpa only [if_pos hh] using single_le_sum
            (f:=fun j => if hit M δ sel init x a ω i j then (1:ℝ) else 0)
            (fun j _ => by split <;> norm_num) (mem_univ j)
        have hinc : c i.val < c (i.val+1) := by exact_mod_cast
          (show (c i.val:ℝ) < c (i.val+1) by linarith)
        simp [hh,hinc.trans_le (cm hi)]
      · simp [hh]
    · have hle := le_of_not_gt hi
      simp [not_lt.mpr (cm hle),min_eq_right hle,min_eq_right (hle.trans (Nat.le_succ _))]
  refine Eq.trans (sum_congr rfl (fun i _ => q i)) ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => v (min (i+1) k.val) - v (min i k.val)),
    sum_range_sub (fun i => v (min i k.val)), min_eq_right k.isLt.le]
  have vz : v 0 = 0 := by simp [v,V,state,runState,initialModel]
  simp [vz,v]
def weight (N : ℕ) (g : S → ℝ) (ω : Outcomes S K H) :=
  ∏ i, ∏ j, factor M δ sel init x a N g ω i j

lemma nonneg (N : ℕ) (g : S → ℝ) (ω : Outcomes S K H) :
    0 ≤ weight M δ sel init x a N g ω := by
  apply prod_nonneg;intro i _;apply prod_nonneg;intro j _
  exact mul_nonneg ((M.kernel _ _).1 _) (exp_pos _).le

lemma tilted (ω : Outcomes S K H) (k : Fin K) (g : S → ℝ) :
    weight M δ sel init x a (C M δ sel init x a ω k.val) g ω =
    outcomeProb M δ K H sel init ω *
    exp (V M δ sel init x a ω g k.val) := by
  rw [← freeze M δ sel init x a ω _ k]
  simp only [weight,factor,prod_mul_distrib,Real.exp_sum,outcomeProb,C,state,hit,policyAt]
  congr 1
  apply prod_congr rfl; intro i _
  apply prod_congr rfl; intro j _
  congr 3

include x a in
lemma total (K : ℕ) : (∑ ω, outcomeProb M δ K H sel init ω) ≤ 1 := by
  have r := norm (K:=K) M δ sel init x a 0 (fun _ => 0) (by simpa using (M.kernel x a).2.le)
  simpa [factor,outcomeProb] using r


lemma basepos (ω : Outcomes S K H) : 0 ≤ outcomeProb M δ K H sel init ω :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => (M.kernel _ _).1 _

lemma deviation (K : ℕ) (hδ : 0 < δ) (f : S → ℝ)
    (B : ℝ) (hB : 0 < B) (hf : ∀ y, f y ∈ Set.Icc (0:ℝ) B)
    (event : Outcomes S K H → Prop)
    (bad : ∀ ω, event ω → ∃ k : Fin K,
        let st := runState M δ K H sel init ω k.val
        let n := (countSA st x a : ℝ)
        0 < countSA st x a ∧
        √(2*n*transitionVar M x a f*log (2*((K:ℝ)*H)/δ)) + 2*B*log (2*((K:ℝ)*H)/δ)/3 <
          |(∑ y, (st.triples x a y : ℝ)*f y) - n*transitionExp M x a f|) :
    probEvent M δ K H sel init event ≤ δ := by
  unfold probEvent
  by_cases hh : 1 ≤ δ
  · refine le_trans ?_ ((total M δ sel init x a K).trans hh)
    apply sum_le_sum; intro ω _
    split
    · exact le_rfl
    · exact basepos M δ sel init ω
  let T := K*H
  let L := log (2*(T:ℝ)/δ)
  let p := M.P x a
  let q := δ / (2*T)
  have hq : 0 ≤ q := by unfold q; positivity
  have pick (n : ℕ) (hn : n ∈ Icc 1 T) :
      ∃ g : Bool → S → ℝ, (∀ b, ∑ y, p y * exp (g b y) ≤ 1) ∧
      ∀ w : S → ℝ, (∑ y, w y) = (n:ℝ) →
        √(2*n*finiteVar p f*L) + 2*B*L/3 < |(∑ y, w y*f y) - n*finiteExp p f| →
        ∃ b, L ≤ ∑ y, w y*g b y := by
    obtain ⟨hn,ht⟩ := mem_Icc.mp hn
    have hT : (1:ℝ) ≤ T := by exact_mod_cast hn.trans ht
    have hl : 0 < L := log_pos (by rw [lt_div_iff₀ hδ];linarith)
    exact protect p f (M.kernel x a).1 (M.kernel x a).2 B L n hB hf hl (by exact_mod_cast hn)
  choose! g hg hg' using pick
  let W := fun n b (ω : Outcomes S K H) => weight M δ sel init x a n (g n b) ω
  have pos (n b ω) : 0 ≤ W n b ω := nonneg M δ sel init x a n _ ω
  refine le_trans (b:=∑ ω, q * ∑ n ∈ Icc 1 T, ∑ b : Bool, W n b ω) ?_ ?_
  · apply sum_le_sum
    intro ω _
    split
    · next he =>
      obtain ⟨k,hk⟩ := bad ω he
      let st := runState M δ K H sel init ω k.val
      let N := C M δ sel init x a ω k.val
      have hn : 0 < N := hk.1
      have ht : N ≤ T := (maxC M δ sel init x a ω k.val k.isLt.le).trans
        (Nat.mul_le_mul_right H k.isLt.le)
      have hm : N ∈ Icc 1 T := mem_Icc.mpr ⟨hn,ht⟩
      obtain ⟨b,hb⟩ := hg' N hm (fun y => (st.triples x a y : ℝ))
        (by rw [← Nat.cast_sum];rfl) (by unfold L T; rw [Nat.cast_mul]; exact hk.2)
      have hT : 0 < T := hn.trans_le ht
      have hb' : L ≤ V M δ sel init x a ω (g N b) k.val := hb
      have hw : 1 ≤ q * exp (V M δ sel init x a ω (g N b) k.val) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb') hq)
        unfold q L
        rw [Real.exp_log (by positivity),div_mul_div_cancel₀ (by positivity),div_self hδ.ne']
      have hwt : outcomeProb M δ K H sel init ω ≤ q * W N b ω := by
        unfold W N
        rw [tilted, mul_left_comm]
        exact le_mul_of_one_le_right (basepos M δ sel init ω) hw
      refine hwt.trans (mul_le_mul_of_nonneg_left ?_ hq)
      exact (single_le_sum (fun i _ => pos N i ω) (mem_univ b)).trans
        (single_le_sum (fun n _ => sum_nonneg fun i _ => pos n i ω) hm)
    · exact mul_nonneg hq (sum_nonneg fun n _ => sum_nonneg fun b _ => pos n b ω)
  · rw [← mul_sum,sum_comm]
    refine le_trans (b:=q*(∑ _n ∈ Icc 1 T, ∑ _b : Bool, (1:ℝ))) ?_ ?_
    · apply mul_le_mul_of_nonneg_left _ hq
      apply sum_le_sum;intro n hn
      rw [sum_comm]
      apply sum_le_sum;intro b _
      exact norm M δ sel init x a n _ (hg n hn b)
    simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.card_Icc]
    by_cases ht : T = 0
    · simpa [ht] using hδ.le
    simp [q]
    field_simp
    <;> linarith
lemma policyRange (pol : MinimaxRegretRL.Hoeffding.Policy S A H) (i : ℕ) (z : S) :
    valueAt M pol i z ∈ Set.Icc (0:ℝ) ((H-i:ℕ):ℝ) := by
  rw [valueAt]
  split
  · next hi =>
    let b := pol z ⟨i,hi⟩
    have aux (y : S) := policyRange pol (i+1) y
    have bound : ∑ y, M.P z b y * valueAt M pol (i+1) y ≤ ((H-(i+1):ℕ):ℝ) := by
      refine (sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (aux y).2 ((M.kernel z b).1 y))).trans_eq ?_
      rw [← sum_mul, (M.kernel z b).2,one_mul]
    refine ⟨add_nonneg (M.reward_mem z b).1 (sum_nonneg fun y _ =>
      mul_nonneg ((M.kernel z b).1 y) (aux y).1),?_⟩
    refine (add_le_add (M.reward_mem z b).2 bound).trans_eq ?_
    exact_mod_cast (show 1+(H-(i+1))=H-i by omega)
  · exact ⟨le_rfl,by positivity⟩
termination_by H-i
decreasing_by omega

lemma optRange (h : Fin H) (z : S) : optimalValue M H h.val z ∈ Set.Icc (0:ℝ) (H:ℝ) := by
  have ub (pol : MinimaxRegretRL.Hoeffding.Policy S A H) : valueAt M pol h.val z ≤ (H:ℝ) :=
    (policyRange M pol h.val z).2.trans (by exact_mod_cast Nat.sub_le H h.val)
  let pol : MinimaxRegretRL.Hoeffding.Policy S A H := fun _ _ => Classical.arbitrary A
  unfold optimalValue
  exact ⟨(policyRange M pol h.val z).1.trans (le_ciSup (Set.finite_range (fun q : MinimaxRegretRL.Hoeffding.Policy S A H => valueAt M q h.val z)).bddAbove pol),ciSup_le ub⟩

lemma unscale (st : ModelState S A H) (f : S → ℝ) (L B : ℝ)
    (hn : 0 < countSA st x a)
    (he : √(2*transitionVar M x a f * L / (countSA st x a:ℝ)) + 2*B*L/(3*(countSA st x a:ℝ)) <
      |transitionExp M x a f - empiricalExp st x a f|) :
    √(2*(countSA st x a:ℝ)*transitionVar M x a f * L) + 2*B*L/3 <
      |(∑ y, (st.triples x a y : ℝ)*f y) - (countSA st x a:ℝ)*transitionExp M x a f| := by
  let n := (countSA st x a:ℝ)
  have h : 0 < n := by unfold n;exact_mod_cast hn
  have aux (v : ℝ) : n * √(2*v*L/n) = √(2*n*v*L) := by
    rw [← Real.sqrt_sq h.le, ← Real.sqrt_mul (sq_nonneg n),Real.sqrt_sq h.le]
    congr 1
    field_simp
  have e : n * empiricalExp st x a f = ∑ y, (st.triples x a y : ℝ)*f y := by
    unfold empiricalExp finiteExp
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    change n * (((st.triples x a y:ℝ) / n) * f y) = _
    field_simp
  have r := mul_lt_mul_of_pos_left he h
  rw [mul_add,aux, show n * (2*B*L/(3*n)) = 2*B*L/3 by field_simp,
    abs_sub_comm,← abs_of_pos h, ← abs_mul,abs_of_pos h,mul_sub,e] at r
  exact r
end Sequential
open Sequential
set_option maxHeartbeats 1500000

theorem solution {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] (M : MinimaxRegretRL.Hoeffding.MDP S A) (H K : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (sel : (A → ℝ) → A)
    (hsel : ∀ f : A → ℝ, ∀ a, f a ≤ f (sel f))
    (init : InitialRule S H) (h : Fin H) (x : S) (a : A) :
    probEvent M δ K H sel init (fun ω =>
      ∃ k : Fin K,
        let st := runState M δ K H sel init ω k.val
        0 < countSA st x a ∧
        abs (transitionExp M x a (optimalValue M H h.val) -
          empiricalExp st x a (optimalValue M H h.val)) >
          Real.sqrt (2 * transitionVar M x a (optimalValue M H h.val) *
            Real.log (2 * (K * H : ℝ) / δ) / (countSA st x a : ℝ)) +
          2 * H * Real.log (2 * (K * H : ℝ) / δ) / (3 * (countSA st x a : ℝ))) ≤ δ := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast (Nat.zero_le h.val).trans_lt h.isLt
  refine deviation M δ sel init x a K hδ (optimalValue M H h.val) H hp (optRange M h) _ ?_
  rintro ω ⟨k,hk⟩
  exact ⟨k,hk.1,unscale M x a _ _ _ _ hk.1 hk.2⟩

end
