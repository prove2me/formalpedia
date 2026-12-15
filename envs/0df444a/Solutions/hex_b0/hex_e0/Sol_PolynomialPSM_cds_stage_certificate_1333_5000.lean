-- Prove2me | solution 1 for PolynomialPSM.cds_stage_certificate_1333_5000
-- status  : ACCEPTED   (disprove)
-- author  : @Or Lasri
-- created : 2026-12-15T17:00:19.757411+00:00
-- url     : https://prove2.me/submissions/312876cc-94a0-4822-8fde-d0141a8217cf

import Definitions.hex_97.hex_f4.Def_PolynomialPSM_StageCertificate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination


/-!
Disproof for Prove2Me theorem PolynomialPSM.cds_stage_certificate_1333_5000
https://prove2.me/theorems/b0e007a2-900e-51d0-b235-eb86f5aa1b21

Uses the integer tests of Brian Carpenter, based on Kevin Bogner's
formalization of the shared-tree construction of Dmitry Grinko.

The proof concerns these exact finite tests. It does not give a lower
bound for communication in arbitrary CDS.

We work in units of 1/512 of a bit. For a row x let T be the logarithm
of 2^len / ar in these units. Each row has a plan with a cost k and
a cap on every admissible column index j. For each d, locate the first
column with j ≤ d. This gives a budget for the sum of d*k over the
prefix and 128*T over the suffix. Eleven nonnegative multiples of
such inequalities separate the target rate from every admissible list.
All numerical tests are checked by kernel reduction.
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 6000

/- A scaled logarithm and the weighted arithmetic and geometric mean inequality. -/
namespace RateObstruction
open Staged Staged.OffCheck Staged.Verify

noncomputable def z : ℝ := 512 / Real.log 2
noncomputable def L (n : ℕ) : ℝ := z * Real.log n
theorem zpos : 0 < z := div_pos (by norm_num) (Real.log_pos (by norm_num))

theorem Lmono {n m : ℕ} (hn : 0 < n) (h : n ≤ m) : L n ≤ L m :=
  mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h)) zpos.le

theorem Lmul {n m : ℕ} (hn : 0 < n) (hm : 0 < m) : L (n*m) = L n + L m := by
  unfold L
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), mul_add]

theorem Lpow (n m : ℕ) : L (n^m) = (m:ℝ)*L n := by
  unfold L
  rw [Nat.cast_pow, Real.log_pow]; ring

theorem Ltwo : L 2 = 512 := by
  unfold L z
  norm_num

theorem Lbounds {n m r : ℕ} (hm : 0 < m) (h : m^512 * 2^r ≤ n^512) :
    (r:ℝ) ≤ L n - L m := by
  have hl := Lmono (by positivity) h
  rw [Lmul (by positivity) (by positivity), Lpow, Lpow, Lpow, Ltwo] at hl
  norm_num at hl
  linarith only [hl]

theorem Lavgaux {u v k t : ℕ} (hu : 0 < u) (hv : 0 < v) (hk : 0 < k) (ht : 0 < t) :
    ((v:ℝ)*k) * (L u - L v - (L k - L t)) ≤ z * ((u:ℝ)*t - (v:ℝ)*k) := by
  have hp := Real.log_le_sub_one_of_pos (x := ((u:ℝ)*t)/((v:ℝ)*k)) (by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hp
  have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ z*((v:ℝ)*k) by have := zpos; positivity)
  unfold L
  calc
    _ = z*((v:ℝ)*k) * (Real.log u + Real.log t - (Real.log v + Real.log k)) := by ring
    _ ≤ _ := h
    _ = _ := by field_simp

theorem Lavg {u v a b : ℕ} (hu : 0 < u) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) :
    (a:ℝ)*(L u-L a) + (b:ℝ)*(L v-L b) ≤ ((a:ℝ)+b)*(L (u+v)-L (a+b)) := by
  have h := add_le_add (Lavgaux hu ha (Nat.add_pos_left hu v) (Nat.add_pos_left ha b))
    (Lavgaux hv hb (Nat.add_pos_left hu v) (Nat.add_pos_left ha b))
  push_cast at h
  apply le_of_mul_le_mul_left _ (show 0 < (u:ℝ) + v by positivity)
  linarith only [h]

theorem Lweighted {u v a b : ℕ} (hu : 0 < u) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) :
    (a:ℝ)*L u + (b:ℝ)*L v ≤ ((a:ℝ)+b)*(L (a*u+b*v)-L (a+b)) := by
  have h := Lavg (Nat.mul_pos ha hu) (Nat.mul_pos hb hv) ha hb
  rw [Lmul ha hu, Lmul hb hv] at h
  linarith only [h]

theorem pospow {x y j : ℕ} (hx : 0 < x) (h : x ≤ y^128 * j) : 0 < y := by
  by_contra! hn
  have : y = 0 := by omega
  simp [this] at h
  omega

abbrev Q : ℕ := 100000000
abbrev R : ℕ := 10000000000

theorem powerBound {n d j p : ℕ} (hn : 0 < n) (hd : 0 < d) (he : power n d j p = true) :
    0 < p ∧ (j:ℝ)*(L d-L n) ≤ 128*(L p-L R) := by
  simp only [power, Nat.ble_eq, scale] at he
  have hp := pospow (y:=p) (j:=n^j) (show 0 < d^j * R^128 by positivity)
    (by rw [mul_comm (p^128)]; exact he)
  have h := Lmono (by positivity) he
  rw [Lmul (by positivity) (by positivity), Lmul (by positivity) (by positivity),
    Lpow,Lpow,Lpow,Lpow] at h
  norm_num at h
  refine ⟨hp, ?_⟩
  change _ ≤ 128*(L p-L 10000000000)
  linarith only [h]
end RateObstruction

/- Bound the logarithm of each nonzero contribution. The grid stores certified lower bounds for the logarithms of reciprocal means, shifted by 512. -/
namespace RateObstruction
open Staged Staged.OffCheck Staged.Verify

def up (l m i : ℕ) : ℕ := 2*(i+1)*Q + (l-2*(i+1))*m
def point (l m i r : ℕ) : Bool :=
  Nat.ble ((up l m i)^512 * 2^r) ((2*(Q*l))^512)

lemma upBound {x : Row} {m : ℕ} (i : ℕ) (hm : x.q ≤ m) (hq : x.q ≤ Q) :
    a x i + x.q*x.len ≤ up x.len m i := by
  have ha : a x i + 2*(i+1)*x.q = 2*(i+1)*Q := by
    unfold a
    rw [mul_comm (Q-x.q), ← mul_add, Nat.sub_add_cancel hq]
  unfold up
  have h := Nat.mul_le_mul_left x.q (show x.len ≤ 2*(i+1)+(x.len-2*(i+1)) by omega)
  rw [mul_add, mul_comm x.q (2*(i+1)), mul_comm x.q (x.len-_)] at h
  have he := Nat.mul_le_mul_left (x.len-2*(i+1)) hm
  omega

lemma offUnit {x : Row} {m i j r u v : ℕ}
    (hl : 0 < x.len) (hq : x.q < Q) (hm : x.q ≤ m)
    (hD : D x < M x) (hd : 0 < D x) (hpt : point x.len m i r = true)
    (hu : power (a x i) (d x) j u = true)
    (hv : power (b x i) (d x * D x) j v = true) :
    let E := (M x-D x)*u+D x*v
    0 < E ∧ (j:ℝ)*(r - (512:ℝ)) ≤ 128*(L E - L (M x)-L R) := by
  dsimp only
  have ha : 0 < a x i := Nat.mul_pos (Nat.sub_pos_of_lt hq) (by positivity)
  have hdx : 0 < d x := Nat.mul_pos (by decide) hl
  have hM := hd.trans hD
  have hB : 0 < b x i := Nat.add_pos_left (Nat.mul_pos ha hd) _
  have ht := Nat.sub_pos_of_lt hD
  obtain ⟨hu',hu1⟩ := powerBound ha hdx hu
  obtain ⟨hv',hv1⟩ := powerBound hB (Nat.mul_pos hdx hd) hv
  have he : 0 < (M x-D x)*u+D x*v := by positivity
  refine ⟨he, ?_⟩
  have h0 := Lweighted hu' hv' ht hd
  have h1 := Lweighted (Nat.mul_pos ha hd) hB ht hd
  have hs : M x-D x + D x = M x := Nat.sub_add_cancel hD.le
  have hsr : ((M x-D x:ℕ):ℝ) + D x = M x := by exact_mod_cast hs
  have hid : (M x-D x)*(a x i * D x)+D x*b x i =
      M x * D x * (a x i + x.q * x.len) := by
    unfold b
    calc
      _ = (M x-D x+D x)*(a x i*D x)+M x*D x*(x.q*x.len) := by ring
      _ = _ := by rw [hs]; ring
  have hU := upBound i hm hq.le
  have hP : 0 < a x i + x.q * x.len := Nat.add_pos_left ha _
  have hU' := hP.trans_le hU
  have h2 := Lbounds hU' (Nat.ble_eq (x:=_) (y:=_) ▸ hpt : up x.len m i ^ 512 * 2^r ≤ (2*d x)^512)
  have h3 := Lmono hP hU
  rw [hs,hsr] at h0
  rw [hid, hs, hsr, Lmul (Nat.mul_pos hM hd) hP, Lmul hM hd, Lmul ha hd] at h1
  rw [Lmul (by decide) hdx, Ltwo] at h2
  rw [Lmul hdx hd] at hv1
  have h4 := add_le_add (mul_le_mul_of_nonneg_left hu1 (show 0 ≤ ((M x-D x:ℕ):ℝ) by positivity))
    (mul_le_mul_of_nonneg_left hv1 (show 0 ≤ (D x:ℝ) by positivity))
  have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (j:ℝ) by positivity)
  have h6 := mul_le_mul_of_nonneg_left (show (r:ℝ)-512 ≤ L (d x) - L (a x i+x.q*x.len) by linarith)
    (show 0 ≤ (M x:ℝ)*j by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (M x:ℝ) by positivity)
  rw [Nat.cast_sub hD.le] at h4 h5 h0
  linarith only [h0,h4,h5,h6]

def grid (l m i : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => (0 < binom l (i+1)) && point l m i r && grid l m (i+1) rs
def nwt (l i : ℕ) : List ℕ → ℕ
  | [] => 0
  | _ :: rs => binom l (i+1) + nwt l (i+1) rs
def swt (l i : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => binom l (i+1)*r + swt l (i+1) rs

def Agg (j n s m t : ℕ) : Prop :=
  (n = 0 ∧ s = 0 ∧ t = 0) ∨
  (0 < n ∧ 0 < t ∧ (j:ℝ)*(s - (512:ℝ)*n) ≤
    128*n*(L t-L n-L m-L R))

lemma merge {j n s m t c e r : ℕ} (h : Agg j n s m t) (hc : 0 < c) (he : 0 < e)
   (hr : (j:ℝ)*(r - (512:ℝ)) ≤ 128*(L e-L m-L R)) :
   Agg j (c+n) (c*r+s) m (c*e+t) := by
  right
  refine ⟨by omega, by have := Nat.mul_pos hc he; omega, ?_⟩
  have hw := mul_le_mul_of_nonneg_left hr (show 0 ≤ (c:ℝ) by positivity)
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨hn,ht,ha⟩
  · simp only [Nat.add_zero,Lmul hc he,Nat.cast_mul]
    linarith only [hw]
  · have hb := Lavg (Nat.mul_pos hc he) ht hc hn
    rw [Lmul hc he] at hb
    push_cast
    linarith only [hw,ha,hb]

lemma aggregate {x : Row} {m j : ℕ} (hl : 0 < x.len) (hq : x.q < Q) (hm : x.q ≤ m)
    (hD : D x < M x) (hd : 0 < D x) (i : ℕ) (rs : List ℕ) (ps : List (ℕ × ℕ))
    (hn : ps.length = rs.length) (hg : grid x.len m i rs = true)
    (hv : valid x j i ps = true) :
    Agg j (nwt x.len i rs) (swt x.len i rs) (M x) (total x i ps) := by
  induction rs generalizing i ps with
  | nil => cases ps with
    | nil => exact Or.inl ⟨rfl,rfl,rfl⟩
    | cons => simp at hn
  | cons r rs ih =>
    rcases ps with _ | ⟨⟨u,v⟩,ps⟩
    · simp at hn
    simp only [grid,Bool.and_eq_true,decide_eq_true_eq] at hg
    simp only [valid,Bool.and_eq_true] at hv
    simp only [List.length_cons,Nat.succ.injEq] at hn
    have he := offUnit hl hq hm hD hd hg.1.2 hv.1.1 hv.1.2
    exact merge (ih (i+1) ps hn hg.2 hv.2) hg.1.1 he.1 he.2

lemma offBound {x : Row} {m j : ℕ} {rs : List ℕ} {e : Cell}
    (hl : 0 < x.len) (hq : x.q < Q) (hm : x.q ≤ m)
    (hD : D x < M x) (hd : 0 < D x)
    (hlen : rs.length = x.len) (hg : grid x.len m 0 rs = true)
    (hn : 0 < nwt x.len 0 rs) (hoff : checkOff x j e.powers e.fee = true) :
    0 < e.fee ∧ (j:ℝ)*((swt x.len 0 rs:ℝ)-512*(nwt x.len 0 rs:ℝ)) ≤
    128*nwt x.len 0 rs*(L e.fee-L (nwt x.len 0 rs)-L R) := by
  simp only [checkOff,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hoff
  have h := aggregate (j:=j) hl hq hm hD hd 0 rs e.powers (hoff.1.1.trans hlen.symm) hg hoff.1.2
  rcases h with ⟨h,_,_⟩ | ⟨_, ht, he⟩
  · omega
  have hp : 0 < e.fee := Nat.pos_of_mul_pos_left (ht.trans_le hoff.2)
  have hm' := hd.trans hD
  have ht' := Lmono ht hoff.2
  rw [Lmul hm' hp] at ht'
  refine ⟨hp, he.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith
end RateObstruction

/- Apply the log inequality twice. Weights proportional to the binomial counts give the level bound. Weight 1/ar on the zero term cancels the level and bounds j. -/
namespace RateObstruction
open Staged Staged.OffCheck Staged.Verify

noncomputable def T (x : Row) : ℝ := L (2^x.len)-L x.ar
noncomputable def W (x : Row) : ℝ := L Q-L x.q
noncomputable def Y (e : Cell) : ℝ := 128*(L e.level-L Q)
noncomputable def Z (e : Cell) : ℝ := 128*(L e.split-L R)

structure Data (x : Row) (j : ℕ) (e : Cell) : Prop where
  ar : 0 < x.ar
  lt : x.ar < 2^x.len
  lev : 0 < e.level
  sp : 0 < e.split
  ri : 0 < e.rise
  fee : e.fee * Q^x.ar + e.split * e.level^x.ar ≤ e.level * 2^x.len * R * Q^(x.ar-1)
  split : (j:ℝ)*W x ≤ Z e
  lv : (j:ℝ)*21 ≤ Y e
  rise : 128 * (L R-L e.rise-T x) + ((j:ℝ)*W x + (x.ar-1:ℕ)*Y e) ≤ 0

theorem getData {x : Row} {j : ℕ} {e : Cell}
    (hx : Arithmetic.Check x) (hf : fitting x j e = true) : Data x j e := by
  rcases hx with ⟨_,_,ha,_,hlt,hq,_,_⟩
  have hab : x.ar < 2^x.len := by omega
  have ha' : 0 < x.ar := ha
  simp only [fitting,Bool.and_eq_true,decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨hv,_⟩,hs⟩,hfee⟩,hr⟩ := hf
  have hpv := pospow (show 0 < 103^j * Q^128 by positivity) hv
  have hps := pospow (show 0 < Q^j * R^128 by positivity) hs
  have hpr : 0 < e.rise := by
    by_contra! hn
    have hh : e.rise = 0 := by omega
    have hpos := (show 0 < x.ar*e.split*e.level^(x.ar-1) by positivity).trans_le hr
    rw [hh] at hpos
    simp at hpos
  have hl := Lmono (by positivity) hv
  have hs' := Lmono (by positivity) hs
  have hr' := Lmono (by positivity) hr
  rw [Lmul (by positivity) (by positivity),Lmul (by positivity) (by positivity),
    Lpow,Lpow,Lpow,Lpow] at hl hs'
  rw [Lmul (by positivity) (by positivity),Lmul ha' hps,Lpow,
    Lmul (by positivity) (by positivity),Lmul hpr (by positivity),Lpow 100000000] at hr'
  norm_num only [Nat.cast_ofNat] at hl hs'
  have h21 := Lbounds (n:=103) (m:=100) (r:=21) (by decide) (by decide +kernel)
  norm_num at h21
  have hh : Q^(x.ar-1)*Q = Q^x.ar := by rw [←pow_succ, Nat.sub_add_cancel ha]
  refine ⟨ha,hab,hpv,hps,hpr,?_,?_,?_,?_⟩
  · apply (Nat.mul_le_mul_right_iff (show 0 < Q by decide)).mp
    rw [Nat.mul_assoc _ (Q^_) Q, hh]
    exact hfee
  · unfold W Z Q R
    linarith only [hs']
  · unfold Y Q
    have := mul_le_mul_of_nonneg_left h21 (show (0:ℝ) ≤ j by positivity)
    linarith only [hl,this]
  · have hb : (j:ℝ)*W x ≤ Z e := by unfold W Z Q R; linarith only [hs']
    unfold Z R at hb
    unfold T Y R Q
    linarith only [hr',hb]

theorem weightedFee {x : Row} {j : ℕ} {e : Cell} (h : Data x j e)
    (hp : 0 < e.fee) {t : ℕ} (ht : 0 < t) :
    (t:ℝ) * (128*(L e.fee - L t -L R)) + Z e + (x.ar:ℝ)*Y e ≤
    ((t:ℝ)+1)*(Y e + 128*(L (2^x.len)-L (t+1))) := by
  have hv := h.lev
  have hs := h.sp
  have ha := h.ar
  have f := Lavg (Nat.mul_pos hp (show 0 < Q^x.ar by positivity))
    (Nat.mul_pos hs (pow_pos hv x.ar)) ht (show 0 < 1 by decide)
  have g := Lmono (Nat.add_pos_left (Nat.mul_pos hp (by positivity)) _) h.fee
  rw [Lmul hp (by positivity),Lpow, Lmul hs (by positivity),Lpow] at f
  rw [Lmul (by positivity) (by positivity),Lmul (by positivity) (by positivity),Lmul hv (by positivity),
    Lpow Q,Nat.cast_sub ha,Nat.cast_one] at g
  rw [Nat.cast_one, show L 1 = 0 by simp [L]] at f
  have h1 := f.trans (mul_le_mul_of_nonneg_left (sub_le_sub g (le_refl _)) (by positivity))
  unfold Y Z
  linarith only [h1]

lemma momentIneq {x : Row} {j : ℕ} {e : Cell} {n w g s : ℕ}
    (h : Data x j e) (hp : 0 < e.fee) (hn : 0 < n) (hne : n+1 = 2^x.len) (ha : 1 < x.ar)
    (hw : (w:ℝ) ≤ W x) (hg : (g:ℝ) ≤ L (x.ar*n)-L (2^x.len*(x.ar-1)))
    (ho : (j:ℝ)*((s:ℝ)-512*n) ≤ 128*n*(L e.fee-L n-L R)) :
    (j:ℝ)*((w:ℝ)+s-512*n) ≤ ((n:ℝ)+1-x.ar) * Y e ∧
    (j:ℝ)*((n:ℝ)*w+(x.ar-1:ℕ)*((s:ℝ)-512*n)) + 128*n*(x.ar-1:ℕ)*g ≤
    128*n*T x := by
  have he := weightedFee h hp hn
  rw [hne] at he
  have hf := (mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ j by positivity)).trans h.split
  constructor
  · linarith only [he,hf,ho]
  have h1 : 0 < x.ar - 1 := by omega
  have ha' : 0 < x.ar := by omega
  have hb := weightedFee h hp h1
  rw [Nat.sub_add_cancel ha'] at hb
  rw [Lmul ha' hn, Lmul (by positivity) h1] at hg
  have h2 := mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ n by positivity)
  have h3 := mul_le_mul_of_nonneg_left hf (show (0:ℝ) ≤ n by positivity)
  have h4 := mul_le_mul_of_nonneg_left hg (show (0:ℝ) ≤ (n:ℝ)*(x.ar-1:ℕ) by positivity)
  have h5 := mul_le_mul_of_nonneg_left ho (show (0:ℝ) ≤ (x.ar-1:ℕ) by positivity)
  rw [Nat.cast_sub ha', Nat.cast_one] at h2 h4 h5 ⊢
  unfold T
  linarith only [h2,h3,h4,h5]
end RateObstruction

/- Use a finite interval cover for the regularity test in c. Then bound h below and q above. -/
namespace RateObstruction
open Staged Staged.OffCheck Staged.Verify Staged.Arithmetic
def cover (a q lo : ℕ) : List ℕ → Bool
  | [] => 300000 < lo
  | hi::rest =>
    (hi*RateObstruction.Q*1000000*C^a ≤ ((RateObstruction.Q-q)*1414214*C^a + q*lo^a*1000000)*C) &&
    cover a q (hi+1) rest

theorem covered {x : Row} (hx : Check x) {m : ℕ} (hm : m ≤ RateObstruction.Q)
    (lo : ℕ) (ls : List ℕ) (hl : lo ≤ x.c)
    (hb : cover x.ar m lo ls = true) : x.q ≤ m := by
  obtain ⟨_,_,ha,_,_,_,hq,hc,hc',_,_,hchk,_⟩ := hx
  induction ls generalizing lo with
  | nil => simp only [cover,decide_eq_true_eq] at hb; omega
  | cons hi rest ih =>
    simp only [cover,Bool.and_eq_true,decide_eq_true_eq] at hb
    by_cases hle : x.c ≤ hi
    · by_contra! h
      have h1 := Nat.mul_le_mul_right (RateObstruction.Q*1000000*C^x.ar) hle
      have h2 := Nat.mul_le_mul_left m (Nat.pow_le_pow_left hl x.ar)
      have h3 := Nat.mul_le_mul_left (x.q-m)
        (show 1414214*C^x.ar ≤ x.c^x.ar*1000000 by
          have hh : 150000*C^x.ar ≤ x.c^x.ar*C := by
            obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
            rw [hn, pow_succ,pow_succ]
            have he : C ≤ x.c := by unfold C; omega
            have ht := Nat.mul_le_mul (Nat.pow_le_pow_left he n) hc
            nlinarith only [Nat.mul_le_mul_right C ht]
          unfold C at hh ⊢
          linarith only [hh, Nat.zero_le (100000^x.ar)])
      have h4 : RateObstruction.Q-m = RateObstruction.Q-x.q + (x.q-m) := by change 4*x.q ≤ RateObstruction.Q at hq; omega
      rw [h4] at hb
      have h5 := Nat.sub_add_cancel h.le
      have h6 := congrArg (fun t => t*x.c^x.ar) h5
      unfold Arithmetic.Q Arithmetic.T at hchk
      unfold RateObstruction.Q at h1 hb
      unfold C at *
      linarith only [h1,h2,h3,h6,hb.1,hchk]
    · exact ih (hi+1) (by omega) hb.2

def capCheck (l a base m f q : ℕ) : Bool :=
  q ≤ RateObstruction.Q && (base ≤ m || Arithmetic.Q^2 < a*2^l*(m+1)^2) &&
  m ≤ RateObstruction.Q && f*RateObstruction.Q^2*l ≤ H*(RateObstruction.Q^2*l+(RateObstruction.Q-m)^2) &&
  (base ≤ q || RateObstruction.Q^2*H^(a-1) < a*2^l*(q+1)^2*f^(a-1))

theorem qSquare {x : Row} (hx : Check x) :
    x.ar * 2^x.len * x.q^2 ≤ RateObstruction.Q^2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hh,_,_,_,_,he,_⟩ := hx
  apply (Nat.mul_le_mul_right_iff (show 0 < H^(x.ar-1) by unfold H; positivity)).mp
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show H ≤ x.h by unfold H;omega) _)).trans he

theorem under {x : Row} {base m f q : ℕ} (hx : Check x) (hb : x.q ≤ base)
    (hc : capCheck x.len x.ar base m f q = true) : x.q ≤ q := by
  have hsq := qSquare hx
  obtain ⟨hl,_,ha,_,_,_,hqq,_,_,hh,_,_,hh',_,he,_⟩ := hx
  simp only [capCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨_,hu⟩,hv⟩,hf⟩,hg⟩ := hc
  rcases hg with hg|hg
  · exact hb.trans hg
  have hm : x.q ≤ m := by
    rcases hu with hu|hu
    · exact hb.trans hu
    by_contra! h
    exact (not_lt_of_ge hsq) (hu.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)))
  have hh0 : H^x.ar ≤ x.h^x.ar := Nat.pow_le_pow_left (show H ≤ x.h by unfold H;omega) _
  have hlow : f ≤ x.h := by
    apply (Nat.mul_le_mul_right_iff (show 0 < RateObstruction.Q^2*x.len*H^x.ar by unfold H RateObstruction.Q; positivity)).mp
    have h1 := Nat.mul_le_mul_right (H^x.ar) hf
    have h2 := Nat.mul_le_mul_right (H*H^x.ar) (Nat.pow_le_pow_left (Nat.sub_le_sub_left hm RateObstruction.Q) 2)
    have h3 := Nat.mul_le_mul_left (H*x.q^2*x.len) hh0
    have heq : Arithmetic.Q = RateObstruction.Q := rfl
    rw [heq] at hh'
    linarith only [h1,h2,h3,hh',Nat.zero_le (RateObstruction.Q^2*x.len*H^x.ar)]
  by_contra! h
  exact (not_lt_of_ge he) (hg.trans_le (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
    (Nat.pow_le_pow_left hlow _)))
end RateObstruction

/- Derive the cap and the minimum rise needed for an individual row. -/
namespace RateObstruction
open Staged Staged.OffCheck Staged.Verify

structure AInfo where
  base : ℕ
  segs : List ℕ
  low : ℕ
  high : ℕ

def aTest (a : ℕ) (b : AInfo) : Bool :=
  b.base ≤ Q && (b.base == Q || cover a b.base 150000 b.segs) &&
    2^b.low ≤ a^512 && a^512 ≤ 2^b.high

lemma aBounds {x : Row} (hx : Arithmetic.Check x) {b : AInfo} (ht : aTest x.ar b = true) :
    x.q ≤ b.base ∧ (b.low:ℝ) ≤ L x.ar ∧ L x.ar ≤ b.high := by
  simp only [aTest, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,decide_eq_true_eq] at ht
  have hq := hx.2.2.2.2.2.2.1
  change 4*x.q ≤ Q at hq
  have ha : 0 < x.ar := hx.2.2.1
  refine ⟨?_,?_,?_⟩
  · rcases ht.1.1.2 with h | h
    · omega
    exact covered hx ht.1.1.1 _ _ hx.2.2.2.2.2.2.2.1 h
  · have h := Lmono (by positivity) ht.1.2
    rw [Lpow,Lpow,Ltwo] at h
    norm_num at h; linarith
  · have h := Lmono (by positivity) ht.2
    rw [Lpow,Lpow,Ltwo] at h
    norm_num at h; linarith

structure Sharp where
  m : ℕ
  f : ℕ
  q : ℕ
  w : ℕ
  g : ℕ
  rs : List ℕ

structure Plan where
  lo : ℕ
  hi : ℕ
  k : ℕ
  cap : ℕ
  extra : Option Sharp

def sharpTest (l a base : ℕ) (p : Plan) (c : Sharp) : Bool :=
  let n := nwt l 0 c.rs
  let s := swt l 0 c.rs
  1 < a && capCheck l a base c.m c.f c.q &&
  Nat.ble (c.q^512 * 2^c.w) (Q^512) &&
  Nat.ble ((2^l*(a-1))^512 * 2^c.g) ((a*n)^512) &&
  c.rs.length == l && grid l c.q 0 c.rs && n+1 == 2^l &&
  p.k*(n+1-a) + (a-1)*512*n ≤ c.w*(n+1-a)+(a-1)*(c.w+s) &&
  (p.cap == 128 || ((a-1)*512*n ≤ n*c.w+(a-1)*s &&
    128*n*p.hi + (p.cap+1)*(a-1)*512*n <
      (p.cap+1)*(n*c.w+(a-1)*s)+128*n*(a-1)*c.g))

def route (l a : ℕ) (b : AInfo) (p : Plan) : Bool :=
  match p.extra with
  | none => p.cap == 128 && 2*p.k ≤ 512*l + b.low + 2*(a-1)*21
  | some c => sharpTest l a b.base p c

lemma smallPart {j s w g n k cap a hi : ℕ} {t y u : ℝ}
    (hw : (w:ℝ) ≤ u) (ht : t ≤ hi) (hna : a < n+1)
    (he : (j:ℝ)*((w:ℝ)+s-512*n) ≤ ((n:ℝ)+1-a) * y)
    (hf : (j:ℝ)*((n:ℝ)*w+(a-1:ℕ)*((s:ℝ)-512*n)) + 128*n*(a-1:ℕ)*g ≤ 128*n*t)
    (hc : k*(n+1-a) + (a-1)*512*n ≤ w*(n+1-a)+(a-1)*(w+s))
    (hb : cap = 128 ∨ ((a-1)*512*n ≤ n*w+(a-1)*s ∧
      128*n*hi + (cap+1)*(a-1)*512*n <
      (cap+1)*(n*w+(a-1)*s)+128*n*(a-1)*g)) (hj : j ≤ 128) :
    (j:ℝ)*k ≤ (j:ℝ)*u + (a-1:ℕ)*y ∧ j ≤ cap := by
  have hna' : 0 < (n:ℝ)+1-a := by exact sub_pos.mpr (by exact_mod_cast hna)
  constructor
  · have hc' := (Nat.cast_le (α:=ℝ)).mpr hc
    simp only [Nat.cast_add, Nat.cast_mul,Nat.cast_sub hna.le,Nat.cast_one,Nat.cast_ofNat] at hc'
    have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ ((a-1:ℕ):ℝ) by positivity)
    have hk' := mul_le_mul_of_nonneg_left hc' (show 0 ≤ (j:ℝ) by positivity)
    have hu := mul_le_mul_of_nonneg_left hw (show 0 ≤ (j:ℝ)*((n:ℝ)+1-a) by positivity)
    apply le_of_mul_le_mul_left _ hna'
    linarith only [hu,he',hk']
  · rcases hb with hb|⟨hd,hb⟩
    · omega
    by_contra! h
    have hd' := (Nat.cast_le (α:=ℝ)).mpr hd
    have hb' := (Nat.cast_lt (α:=ℝ)).mpr hb
    have hj' : (cap:ℝ)+1 ≤ j := by exact_mod_cast h
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hd' hb'
    have hg := mul_le_mul_of_nonneg_left ht (show 0 ≤ 128*(n:ℝ) by positivity)
    have hpos := mul_le_mul_of_nonneg_right hj' (sub_nonneg.mpr hd')
    linarith only [hb',hg,hf,hpos]

lemma fromRoute {x : Row} {j : ℕ} {e : Cell} {p : Plan} {b : AInfo}
    (hx : Arithmetic.Check x) (he : test x j e = true) (hj : j ≤ 128)
    (ht : T x ≤ p.hi) (hab : aTest x.ar b = true) (hr : route x.len x.ar b p = true) :
    (j:ℝ)*p.k ≤ (j:ℝ)*W x + (x.ar-1:ℕ)*Y e ∧ j ≤ p.cap := by
  obtain ⟨hm,hlo,_⟩ := aBounds hx hab
  simp only [test,Bool.and_eq_true] at he
  have h := getData hx he.1
  have ha := h.ar
  have hl : 0 < x.len := hx.1
  have hq := hx.2.2.2.2.2.1
  have hq' : x.q < Q := by
    have hh : 4*x.q ≤ Q := hx.2.2.2.2.2.2.1
    unfold Q at *; omega
  unfold route at hr
  split at hr
  · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hr
    have hh := Lmono (Nat.mul_pos (Nat.mul_pos ha (by positivity)) (pow_pos hq 2)) (qSquare hx)
    change L (x.ar*2^x.len*x.q^2) ≤ L (Q^2) at hh
    rw [Lmul (by positivity) (by positivity),Lmul ha (by positivity),Lpow,Lpow,Lpow,Ltwo] at hh
    norm_num only [Nat.cast_ofNat] at hh
    have hk := (Nat.cast_le (α:=ℝ)).mpr hr.2
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hk
    have h0 : 2*(p.k:ℝ) ≤ 2*W x+2*(x.ar-1:ℕ)*21 := by unfold W; linarith only [hlo,hh,hk]
    have h1 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ (j:ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left h.lv (show 0 ≤ ((x.ar-1:ℕ):ℝ) by positivity)
    exact ⟨by linarith only [h1,h2], hr.1.symm ▸ hj⟩
  · rename_i c _
    simp only [sharpTest,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Nat.ble_eq,decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hax,hcap⟩,hw⟩,hg⟩,hlen⟩,hgrid⟩,hn⟩,hk⟩,hjc⟩ := hr
    have hq0 := under hx hm hcap
    have hw' := Lbounds (hq.trans_le hq0) hw
    have hw'' : (c.w:ℝ) ≤ W x := by unfold W; linarith only [hw',Lmono hq hq0]
    have hn' : 0 < nwt x.len 0 c.rs := by have := h.lt; omega
    have hg' := Lbounds (Nat.mul_pos (show 0 < 2^x.len by positivity) (Nat.sub_pos_of_lt hax)) hg
    have hH : 10300000 ≤ x.h := hx.2.2.2.2.2.2.2.2.2.1
    have hD : D x < M x := Nat.pow_lt_pow_left (show 10000000 < x.h by omega) (by omega)
    have hd : 0 < D x := by unfold D; positivity
    have ho := offBound (e:=e) hl hq' hq0 hD hd hlen hgrid hn' he.2
    have hh := momentIneq h ho.1 hn' hn hax hw'' hg' ho.2
    exact smallPart hw'' ht (hn.symm ▸ h.lt) hh.1 hh.2 hk hjc hj
end RateObstruction

/- Eleven multipliers and the exact integer test for a separating inequality. -/
namespace RateObstruction
open Staged Staged.Verify

def prices : List (ℕ × ℕ) :=
  [(2,102474500),(29,1853586),(52,383058),(76,636079),(82,660988),
   (97,587845),(101,102505),(114,303544),(117,158120),(121,123934),(125,235392)]

def charge (p : Plan) (d : ℕ) : ℕ :=
  if p.cap ≤ d then 128*p.lo else d*p.k

def bill (p : Plan) : ℕ := (prices.map fun t => t.2 * charge p t.1).sum

def planTest (l a : ℕ) (b : AInfo) (p : Plan) : Bool :=
  p.lo + b.high ≤ 512*l && 512*l ≤ p.hi + b.low &&
  p.cap * p.k ≤ 128*p.lo && route l a b p &&
  3667*(1000000000*b.high + 546063070*p.hi) < 1333*1000000000*p.lo + 3667*bill p

structure Local (x : Row) (p : Plan) : Prop where
  cost : ∀ (j : ℕ) (e : Cell), j ≤ 128 → test x j e = true →
    0 < e.rise ∧ j ≤ p.cap ∧
    128*(L R-L e.rise-T x)+(j:ℝ)*p.k ≤ 0
  budget : (p.cap:ℝ)*p.k ≤ 128*T x
  lo : (p.lo:ℝ) ≤ T x
  sep : 3667*(1000000000*L x.ar + 546063070*T x) <
      1333*1000000000*T x + 3667*(bill p:ℝ)

theorem ofTest {x : Row} {p : Plan} {b : AInfo} (hx : Arithmetic.Check x)
    (ha : aTest x.ar b = true) (ht : planTest x.len x.ar b p = true) :
    Local x p := by
  simp only [planTest,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := ht
  obtain ⟨_,hlo,hhi⟩ := aBounds hx ha
  have h1' := (Nat.cast_le (α:=ℝ)).mpr h1
  have h2' := (Nat.cast_le (α:=ℝ)).mpr h2
  have h3' := (Nat.cast_le (α:=ℝ)).mpr h3
  have h5' := (Nat.cast_lt (α:=ℝ)).mpr h5
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h1' h2' h3' h5'
  have hs : T x = x.len*512 - L x.ar := by rw [T,Lpow,Ltwo]
  have hle : (p.lo:ℝ) ≤ T x := by linarith only [hs,h1',hhi]
  have hle' : T x ≤ p.hi := by linarith only [hs,h2',hlo]
  refine ⟨?_,by linarith only [h3',hle],hle,by linarith only [hhi,hle,hle',h5']⟩
  intro j e hj he
  have hf := getData hx (Bool.and_eq_true_iff.mp he).1
  have hh := fromRoute hx he hj hle' ha h4
  exact ⟨hf.ri,hh.2,by linarith only [hf.rise,hh.1]⟩

def rowTest (ar : ℕ → AInfo) (tab : ℕ → ℕ → Plan) (l : ℕ) : Bool :=
  (List.range 11).all fun a =>
    if 1 ≤ a ∧ 4*a ≤ 3*2^l then planTest l a (ar a) (tab l a) else true
end RateObstruction

/- Finite table. Each entry supplies lo, hi, k, cap, and optional bounds for the sharper test. This covers every allowed pair of length and arity. -/
namespace RateObstruction
open Staged Staged.Verify
def arInfo : ℕ → AInfo
  | 1 => ⟨100000000, [], 0, 0⟩
  | 2 => ⟨23000000, [160644, 168250, 174003, 178532, 182204, 185251, 187826, 190036, 191956, 193643, 195139, 196477, 197682, 198775, 199771, 200684, 201525, 202303, 203026, 203700, 204330, 204922, 205479, 206005, 206502, 206974, 207423, 207851, 208260, 208651, 209026, 209386, 209733, 210067, 210390, 210702, 211004, 211297, 211582, 211859, 212129, 212392, 212649, 212900, 213146, 213387, 213623, 213855, 214083, 214307, 214528, 214746, 214961, 215174, 215385, 215594, 215801, 216006, 216210, 216413, 216615, 216816, 217016, 217216, 217415, 217614, 217813, 218013, 218213, 218414, 218616, 218819, 219023, 219228, 219435, 219644, 219855, 220068, 220284, 220503, 220725, 220950, 221178, 221410, 221646, 221887, 222133, 222384, 222641, 222904, 223173, 223449, 223733, 224025, 224326, 224636, 224956, 225287, 225630, 225985, 226354, 226738, 227138, 227556, 227993, 228451, 228932, 229438, 229971, 230534, 231131, 231765, 232440, 233160, 233931, 234760, 235653, 236619, 237669, 238814, 240069, 241451, 242982, 244688, 246601, 248763, 251226, 254058, 257350, 261222, 265840, 271438, 278356, 287104, 298481, 300000], 512, 512⟩
  | 3 => ⟨9000000, [159068, 164917, 169062, 172183, 174636, 176628, 178287, 179698, 180918, 181989, 182941, 183797, 184574, 185286, 185943, 186554, 187127, 187667, 188179, 188667, 189135, 189586, 190022, 190446, 190861, 191268, 191669, 192066, 192461, 192855, 193250, 193647, 194048, 194455, 194870, 195294, 195730, 196180, 196647, 197133, 197642, 198177, 198743, 199345, 199989, 200682, 201433, 202253, 203155, 204156, 205276, 206544, 207995, 209679, 211662, 214038, 216944, 220588, 225297, 231616, 240522, 253924, 276046, 300000], 811, 812⟩
  | 4 => ⟨4300000, [157109, 161539, 164621, 166920, 168722, 170187, 171413, 172464, 173383, 174200, 174938, 175613, 176238, 176823, 177377, 177906, 178416, 178912, 179399, 179881, 180361, 180844, 181333, 181833, 182347, 182881, 183441, 184032, 184663, 185343, 186084, 186900, 187810, 188840, 190023, 191406, 193056, 195072, 197607, 200907, 205398, 211875, 221995, 239775, 277472, 300000], 1024, 1024⟩
  | 5 => ⟨2250000, [155325, 158581, 160805, 162432, 163681, 164674, 165486, 166164, 166741, 167240, 167676, 168062, 168407, 168718, 169000, 169258, 169495, 169715, 169920, 170112, 170292, 170462, 170623, 170776, 170922, 171062, 171197, 171327, 171453, 171575, 171694, 171810, 171924, 172036, 172146, 172255, 172362, 172469, 172575, 172681, 172787, 172893, 172999, 173106, 173214, 173323, 173434, 173546, 173661, 173778, 173898, 174021, 174148, 174279, 174415, 174556, 174703, 174857, 175019, 175189, 175369, 175560, 175764, 175983, 176218, 176473, 176750, 177053, 177387, 177758, 178173, 178641, 179174, 179789, 180507, 181358, 182384, 183646, 185239, 187313, 190123, 194133, 200282, 210750, 231786, 288771, 300000], 1188, 1189⟩
  | 6 => ⟨1270000, [154091, 156626, 158375, 159667, 160668, 161472, 162136, 162697, 163181, 163604, 163980, 164317, 164623, 164904, 165164, 165407, 165635, 165851, 166057, 166254, 166444, 166629, 166809, 166986, 167161, 167334, 167507, 167680, 167855, 168032, 168212, 168396, 168586, 168782, 168986, 169200, 169425, 169664, 169919, 170193, 170490, 170815, 171173, 171572, 172021, 172533, 173125, 173821, 174654, 175674, 176955, 178619, 180871, 184091, 189057, 197618, 215269, 266013, 300000], 1323, 1324⟩
  | 7 => ⟨750000, [153175, 155199, 156627, 157704, 158556, 159256, 159848, 160360, 160813, 161221, 161594, 161941, 162267, 162578, 162877, 163169, 163457, 163743, 164031, 164324, 164626, 164939, 165268, 165618, 165995, 166406, 166861, 167373, 167958, 168641, 169455, 170453, 171716, 173379, 175683, 179103, 184701, 195360, 221817, 300000], 1437, 1438⟩
  | 8 => ⟨450000, [152318, 153824, 154891, 155693, 156322, 156832, 157255, 157614, 157924, 158195, 158436, 158652, 158848, 159027, 159192, 159346, 159490, 159625, 159753, 159875, 159992, 160105, 160215, 160322, 160426, 160528, 160629, 160729, 160829, 160929, 161029, 161130, 161232, 161336, 161442, 161551, 161664, 161781, 161903, 162030, 162164, 162306, 162457, 162619, 162794, 162984, 163192, 163422, 163678, 163967, 164296, 164676, 165122, 165654, 166303, 167113, 168157, 169555, 171525, 174502, 179478, 189238, 214796, 300000], 1536, 1536⟩
  | 9 => ⟨280000, [151789, 153002, 153891, 154580, 155136, 155600, 155997, 156344, 156653, 156934, 157192, 157433, 157661, 157879, 158090, 158296, 158500, 158703, 158908, 159117, 159333, 159557, 159793, 160045, 160316, 160612, 160940, 161309, 161732, 162225, 162814, 163537, 164452, 165659, 167335, 169830, 173934, 181823, 201841, 296715, 300000], 1623, 1624⟩
  | 10 => ⟨175000, [151265, 152150, 152809, 153323, 153738, 154082, 154374, 154626, 154847, 155044, 155221, 155383, 155532, 155670, 155799, 155921, 156037, 156148, 156254, 156357, 156457, 156556, 156653, 156749, 156845, 156941, 157038, 157136, 157236, 157339, 157445, 157555, 157670, 157791, 157919, 158055, 158201, 158359, 158531, 158721, 158932, 159170, 159441, 159754, 160122, 160563, 161104, 161786, 162675, 163886, 165635, 168374, 173222, 183742, 217935, 300000], 1700, 1701⟩
  | _ => ⟨0, [], 0, 0⟩
def emptyPlan : Plan := ⟨0,0,0,0,none⟩
def table : ℕ → List Plan
  | 1 => [emptyPlan,
     ⟨512,512,256,128,none⟩,
     emptyPlan,
     emptyPlan,
     emptyPlan,
     emptyPlan,
     emptyPlan,
     emptyPlan,
     emptyPlan,
     emptyPlan,
     emptyPlan]
  | 2 => [emptyPlan,
     ⟨1024,1024,512,128,none⟩,
     ⟨512,512,1371,29,some ⟨23000000,12964500,23000000,1085,299,[512,0]⟩⟩,
     ⟨212,213,4310,3,some ⟨9000000,14140500,9000000,1778,87,[512,0]⟩⟩,
     emptyPlan,
     emptyPlan,
     emptyPlan,
     emptyPlan,
     emptyPlan,
     emptyPlan,
     emptyPlan]
  | 3 => [emptyPlan,
     ⟨1536,1536,768,128,none⟩,
     ⟨1024,1024,1189,76,some ⟨23000000,11976333,22844311,1090,413,[731,299,0]⟩⟩,
     ⟨724,725,2348,24,some ⟨9000000,12760333,9000000,1778,200,[778,299,0]⟩⟩,
     ⟨512,512,3840,10,some ⟨4300000,13052830,4300000,2324,113,[795,299,0]⟩⟩,
     ⟨347,348,6167,4,some ⟨2250000,13185020,2250000,2802,66,[803,299,0]⟩⟩,
     ⟨212,213,10615,1,some ⟨1270000,13249204,1270000,3225,36,[806,299,0]⟩⟩,
     emptyPlan,
     emptyPlan,
     emptyPlan,
     emptyPlan]
  | 4 => [emptyPlan,
     ⟨2048,2048,1024,128,none⟩,
     ⟨1536,1536,1424,103,some ⟨17677669,11694241,16347034,1337,464,[912,512,212,0]⟩⟩,
     ⟨1236,1237,2063,52,some ⟨9000000,12070250,9000000,1778,251,[960,512,212,0]⟩⟩,
     ⟨1024,1024,2957,28,some ⟨4300000,12289622,4300000,2324,164,[992,512,212,0]⟩⟩,
     ⟨859,860,3918,17,some ⟨2250000,12388765,2250000,2802,117,[1007,512,212,0]⟩⟩,
     ⟨724,725,4985,11,some ⟨1270000,12436903,1270000,3225,87,[1014,512,212,0]⟩⟩,
     ⟨610,611,6231,7,some ⟨750000,12462640,750000,3614,66,[1018,512,212,0]⟩⟩,
     ⟨512,512,7763,5,some ⟨450000,12477550,450000,3991,50,[1020,512,212,0]⟩⟩,
     ⟨424,425,9672,3,some ⟨280000,12486019,280000,4341,39,[1021,512,212,0]⟩⟩,
     ⟨347,348,12214,2,some ⟨175000,12491257,175000,4689,30,[1022,512,212,0]⟩⟩]
  | 5 => [emptyPlan,
     ⟨2560,2560,1280,128,none⟩,
     ⟨2048,2048,1661,124,some ⟨12500000,11531250,11640504,1588,488,[1069,655,377,164,0]⟩⟩,
     ⟨1748,1749,1977,82,some ⟨9000000,11656200,8756033,1798,276,[1097,660,377,164,0]⟩⟩,
     ⟨1536,1536,2691,51,some ⟨4300000,11831698,4300000,2324,189,[1142,668,377,164,0]⟩⟩,
     ⟨1371,1372,3403,34,some ⟨2250000,11911012,2250000,2802,141,[1164,672,377,164,0]⟩⟩,
     ⟨1236,1237,4100,25,some ⟨1270000,11949522,1270000,3225,111,[1174,674,377,164,0]⟩⟩,
     ⟨1122,1123,4809,19,some ⟨750000,11970112,750000,3614,90,[1180,675,377,164,0]⟩⟩,
     ⟨1024,1024,5558,14,some ⟨450000,11982040,450000,3991,75,[1183,675,377,164,0]⟩⟩,
     ⟨936,937,6338,11,some ⟨280000,11988815,280000,4341,63,[1185,676,377,164,0]⟩⟩,
     ⟨859,860,7183,9,some ⟨175000,11993006,175000,4689,54,[1186,676,377,164,0]⟩⟩]
  | 6 => [emptyPlan,
     ⟨3072,3072,1536,128,none⟩,
     ⟨2560,2560,1813,128,none⟩,
     ⟨2260,2261,2188,101,some ⟨7216878,11434784,6311337,2040,287,[1235,788,512,299,134,0]⟩⟩,
     ⟨2048,2048,2578,75,some ⟨4300000,11526415,4300000,2324,200,[1262,795,512,299,134,0]⟩⟩,
     ⟨1883,1884,3199,54,some ⟨2250000,11592510,2250000,2802,153,[1290,803,512,299,134,0]⟩⟩,
     ⟨1748,1749,3777,41,some ⟨1270000,11624602,1270000,3225,123,[1304,806,512,299,134,0]⟩⟩,
     ⟨1634,1635,4338,33,some ⟨750000,11641760,750000,3614,102,[1312,808,512,299,134,0]⟩⟩,
     ⟨1536,1536,4902,27,some ⟨450000,11651700,450000,3991,87,[1316,809,512,299,134,0]⟩⟩,
     ⟨1448,1449,5457,22,some ⟨280000,11657346,280000,4341,75,[1319,810,512,299,134,0]⟩⟩,
     ⟨1371,1372,6027,19,some ⟨175000,11660838,175000,4689,66,[1320,810,512,299,134,0]⟩⟩]
  | 7 => [emptyPlan,
     ⟨3584,3584,1792,128,none⟩,
     ⟨3072,3072,2069,128,none⟩,
     ⟨2772,2773,2412,117,some ⟨5103103,11286488,4521427,2287,293,[1358,900,620,413,248,113,0]⟩⟩,
     ⟨2560,2560,2638,96,some ⟨4300000,11308355,3675072,2440,206,[1372,905,621,413,248,113,0]⟩⟩,
     ⟨2395,2396,3094,75,some ⟨2250000,11365008,2250000,2802,159,[1396,913,623,413,248,113,0]⟩⟩,
     ⟨2260,2261,3621,59,some ⟨1270000,11392516,1270000,3225,128,[1414,918,624,413,248,113,0]⟩⟩,
     ⟨2146,2147,4119,48,some ⟨750000,11407223,750000,3614,108,[1423,921,624,413,248,113,0]⟩⟩,
     ⟨2048,2048,4612,41,some ⟨450000,11415743,450000,3991,92,[1429,922,625,413,248,113,0]⟩⟩,
     ⟨1960,1961,5084,35,some ⟨280000,11420582,280000,4341,81,[1432,923,625,413,248,113,0]⟩⟩,
     ⟨1883,1884,5561,30,some ⟨175000,11423575,175000,4689,72,[1434,924,625,413,248,113,0]⟩⟩]
  | 8 => [emptyPlan,
     ⟨4096,4096,2048,128,none⟩,
     ⟨3584,3584,2325,128,none⟩,
     ⟨3284,3285,2643,128,some ⟨3608439,11161416,3232958,2534,296,[1467,1000,716,512,347,212,98,0]⟩⟩,
     ⟨3072,3072,2851,111,some ⟨3125000,11173095,2645999,2682,209,[1479,1004,718,512,347,212,98,0]⟩⟩,
     ⟨2907,2908,3041,96,some ⟨2250000,11194382,2230461,2809,161,[1488,1007,719,512,347,212,98,0]⟩⟩,
     ⟨2772,2773,3534,78,some ⟨1270000,11218451,1270000,3225,131,[1508,1014,721,512,347,212,98,0]⟩⟩,
     ⟨2658,2659,4002,65,some ⟨750000,11231320,750000,3614,110,[1519,1018,722,512,347,212,98,0]⟩⟩,
     ⟨2560,2560,4461,55,some ⟨450000,11238775,450000,3991,95,[1526,1020,723,512,347,212,98,0]⟩⟩,
     ⟨2472,2473,4894,48,some ⟨280000,11243009,280000,4341,84,[1529,1021,723,512,347,212,98,0]⟩⟩,
     ⟨2395,2396,5330,43,some ⟨175000,11245628,175000,4689,74,[1532,1022,724,512,347,212,98,0]⟩⟩]
  | 9 => [emptyPlan,
     ⟨4608,4608,2304,128,none⟩,
     ⟨4096,4096,2581,128,none⟩,
     ⟨3796,3797,2878,128,some ⟨2551551,11055133,2308024,2783,298,[1565,1089,803,596,434,299,185,87,0]⟩⟩,
     ⟨3584,3584,3073,123,some ⟨2209708,11062549,1899119,2927,211,[1575,1093,804,597,434,299,185,87,0]⟩⟩,
     ⟨3419,3420,3246,109,some ⟨1976423,11067624,1613508,3048,163,[1582,1096,805,597,434,299,185,87,0]⟩⟩,
     ⟨3284,3285,3478,97,some ⟨1270000,11083068,1270000,3225,133,[1590,1099,806,597,434,299,185,87,0]⟩⟩,
     ⟨3170,3171,3930,82,some ⟨750000,11094506,750000,3614,112,[1603,1104,808,598,434,299,185,87,0]⟩⟩,
     ⟨3072,3072,4369,71,some ⟨450000,11101133,450000,3991,97,[1611,1106,809,598,434,299,185,87,0]⟩⟩,
     ⟨2984,2985,4782,62,some ⟨280000,11104897,280000,4341,85,[1615,1108,810,598,434,299,185,87,0]⟩⟩,
     ⟨2907,2908,5194,55,some ⟨175000,11107225,175000,4689,76,[1618,1109,810,598,434,299,185,87,0]⟩⟩]
  | 10 => [emptyPlan,
     ⟨5120,5120,2560,128,none⟩,
     ⟨4608,4608,2837,128,none⟩,
     ⟨4308,4309,3007,128,none⟩,
     ⟨4096,4096,3303,128,some ⟨1562500,10968994,1360096,3174,211,[1661,1173,882,674,512,377,263,164,77,0]⟩⟩,
     ⟨3931,3932,3465,121,some ⟨1397542,10972244,1160844,3291,164,[1667,1176,883,674,512,377,263,164,77,0]⟩⟩,
     ⟨3796,3797,3613,111,some ⟨1270000,10974761,1011082,3393,133,[1671,1177,884,674,512,377,263,164,77,0]⟩⟩,
     ⟨3682,3683,3882,99,some ⟨750000,10985056,750000,3614,113,[1678,1180,885,675,512,377,263,164,77,0]⟩⟩,
     ⟨3584,3584,4310,86,some ⟨450000,10991020,450000,3991,97,[1687,1183,887,675,512,377,263,164,77,0]⟩⟩,
     ⟨3496,3497,4712,76,some ⟨280000,10994407,280000,4341,86,[1692,1185,887,676,512,377,263,164,77,0]⟩⟩,
     ⟨3419,3420,5111,68,some ⟨175000,10996503,175000,4689,77,[1695,1186,888,676,512,377,263,164,77,0]⟩⟩]
  | 11 => [emptyPlan,
     ⟨5632,5632,2816,128,none⟩,
     ⟨5120,5120,3093,128,none⟩,
     ⟨4820,4821,3263,128,none⟩,
     ⟨4608,4608,3536,128,some ⟨1104854,10889113,972335,3422,212,[1739,1246,953,744,581,447,333,235,148,70,0]⟩⟩,
     ⟨4443,4444,3690,128,some ⟨988211,10891212,833100,3536,164,[1744,1248,954,744,581,447,333,235,148,70,0]⟩⟩,
     ⟨4308,4309,3829,121,some ⟨902109,10892762,728474,3635,134,[1747,1249,955,745,581,447,333,235,148,70,0]⟩⟩,
     ⟨4194,4195,3957,114,some ⟨750000,10895505,645719,3724,113,[1750,1250,955,745,581,447,333,235,148,70,0]⟩⟩,
     ⟨4096,4096,4267,102,some ⟨450000,10900927,450000,3991,98,[1756,1253,956,745,582,447,333,235,148,70,0]⟩⟩,
     ⟨4008,4009,4662,91,some ⟨280000,10904007,280000,4341,86,[1761,1255,958,746,582,447,333,235,148,70,0]⟩⟩,
     ⟨3931,3932,5052,82,some ⟨175000,10905911,175000,4689,77,[1765,1256,958,746,582,447,333,235,148,70,0]⟩⟩]
  | 12 => [emptyPlan,
     ⟨6144,6144,3072,128,none⟩,
     ⟨5632,5632,3349,128,none⟩,
     ⟨5332,5333,3519,128,none⟩,
     ⟨5120,5120,3647,128,none⟩,
     ⟨4955,4956,3923,128,some ⟨698771,10821727,596680,3783,164,[1813,1314,1019,809,645,512,398,299,212,134,64,0]⟩⟩,
     ⟨4820,4821,4055,128,some ⟨637887,10822735,523482,3879,134,[1816,1315,1020,809,645,512,398,299,212,134,64,0]⟩⟩,
     ⟨4706,4707,4177,123,some ⟨590569,10823519,465763,3966,113,[1818,1316,1020,809,645,512,398,299,212,134,64,0]⟩⟩,
     ⟨4608,4608,4293,117,some ⟨450000,10825850,418463,4045,98,[1820,1317,1020,809,646,512,398,299,212,134,64,0]⟩⟩,
     ⟨4520,4521,4627,106,some ⟨280000,10828673,280000,4341,86,[1825,1319,1021,810,646,512,398,299,212,134,64,0]⟩⟩,
     ⟨4443,4444,5013,95,some ⟨175000,10830419,175000,4689,77,[1829,1320,1022,810,646,512,398,299,212,134,64,0]⟩⟩]
  | 13 => [emptyPlan,
     ⟨6656,6656,3328,128,none⟩,
     ⟨6144,6144,3605,128,none⟩,
     ⟨5844,5845,3775,128,none⟩,
     ⟨5632,5632,3903,128,none⟩,
     ⟨5467,5468,4156,128,some ⟨494105,10761647,426640,4030,164,[1877,1375,1079,868,704,570,457,358,271,193,123,59,0]⟩⟩,
     ⟨5332,5333,4283,128,some ⟨451054,10762307,375375,4125,134,[1879,1376,1079,868,704,570,457,358,271,193,123,59,0]⟩⟩,
     ⟨5218,5219,4401,128,some ⟨417595,10762819,334948,4209,113,[1881,1377,1080,869,705,570,457,358,271,193,123,59,0]⟩⟩,
     ⟨5120,5120,4510,125,some ⟨390625,10763232,301967,4286,98,[1882,1377,1080,869,705,570,457,358,271,193,123,59,0]⟩⟩,
     ⟨5032,5033,4613,120,some ⟨280000,10764929,274245,4357,86,[1883,1378,1080,869,705,570,457,358,271,193,123,59,0]⟩⟩,
     ⟨4955,4956,4980,109,some ⟨175000,10766540,175000,4689,77,[1887,1379,1081,869,705,571,457,358,271,193,123,59,0]⟩⟩]
  | 14 => [emptyPlan,
     ⟨7168,7168,3584,128,none⟩,
     ⟨6656,6656,3861,128,none⟩,
     ⟨6356,6357,4031,128,none⟩,
     ⟨6144,6144,4159,128,none⟩,
     ⟨5979,5980,4262,128,none⟩,
     ⟨5844,5845,4518,128,some ⟨318943,10709736,268699,4372,134,[1937,1432,1135,923,759,625,512,413,326,248,178,113,54,0]⟩⟩,
     ⟨5730,5731,4630,128,some ⟨295284,10710073,240360,4454,113,[1938,1432,1135,924,759,625,512,413,326,248,178,113,54,0]⟩⟩,
     ⟨5632,5632,4735,128,some ⟨276213,10710345,217236,4529,98,[1939,1433,1135,924,759,625,512,413,326,248,178,113,54,0]⟩⟩,
     ⟨5544,5545,4833,128,some ⟨260416,10710570,197887,4598,86,[1940,1433,1135,924,759,625,512,413,326,248,178,113,54,0]⟩⟩,
     ⟨5467,5468,4955,123,some ⟨175000,10711787,175000,4689,77,[1941,1434,1136,924,760,625,512,413,326,248,178,113,54,0]⟩⟩]
  | 15 => [emptyPlan,
     ⟨7680,7680,3840,128,none⟩,
     ⟨7168,7168,4117,128,none⟩,
     ⟨6868,6869,4287,128,none⟩,
     ⟨6656,6656,4415,128,none⟩,
     ⟨6491,6492,4518,128,none⟩,
     ⟨6356,6357,4606,128,none⟩,
     ⟨6242,6243,4863,128,some ⟨208797,10663885,172178,4701,113,[1992,1484,1186,975,810,676,562,464,377,299,229,164,105,50,0]⟩⟩,
     ⟨6144,6144,4963,128,some ⟨195312,10664065,155955,4774,98,[1992,1485,1187,975,810,676,562,464,377,299,229,164,105,50,0]⟩⟩,
     ⟨6056,6057,5057,128,some ⟨184142,10664213,142376,4841,86,[1993,1485,1187,975,810,676,562,464,377,299,229,164,105,50,0]⟩⟩,
     ⟨5979,5980,5148,128,some ⟨174692,10664339,130789,4904,77,[1994,1485,1187,975,811,676,562,464,377,299,229,164,105,50,0]⟩⟩]
  | 16 => [emptyPlan,
     ⟨8192,8192,4096,128,none⟩,
     ⟨7680,7680,4373,128,none⟩,
     ⟨7380,7381,4543,128,none⟩,
     ⟨7168,7168,4671,128,none⟩,
     ⟨7003,7004,4774,128,none⟩,
     ⟨6868,6869,4862,128,none⟩,
     ⟨6754,6755,4940,128,none⟩,
     ⟨6656,6656,5196,128,some ⟨138106,10623274,111766,5020,98,[2042,1533,1235,1023,858,724,610,512,424,347,276,212,153,98,47,0]⟩⟩,
     ⟨6568,6569,5287,128,some ⟨130208,10623373,102232,5086,86,[2042,1533,1235,1023,858,724,610,512,424,347,276,212,153,98,47,0]⟩⟩,
     ⟨6491,6492,5374,128,some ⟨123526,10623456,94094,5147,77,[2043,1533,1235,1023,858,724,610,512,424,347,276,212,153,98,47,0]⟩⟩]
  | 17 => [emptyPlan,
     ⟨8704,8704,4352,128,none⟩,
     ⟨8192,8192,4629,128,none⟩,
     ⟨7892,7893,4799,128,none⟩,
     ⟨7680,7680,4927,128,none⟩,
     ⟨7515,7516,5030,128,none⟩,
     ⟨7380,7381,5118,128,none⟩,
     ⟨7266,7267,5196,128,none⟩,
     ⟨7168,7168,5267,128,none⟩,
     ⟨7080,7081,5519,128,some ⟨92071,10587152,73283,5332,86,[2088,1579,1280,1068,903,769,655,556,469,391,321,257,198,143,92,44,0]⟩⟩,
     ⟨7003,7004,5602,128,some ⟨87346,10587208,67566,5392,77,[2089,1579,1280,1068,903,769,655,556,469,391,321,257,198,143,92,44,0]⟩⟩]
  | 18 => [emptyPlan,
     ⟨9216,9216,4608,128,none⟩,
     ⟨8704,8704,4885,128,none⟩,
     ⟨8404,8405,5055,128,none⟩,
     ⟨8192,8192,5183,128,none⟩,
     ⟨8027,8028,5286,128,none⟩,
     ⟨7892,7893,5374,128,none⟩,
     ⟨7778,7779,5452,128,none⟩,
     ⟨7680,7680,5523,128,none⟩,
     ⟨7592,7593,5587,128,none⟩,
     ⟨7515,7516,5647,128,none⟩]
  | 19 => [emptyPlan,
     ⟨9728,9728,4864,128,none⟩,
     ⟨9216,9216,5141,128,none⟩,
     ⟨8916,8917,5311,128,none⟩,
     ⟨8704,8704,5439,128,none⟩,
     ⟨8539,8540,5542,128,none⟩,
     ⟨8404,8405,5630,128,none⟩,
     ⟨8290,8291,5708,128,none⟩,
     ⟨8192,8192,5779,128,none⟩,
     ⟨8104,8105,5843,128,none⟩,
     ⟨8027,8028,5903,128,none⟩]
  | 20 => [emptyPlan,
     ⟨10240,10240,5120,128,none⟩,
     ⟨9728,9728,5397,128,none⟩,
     ⟨9428,9429,5567,128,none⟩,
     ⟨9216,9216,5695,128,none⟩,
     ⟨9051,9052,5798,128,none⟩,
     ⟨8916,8917,5886,128,none⟩,
     ⟨8802,8803,5964,128,none⟩,
     ⟨8704,8704,6035,128,none⟩,
     ⟨8616,8617,6099,128,none⟩,
     ⟨8539,8540,6159,128,none⟩]
  | 21 => [emptyPlan,
     ⟨10752,10752,5376,128,none⟩,
     ⟨10240,10240,5653,128,none⟩,
     ⟨9940,9941,5823,128,none⟩,
     ⟨9728,9728,5951,128,none⟩,
     ⟨9563,9564,6054,128,none⟩,
     ⟨9428,9429,6142,128,none⟩,
     ⟨9314,9315,6220,128,none⟩,
     ⟨9216,9216,6291,128,none⟩,
     ⟨9128,9129,6355,128,none⟩,
     ⟨9051,9052,6415,128,none⟩]
  | 22 => [emptyPlan,
     ⟨11264,11264,5632,128,none⟩,
     ⟨10752,10752,5909,128,none⟩,
     ⟨10452,10453,6079,128,none⟩,
     ⟨10240,10240,6207,128,none⟩,
     ⟨10075,10076,6310,128,none⟩,
     ⟨9940,9941,6398,128,none⟩,
     ⟨9826,9827,6476,128,none⟩,
     ⟨9728,9728,6547,128,none⟩,
     ⟨9640,9641,6611,128,none⟩,
     ⟨9563,9564,6671,128,none⟩]
  | 23 => [emptyPlan,
     ⟨11776,11776,5888,128,none⟩,
     ⟨11264,11264,6165,128,none⟩,
     ⟨10964,10965,6335,128,none⟩,
     ⟨10752,10752,6463,128,none⟩,
     ⟨10587,10588,6566,128,none⟩,
     ⟨10452,10453,6654,128,none⟩,
     ⟨10338,10339,6732,128,none⟩,
     ⟨10240,10240,6803,128,none⟩,
     ⟨10152,10153,6867,128,none⟩,
     ⟨10075,10076,6927,128,none⟩]
  | 24 => [emptyPlan,
     ⟨12288,12288,6144,128,none⟩,
     ⟨11776,11776,6421,128,none⟩,
     ⟨11476,11477,6591,128,none⟩,
     ⟨11264,11264,6719,128,none⟩,
     ⟨11099,11100,6822,128,none⟩,
     ⟨10964,10965,6910,128,none⟩,
     ⟨10850,10851,6988,128,none⟩,
     ⟨10752,10752,7059,128,none⟩,
     ⟨10664,10665,7123,128,none⟩,
     ⟨10587,10588,7183,128,none⟩]
  | 25 => [emptyPlan,
     ⟨12800,12800,6400,128,none⟩,
     ⟨12288,12288,6677,128,none⟩,
     ⟨11988,11989,6847,128,none⟩,
     ⟨11776,11776,6975,128,none⟩,
     ⟨11611,11612,7078,128,none⟩,
     ⟨11476,11477,7166,128,none⟩,
     ⟨11362,11363,7244,128,none⟩,
     ⟨11264,11264,7315,128,none⟩,
     ⟨11176,11177,7379,128,none⟩,
     ⟨11099,11100,7439,128,none⟩]
  | 26 => [emptyPlan,
     ⟨13312,13312,6656,128,none⟩,
     ⟨12800,12800,6933,128,none⟩,
     ⟨12500,12501,7103,128,none⟩,
     ⟨12288,12288,7231,128,none⟩,
     ⟨12123,12124,7334,128,none⟩,
     ⟨11988,11989,7422,128,none⟩,
     ⟨11874,11875,7500,128,none⟩,
     ⟨11776,11776,7571,128,none⟩,
     ⟨11688,11689,7635,128,none⟩,
     ⟨11611,11612,7695,128,none⟩]
  | 27 => [emptyPlan,
     ⟨13824,13824,6912,128,none⟩,
     ⟨13312,13312,7189,128,none⟩,
     ⟨13012,13013,7359,128,none⟩,
     ⟨12800,12800,7487,128,none⟩,
     ⟨12635,12636,7590,128,none⟩,
     ⟨12500,12501,7678,128,none⟩,
     ⟨12386,12387,7756,128,none⟩,
     ⟨12288,12288,7827,128,none⟩,
     ⟨12200,12201,7891,128,none⟩,
     ⟨12123,12124,7951,128,none⟩]
  | 28 => [emptyPlan,
     ⟨14336,14336,7168,128,none⟩,
     ⟨13824,13824,7445,128,none⟩,
     ⟨13524,13525,7615,128,none⟩,
     ⟨13312,13312,7743,128,none⟩,
     ⟨13147,13148,7846,128,none⟩,
     ⟨13012,13013,7934,128,none⟩,
     ⟨12898,12899,8012,128,none⟩,
     ⟨12800,12800,8083,128,none⟩,
     ⟨12712,12713,8147,128,none⟩,
     ⟨12635,12636,8207,128,none⟩]
  | 29 => [emptyPlan,
     ⟨14848,14848,7424,128,none⟩,
     ⟨14336,14336,7701,128,none⟩,
     ⟨14036,14037,7871,128,none⟩,
     ⟨13824,13824,7999,128,none⟩,
     ⟨13659,13660,8102,128,none⟩,
     ⟨13524,13525,8190,128,none⟩,
     ⟨13410,13411,8268,128,none⟩,
     ⟨13312,13312,8339,128,none⟩,
     ⟨13224,13225,8403,128,none⟩,
     ⟨13147,13148,8463,128,none⟩]
  | 30 => [emptyPlan,
     ⟨15360,15360,7680,128,none⟩,
     ⟨14848,14848,7957,128,none⟩,
     ⟨14548,14549,8127,128,none⟩,
     ⟨14336,14336,8255,128,none⟩,
     ⟨14171,14172,8358,128,none⟩,
     ⟨14036,14037,8446,128,none⟩,
     ⟨13922,13923,8524,128,none⟩,
     ⟨13824,13824,8595,128,none⟩,
     ⟨13736,13737,8659,128,none⟩,
     ⟨13659,13660,8719,128,none⟩]
  | 31 => [emptyPlan,
     ⟨15872,15872,7936,128,none⟩,
     ⟨15360,15360,8213,128,none⟩,
     ⟨15060,15061,8383,128,none⟩,
     ⟨14848,14848,8511,128,none⟩,
     ⟨14683,14684,8614,128,none⟩,
     ⟨14548,14549,8702,128,none⟩,
     ⟨14434,14435,8780,128,none⟩,
     ⟨14336,14336,8851,128,none⟩,
     ⟨14248,14249,8915,128,none⟩,
     ⟨14171,14172,8975,128,none⟩]
  | 32 => [emptyPlan,
     ⟨16384,16384,8192,128,none⟩,
     ⟨15872,15872,8469,128,none⟩,
     ⟨15572,15573,8639,128,none⟩,
     ⟨15360,15360,8767,128,none⟩,
     ⟨15195,15196,8870,128,none⟩,
     ⟨15060,15061,8958,128,none⟩,
     ⟨14946,14947,9036,128,none⟩,
     ⟨14848,14848,9107,128,none⟩,
     ⟨14760,14761,9171,128,none⟩,
     ⟨14683,14684,9231,128,none⟩]
  | 33 => [emptyPlan,
     ⟨16896,16896,8448,128,none⟩,
     ⟨16384,16384,8725,128,none⟩,
     ⟨16084,16085,8895,128,none⟩,
     ⟨15872,15872,9023,128,none⟩,
     ⟨15707,15708,9126,128,none⟩,
     ⟨15572,15573,9214,128,none⟩,
     ⟨15458,15459,9292,128,none⟩,
     ⟨15360,15360,9363,128,none⟩,
     ⟨15272,15273,9427,128,none⟩,
     ⟨15195,15196,9487,128,none⟩]
  | 34 => [emptyPlan,
     ⟨17408,17408,8704,128,none⟩,
     ⟨16896,16896,8981,128,none⟩,
     ⟨16596,16597,9151,128,none⟩,
     ⟨16384,16384,9279,128,none⟩,
     ⟨16219,16220,9382,128,none⟩,
     ⟨16084,16085,9470,128,none⟩,
     ⟨15970,15971,9548,128,none⟩,
     ⟨15872,15872,9619,128,none⟩,
     ⟨15784,15785,9683,128,none⟩,
     ⟨15707,15708,9743,128,none⟩]
  | 35 => [emptyPlan,
     ⟨17920,17920,8960,128,none⟩,
     ⟨17408,17408,9237,128,none⟩,
     ⟨17108,17109,9407,128,none⟩,
     ⟨16896,16896,9535,128,none⟩,
     ⟨16731,16732,9638,128,none⟩,
     ⟨16596,16597,9726,128,none⟩,
     ⟨16482,16483,9804,128,none⟩,
     ⟨16384,16384,9875,128,none⟩,
     ⟨16296,16297,9939,128,none⟩,
     ⟨16219,16220,9999,128,none⟩]
  | 36 => [emptyPlan,
     ⟨18432,18432,9216,128,none⟩,
     ⟨17920,17920,9493,128,none⟩,
     ⟨17620,17621,9663,128,none⟩,
     ⟨17408,17408,9791,128,none⟩,
     ⟨17243,17244,9894,128,none⟩,
     ⟨17108,17109,9982,128,none⟩,
     ⟨16994,16995,10060,128,none⟩,
     ⟨16896,16896,10131,128,none⟩,
     ⟨16808,16809,10195,128,none⟩,
     ⟨16731,16732,10255,128,none⟩]
  | 37 => [emptyPlan,
     ⟨18944,18944,9472,128,none⟩,
     ⟨18432,18432,9749,128,none⟩,
     ⟨18132,18133,9919,128,none⟩,
     ⟨17920,17920,10047,128,none⟩,
     ⟨17755,17756,10150,128,none⟩,
     ⟨17620,17621,10238,128,none⟩,
     ⟨17506,17507,10316,128,none⟩,
     ⟨17408,17408,10387,128,none⟩,
     ⟨17320,17321,10451,128,none⟩,
     ⟨17243,17244,10511,128,none⟩]
  | 38 => [emptyPlan,
     ⟨19456,19456,9728,128,none⟩,
     ⟨18944,18944,10005,128,none⟩,
     ⟨18644,18645,10175,128,none⟩,
     ⟨18432,18432,10303,128,none⟩,
     ⟨18267,18268,10406,128,none⟩,
     ⟨18132,18133,10494,128,none⟩,
     ⟨18018,18019,10572,128,none⟩,
     ⟨17920,17920,10643,128,none⟩,
     ⟨17832,17833,10707,128,none⟩,
     ⟨17755,17756,10767,128,none⟩]
  | 39 => [emptyPlan,
     ⟨19968,19968,9984,128,none⟩,
     ⟨19456,19456,10261,128,none⟩,
     ⟨19156,19157,10431,128,none⟩,
     ⟨18944,18944,10559,128,none⟩,
     ⟨18779,18780,10662,128,none⟩,
     ⟨18644,18645,10750,128,none⟩,
     ⟨18530,18531,10828,128,none⟩,
     ⟨18432,18432,10899,128,none⟩,
     ⟨18344,18345,10963,128,none⟩,
     ⟨18267,18268,11023,128,none⟩]
  | 40 => [emptyPlan,
     ⟨20480,20480,10240,128,none⟩,
     ⟨19968,19968,10517,128,none⟩,
     ⟨19668,19669,10687,128,none⟩,
     ⟨19456,19456,10815,128,none⟩,
     ⟨19291,19292,10918,128,none⟩,
     ⟨19156,19157,11006,128,none⟩,
     ⟨19042,19043,11084,128,none⟩,
     ⟨18944,18944,11155,128,none⟩,
     ⟨18856,18857,11219,128,none⟩,
     ⟨18779,18780,11279,128,none⟩]
  | 41 => [emptyPlan,
     ⟨20992,20992,10496,128,none⟩,
     ⟨20480,20480,10773,128,none⟩,
     ⟨20180,20181,10943,128,none⟩,
     ⟨19968,19968,11071,128,none⟩,
     ⟨19803,19804,11174,128,none⟩,
     ⟨19668,19669,11262,128,none⟩,
     ⟨19554,19555,11340,128,none⟩,
     ⟨19456,19456,11411,128,none⟩,
     ⟨19368,19369,11475,128,none⟩,
     ⟨19291,19292,11535,128,none⟩]
  | 42 => [emptyPlan,
     ⟨21504,21504,10752,128,none⟩,
     ⟨20992,20992,11029,128,none⟩,
     ⟨20692,20693,11199,128,none⟩,
     ⟨20480,20480,11327,128,none⟩,
     ⟨20315,20316,11430,128,none⟩,
     ⟨20180,20181,11518,128,none⟩,
     ⟨20066,20067,11596,128,none⟩,
     ⟨19968,19968,11667,128,none⟩,
     ⟨19880,19881,11731,128,none⟩,
     ⟨19803,19804,11791,128,none⟩]
  | 43 => [emptyPlan,
     ⟨22016,22016,11008,128,none⟩,
     ⟨21504,21504,11285,128,none⟩,
     ⟨21204,21205,11455,128,none⟩,
     ⟨20992,20992,11583,128,none⟩,
     ⟨20827,20828,11686,128,none⟩,
     ⟨20692,20693,11774,128,none⟩,
     ⟨20578,20579,11852,128,none⟩,
     ⟨20480,20480,11923,128,none⟩,
     ⟨20392,20393,11987,128,none⟩,
     ⟨20315,20316,12047,128,none⟩]
  | 44 => [emptyPlan,
     ⟨22528,22528,11264,128,none⟩,
     ⟨22016,22016,11541,128,none⟩,
     ⟨21716,21717,11711,128,none⟩,
     ⟨21504,21504,11839,128,none⟩,
     ⟨21339,21340,11942,128,none⟩,
     ⟨21204,21205,12030,128,none⟩,
     ⟨21090,21091,12108,128,none⟩,
     ⟨20992,20992,12179,128,none⟩,
     ⟨20904,20905,12243,128,none⟩,
     ⟨20827,20828,12303,128,none⟩]
  | 45 => [emptyPlan,
     ⟨23040,23040,11520,128,none⟩,
     ⟨22528,22528,11797,128,none⟩,
     ⟨22228,22229,11967,128,none⟩,
     ⟨22016,22016,12095,128,none⟩,
     ⟨21851,21852,12198,128,none⟩,
     ⟨21716,21717,12286,128,none⟩,
     ⟨21602,21603,12364,128,none⟩,
     ⟨21504,21504,12435,128,none⟩,
     ⟨21416,21417,12499,128,none⟩,
     ⟨21339,21340,12559,128,none⟩]
  | 46 => [emptyPlan,
     ⟨23552,23552,11776,128,none⟩,
     ⟨23040,23040,12053,128,none⟩,
     ⟨22740,22741,12223,128,none⟩,
     ⟨22528,22528,12351,128,none⟩,
     ⟨22363,22364,12454,128,none⟩,
     ⟨22228,22229,12542,128,none⟩,
     ⟨22114,22115,12620,128,none⟩,
     ⟨22016,22016,12691,128,none⟩,
     ⟨21928,21929,12755,128,none⟩,
     ⟨21851,21852,12815,128,none⟩]
  | 47 => [emptyPlan,
     ⟨24064,24064,12032,128,none⟩,
     ⟨23552,23552,12309,128,none⟩,
     ⟨23252,23253,12479,128,none⟩,
     ⟨23040,23040,12607,128,none⟩,
     ⟨22875,22876,12710,128,none⟩,
     ⟨22740,22741,12798,128,none⟩,
     ⟨22626,22627,12876,128,none⟩,
     ⟨22528,22528,12947,128,none⟩,
     ⟨22440,22441,13011,128,none⟩,
     ⟨22363,22364,13071,128,none⟩]
  | 48 => [emptyPlan,
     ⟨24576,24576,12288,128,none⟩,
     ⟨24064,24064,12565,128,none⟩,
     ⟨23764,23765,12735,128,none⟩,
     ⟨23552,23552,12863,128,none⟩,
     ⟨23387,23388,12966,128,none⟩,
     ⟨23252,23253,13054,128,none⟩,
     ⟨23138,23139,13132,128,none⟩,
     ⟨23040,23040,13203,128,none⟩,
     ⟨22952,22953,13267,128,none⟩,
     ⟨22875,22876,13327,128,none⟩]
  | 49 => [emptyPlan,
     ⟨25088,25088,12544,128,none⟩,
     ⟨24576,24576,12821,128,none⟩,
     ⟨24276,24277,12991,128,none⟩,
     ⟨24064,24064,13119,128,none⟩,
     ⟨23899,23900,13222,128,none⟩,
     ⟨23764,23765,13310,128,none⟩,
     ⟨23650,23651,13388,128,none⟩,
     ⟨23552,23552,13459,128,none⟩,
     ⟨23464,23465,13523,128,none⟩,
     ⟨23387,23388,13583,128,none⟩]
  | 50 => [emptyPlan,
     ⟨25600,25600,12800,128,none⟩,
     ⟨25088,25088,13077,128,none⟩,
     ⟨24788,24789,13247,128,none⟩,
     ⟨24576,24576,13375,128,none⟩,
     ⟨24411,24412,13478,128,none⟩,
     ⟨24276,24277,13566,128,none⟩,
     ⟨24162,24163,13644,128,none⟩,
     ⟨24064,24064,13715,128,none⟩,
     ⟨23976,23977,13779,128,none⟩,
     ⟨23899,23900,13839,128,none⟩]
  | 51 => [emptyPlan,
     ⟨26112,26112,13056,128,none⟩,
     ⟨25600,25600,13333,128,none⟩,
     ⟨25300,25301,13503,128,none⟩,
     ⟨25088,25088,13631,128,none⟩,
     ⟨24923,24924,13734,128,none⟩,
     ⟨24788,24789,13822,128,none⟩,
     ⟨24674,24675,13900,128,none⟩,
     ⟨24576,24576,13971,128,none⟩,
     ⟨24488,24489,14035,128,none⟩,
     ⟨24411,24412,14095,128,none⟩]
  | 52 => [emptyPlan,
     ⟨26624,26624,13312,128,none⟩,
     ⟨26112,26112,13589,128,none⟩,
     ⟨25812,25813,13759,128,none⟩,
     ⟨25600,25600,13887,128,none⟩,
     ⟨25435,25436,13990,128,none⟩,
     ⟨25300,25301,14078,128,none⟩,
     ⟨25186,25187,14156,128,none⟩,
     ⟨25088,25088,14227,128,none⟩,
     ⟨25000,25001,14291,128,none⟩,
     ⟨24923,24924,14351,128,none⟩]
  | 53 => [emptyPlan,
     ⟨27136,27136,13568,128,none⟩,
     ⟨26624,26624,13845,128,none⟩,
     ⟨26324,26325,14015,128,none⟩,
     ⟨26112,26112,14143,128,none⟩,
     ⟨25947,25948,14246,128,none⟩,
     ⟨25812,25813,14334,128,none⟩,
     ⟨25698,25699,14412,128,none⟩,
     ⟨25600,25600,14483,128,none⟩,
     ⟨25512,25513,14547,128,none⟩,
     ⟨25435,25436,14607,128,none⟩]
  | 54 => [emptyPlan,
     ⟨27648,27648,13824,128,none⟩,
     ⟨27136,27136,14101,128,none⟩,
     ⟨26836,26837,14271,128,none⟩,
     ⟨26624,26624,14399,128,none⟩,
     ⟨26459,26460,14502,128,none⟩,
     ⟨26324,26325,14590,128,none⟩,
     ⟨26210,26211,14668,128,none⟩,
     ⟨26112,26112,14739,128,none⟩,
     ⟨26024,26025,14803,128,none⟩,
     ⟨25947,25948,14863,128,none⟩]
  | 55 => [emptyPlan,
     ⟨28160,28160,14080,128,none⟩,
     ⟨27648,27648,14357,128,none⟩,
     ⟨27348,27349,14527,128,none⟩,
     ⟨27136,27136,14655,128,none⟩,
     ⟨26971,26972,14758,128,none⟩,
     ⟨26836,26837,14846,128,none⟩,
     ⟨26722,26723,14924,128,none⟩,
     ⟨26624,26624,14995,128,none⟩,
     ⟨26536,26537,15059,128,none⟩,
     ⟨26459,26460,15119,128,none⟩]
  | 56 => [emptyPlan,
     ⟨28672,28672,14336,128,none⟩,
     ⟨28160,28160,14613,128,none⟩,
     ⟨27860,27861,14783,128,none⟩,
     ⟨27648,27648,14911,128,none⟩,
     ⟨27483,27484,15014,128,none⟩,
     ⟨27348,27349,15102,128,none⟩,
     ⟨27234,27235,15180,128,none⟩,
     ⟨27136,27136,15251,128,none⟩,
     ⟨27048,27049,15315,128,none⟩,
     ⟨26971,26972,15375,128,none⟩]
  | 57 => [emptyPlan,
     ⟨29184,29184,14592,128,none⟩,
     ⟨28672,28672,14869,128,none⟩,
     ⟨28372,28373,15039,128,none⟩,
     ⟨28160,28160,15167,128,none⟩,
     ⟨27995,27996,15270,128,none⟩,
     ⟨27860,27861,15358,128,none⟩,
     ⟨27746,27747,15436,128,none⟩,
     ⟨27648,27648,15507,128,none⟩,
     ⟨27560,27561,15571,128,none⟩,
     ⟨27483,27484,15631,128,none⟩]
  | 58 => [emptyPlan,
     ⟨29696,29696,14848,128,none⟩,
     ⟨29184,29184,15125,128,none⟩,
     ⟨28884,28885,15295,128,none⟩,
     ⟨28672,28672,15423,128,none⟩,
     ⟨28507,28508,15526,128,none⟩,
     ⟨28372,28373,15614,128,none⟩,
     ⟨28258,28259,15692,128,none⟩,
     ⟨28160,28160,15763,128,none⟩,
     ⟨28072,28073,15827,128,none⟩,
     ⟨27995,27996,15887,128,none⟩]
  | 59 => [emptyPlan,
     ⟨30208,30208,15104,128,none⟩,
     ⟨29696,29696,15381,128,none⟩,
     ⟨29396,29397,15551,128,none⟩,
     ⟨29184,29184,15679,128,none⟩,
     ⟨29019,29020,15782,128,none⟩,
     ⟨28884,28885,15870,128,none⟩,
     ⟨28770,28771,15948,128,none⟩,
     ⟨28672,28672,16019,128,none⟩,
     ⟨28584,28585,16083,128,none⟩,
     ⟨28507,28508,16143,128,none⟩]
  | 60 => [emptyPlan,
     ⟨30720,30720,15360,128,none⟩,
     ⟨30208,30208,15637,128,none⟩,
     ⟨29908,29909,15807,128,none⟩,
     ⟨29696,29696,15935,128,none⟩,
     ⟨29531,29532,16038,128,none⟩,
     ⟨29396,29397,16126,128,none⟩,
     ⟨29282,29283,16204,128,none⟩,
     ⟨29184,29184,16275,128,none⟩,
     ⟨29096,29097,16339,128,none⟩,
     ⟨29019,29020,16399,128,none⟩]
  | 61 => [emptyPlan,
     ⟨31232,31232,15616,128,none⟩,
     ⟨30720,30720,15893,128,none⟩,
     ⟨30420,30421,16063,128,none⟩,
     ⟨30208,30208,16191,128,none⟩,
     ⟨30043,30044,16294,128,none⟩,
     ⟨29908,29909,16382,128,none⟩,
     ⟨29794,29795,16460,128,none⟩,
     ⟨29696,29696,16531,128,none⟩,
     ⟨29608,29609,16595,128,none⟩,
     ⟨29531,29532,16655,128,none⟩]
  | 62 => [emptyPlan,
     ⟨31744,31744,15872,128,none⟩,
     ⟨31232,31232,16149,128,none⟩,
     ⟨30932,30933,16319,128,none⟩,
     ⟨30720,30720,16447,128,none⟩,
     ⟨30555,30556,16550,128,none⟩,
     ⟨30420,30421,16638,128,none⟩,
     ⟨30306,30307,16716,128,none⟩,
     ⟨30208,30208,16787,128,none⟩,
     ⟨30120,30121,16851,128,none⟩,
     ⟨30043,30044,16911,128,none⟩]
  | 63 => [emptyPlan,
     ⟨32256,32256,16128,128,none⟩,
     ⟨31744,31744,16405,128,none⟩,
     ⟨31444,31445,16575,128,none⟩,
     ⟨31232,31232,16703,128,none⟩,
     ⟨31067,31068,16806,128,none⟩,
     ⟨30932,30933,16894,128,none⟩,
     ⟨30818,30819,16972,128,none⟩,
     ⟨30720,30720,17043,128,none⟩,
     ⟨30632,30633,17107,128,none⟩,
     ⟨30555,30556,17167,128,none⟩]
  | 64 => [emptyPlan,
     ⟨32768,32768,16384,128,none⟩,
     ⟨32256,32256,16661,128,none⟩,
     ⟨31956,31957,16831,128,none⟩,
     ⟨31744,31744,16959,128,none⟩,
     ⟨31579,31580,17062,128,none⟩,
     ⟨31444,31445,17150,128,none⟩,
     ⟨31330,31331,17228,128,none⟩,
     ⟨31232,31232,17299,128,none⟩,
     ⟨31144,31145,17363,128,none⟩,
     ⟨31067,31068,17423,128,none⟩]
  | _ => []
def look (l a : ℕ) : Plan := (table l)[a]?.getD emptyPlan

theorem allBase : ((List.range 11).all fun a => a == 0 || aTest a (arInfo a)) = true := by
  decide +kernel

theorem checked1 : rowTest arInfo look 1 = true := by decide +kernel
theorem checked2 : rowTest arInfo look 2 = true := by decide +kernel
theorem checked3 : rowTest arInfo look 3 = true := by decide +kernel
theorem checked4 : rowTest arInfo look 4 = true := by decide +kernel
theorem checked5 : rowTest arInfo look 5 = true := by decide +kernel
theorem checked6 : rowTest arInfo look 6 = true := by decide +kernel
theorem checked7 : rowTest arInfo look 7 = true := by decide +kernel
theorem checked8 : rowTest arInfo look 8 = true := by decide +kernel
theorem checked9 : rowTest arInfo look 9 = true := by decide +kernel
theorem checked10 : rowTest arInfo look 10 = true := by decide +kernel
theorem checked11 : rowTest arInfo look 11 = true := by decide +kernel
theorem checked12 : rowTest arInfo look 12 = true := by decide +kernel
theorem checked13 : rowTest arInfo look 13 = true := by decide +kernel
theorem checked14 : rowTest arInfo look 14 = true := by decide +kernel
theorem checked15 : rowTest arInfo look 15 = true := by decide +kernel
theorem checked16 : rowTest arInfo look 16 = true := by decide +kernel
theorem checked17 : rowTest arInfo look 17 = true := by decide +kernel
theorem checked18 : rowTest arInfo look 18 = true := by decide +kernel
theorem checked19 : rowTest arInfo look 19 = true := by decide +kernel
theorem checked20 : rowTest arInfo look 20 = true := by decide +kernel
theorem checked21 : rowTest arInfo look 21 = true := by decide +kernel
theorem checked22 : rowTest arInfo look 22 = true := by decide +kernel
theorem checked23 : rowTest arInfo look 23 = true := by decide +kernel
theorem checked24 : rowTest arInfo look 24 = true := by decide +kernel
theorem checked25 : rowTest arInfo look 25 = true := by decide +kernel
theorem checked26 : rowTest arInfo look 26 = true := by decide +kernel
theorem checked27 : rowTest arInfo look 27 = true := by decide +kernel
theorem checked28 : rowTest arInfo look 28 = true := by decide +kernel
theorem checked29 : rowTest arInfo look 29 = true := by decide +kernel
theorem checked30 : rowTest arInfo look 30 = true := by decide +kernel
theorem checked31 : rowTest arInfo look 31 = true := by decide +kernel
theorem checked32 : rowTest arInfo look 32 = true := by decide +kernel
theorem checked33 : rowTest arInfo look 33 = true := by decide +kernel
theorem checked34 : rowTest arInfo look 34 = true := by decide +kernel
theorem checked35 : rowTest arInfo look 35 = true := by decide +kernel
theorem checked36 : rowTest arInfo look 36 = true := by decide +kernel
theorem checked37 : rowTest arInfo look 37 = true := by decide +kernel
theorem checked38 : rowTest arInfo look 38 = true := by decide +kernel
theorem checked39 : rowTest arInfo look 39 = true := by decide +kernel
theorem checked40 : rowTest arInfo look 40 = true := by decide +kernel
theorem checked41 : rowTest arInfo look 41 = true := by decide +kernel
theorem checked42 : rowTest arInfo look 42 = true := by decide +kernel
theorem checked43 : rowTest arInfo look 43 = true := by decide +kernel
theorem checked44 : rowTest arInfo look 44 = true := by decide +kernel
theorem checked45 : rowTest arInfo look 45 = true := by decide +kernel
theorem checked46 : rowTest arInfo look 46 = true := by decide +kernel
theorem checked47 : rowTest arInfo look 47 = true := by decide +kernel
theorem checked48 : rowTest arInfo look 48 = true := by decide +kernel
theorem checked49 : rowTest arInfo look 49 = true := by decide +kernel
theorem checked50 : rowTest arInfo look 50 = true := by decide +kernel
theorem checked51 : rowTest arInfo look 51 = true := by decide +kernel
theorem checked52 : rowTest arInfo look 52 = true := by decide +kernel
theorem checked53 : rowTest arInfo look 53 = true := by decide +kernel
theorem checked54 : rowTest arInfo look 54 = true := by decide +kernel
theorem checked55 : rowTest arInfo look 55 = true := by decide +kernel
theorem checked56 : rowTest arInfo look 56 = true := by decide +kernel
theorem checked57 : rowTest arInfo look 57 = true := by decide +kernel
theorem checked58 : rowTest arInfo look 58 = true := by decide +kernel
theorem checked59 : rowTest arInfo look 59 = true := by decide +kernel
theorem checked60 : rowTest arInfo look 60 = true := by decide +kernel
theorem checked61 : rowTest arInfo look 61 = true := by decide +kernel
theorem checked62 : rowTest arInfo look 62 = true := by decide +kernel
theorem checked63 : rowTest arInfo look 63 = true := by decide +kernel
theorem checked64 : rowTest arInfo look 64 = true := by decide +kernel
theorem checked {l : ℕ} (hl : 0 < l) (hu : l ≤ 64) : rowTest arInfo look l = true := by
  by_cases h1 : l = 1
  · exact h1.symm ▸ checked1
  by_cases h2 : l = 2
  · exact h2.symm ▸ checked2
  by_cases h3 : l = 3
  · exact h3.symm ▸ checked3
  by_cases h4 : l = 4
  · exact h4.symm ▸ checked4
  by_cases h5 : l = 5
  · exact h5.symm ▸ checked5
  by_cases h6 : l = 6
  · exact h6.symm ▸ checked6
  by_cases h7 : l = 7
  · exact h7.symm ▸ checked7
  by_cases h8 : l = 8
  · exact h8.symm ▸ checked8
  by_cases h9 : l = 9
  · exact h9.symm ▸ checked9
  by_cases h10 : l = 10
  · exact h10.symm ▸ checked10
  by_cases h11 : l = 11
  · exact h11.symm ▸ checked11
  by_cases h12 : l = 12
  · exact h12.symm ▸ checked12
  by_cases h13 : l = 13
  · exact h13.symm ▸ checked13
  by_cases h14 : l = 14
  · exact h14.symm ▸ checked14
  by_cases h15 : l = 15
  · exact h15.symm ▸ checked15
  by_cases h16 : l = 16
  · exact h16.symm ▸ checked16
  by_cases h17 : l = 17
  · exact h17.symm ▸ checked17
  by_cases h18 : l = 18
  · exact h18.symm ▸ checked18
  by_cases h19 : l = 19
  · exact h19.symm ▸ checked19
  by_cases h20 : l = 20
  · exact h20.symm ▸ checked20
  by_cases h21 : l = 21
  · exact h21.symm ▸ checked21
  by_cases h22 : l = 22
  · exact h22.symm ▸ checked22
  by_cases h23 : l = 23
  · exact h23.symm ▸ checked23
  by_cases h24 : l = 24
  · exact h24.symm ▸ checked24
  by_cases h25 : l = 25
  · exact h25.symm ▸ checked25
  by_cases h26 : l = 26
  · exact h26.symm ▸ checked26
  by_cases h27 : l = 27
  · exact h27.symm ▸ checked27
  by_cases h28 : l = 28
  · exact h28.symm ▸ checked28
  by_cases h29 : l = 29
  · exact h29.symm ▸ checked29
  by_cases h30 : l = 30
  · exact h30.symm ▸ checked30
  by_cases h31 : l = 31
  · exact h31.symm ▸ checked31
  by_cases h32 : l = 32
  · exact h32.symm ▸ checked32
  by_cases h33 : l = 33
  · exact h33.symm ▸ checked33
  by_cases h34 : l = 34
  · exact h34.symm ▸ checked34
  by_cases h35 : l = 35
  · exact h35.symm ▸ checked35
  by_cases h36 : l = 36
  · exact h36.symm ▸ checked36
  by_cases h37 : l = 37
  · exact h37.symm ▸ checked37
  by_cases h38 : l = 38
  · exact h38.symm ▸ checked38
  by_cases h39 : l = 39
  · exact h39.symm ▸ checked39
  by_cases h40 : l = 40
  · exact h40.symm ▸ checked40
  by_cases h41 : l = 41
  · exact h41.symm ▸ checked41
  by_cases h42 : l = 42
  · exact h42.symm ▸ checked42
  by_cases h43 : l = 43
  · exact h43.symm ▸ checked43
  by_cases h44 : l = 44
  · exact h44.symm ▸ checked44
  by_cases h45 : l = 45
  · exact h45.symm ▸ checked45
  by_cases h46 : l = 46
  · exact h46.symm ▸ checked46
  by_cases h47 : l = 47
  · exact h47.symm ▸ checked47
  by_cases h48 : l = 48
  · exact h48.symm ▸ checked48
  by_cases h49 : l = 49
  · exact h49.symm ▸ checked49
  by_cases h50 : l = 50
  · exact h50.symm ▸ checked50
  by_cases h51 : l = 51
  · exact h51.symm ▸ checked51
  by_cases h52 : l = 52
  · exact h52.symm ▸ checked52
  by_cases h53 : l = 53
  · exact h53.symm ▸ checked53
  by_cases h54 : l = 54
  · exact h54.symm ▸ checked54
  by_cases h55 : l = 55
  · exact h55.symm ▸ checked55
  by_cases h56 : l = 56
  · exact h56.symm ▸ checked56
  by_cases h57 : l = 57
  · exact h57.symm ▸ checked57
  by_cases h58 : l = 58
  · exact h58.symm ▸ checked58
  by_cases h59 : l = 59
  · exact h59.symm ▸ checked59
  by_cases h60 : l = 60
  · exact h60.symm ▸ checked60
  by_cases h61 : l = 61
  · exact h61.symm ▸ checked61
  by_cases h62 : l = 62
  · exact h62.symm ▸ checked62
  by_cases h63 : l = 63
  · exact h63.symm ▸ checked63
  by_cases h64 : l = 64
  · exact h64.symm ▸ checked64
  omega
def plan (x : Row) : Plan := look x.len x.ar
theorem localOK (x : Row) (hx : Arithmetic.Check x) : Local x (plan x) := by
  have h := checked hx.1 hx.2.1
  have ha : x.ar ∈ List.range 11 := List.mem_range.mpr (by have := hx.2.2.2.1; omega)
  have hb := List.all_eq_true.mp allBase x.ar ha
  have hp := List.all_eq_true.mp h x.ar ha
  have he : 1 ≤ x.ar ∧ 4*x.ar ≤ 3*2^x.len := ⟨hx.2.2.1,hx.2.2.2.2.1⟩
  simp only [he] at hp
  simp only [Bool.or_eq_true,beq_iff_eq] at hb
  exact ofTest hx (hb.resolve_left (by omega)) hp
end RateObstruction

/- Take logarithms of columnPasses and prove the threshold inequality. The last column handles the case where no index is at most d. -/
namespace RateObstruction
open Staged Staged.Verify

noncomputable def mass (f : Row → ℝ) : List Row → ℝ
  | [] => 0
  | x::xs => x.copies * f x + mass f xs

theorem massApp (f : Row → ℝ) (p q : List Row) :
    mass f (p++q) = mass f p + mass f q := by
  induction p with
  | nil => simp [mass]
  | cons x p ih => rw [List.cons_append,mass,mass,ih,add_assoc]

def Good (xs : List Row) : Prop := ∀ x ∈ xs, Local x (plan x) ∧ 0 < x.ar
lemma goodCons {x : Row} {xs : List Row} (h : Good (x::xs)) :
    (Local x (plan x) ∧ 0 < x.ar) ∧ Good xs := List.forall_mem_cons.mp h

noncomputable def krow (x : Row) : ℝ := (plan x).k
noncomputable def grow (x : Row) : ℝ := L x.ar
noncomputable def debt (d : ℕ) (x : Row) : ℝ := charge (plan x) d
noncomputable def paid (x : Row) : ℝ := bill (plan x)

lemma totals (xs : List Row) (h : Good xs) :
    0 < totalGrowth xs ∧ L (totalGrowth xs) = mass grow xs ∧
    L (2^totalLength xs) = mass T xs + mass grow xs := by
  induction xs with
  | nil => simp [totalGrowth,totalLength,mass,L]
  | cons x xs ih =>
    have hg := goodCons h
    obtain ⟨hp,he,hf⟩ := ih hg.2
    have ha := hg.1.2
    rw [totalGrowth,totalLength,Lmul (pow_pos ha _) hp,Lpow,he,mass,mass]
    refine ⟨by positivity,by rfl,?_⟩
    rw [Lpow, Nat.cast_add,Nat.cast_mul,← add_sub_cancel_right (mass T xs) (mass grow xs),←hf]
    unfold T grow
    rw [Lpow,Lpow]; ring

lemma logPass (j : ℕ) (hj : j ≤ 128) (x : Row) (p : List Row) (es : List Cell)
    (hx : Local x (plan x)) (hp : Good p) (h : pass j x p es = true) :
    0 < num p es ∧ 0 < den p ∧ j ≤ (plan x).cap ∧
    128*(L (den p)-L (num p es)-mass T p) + (j:ℝ)*mass krow p ≤ 0 := by
  induction p generalizing es with
  | nil =>
    rcases es with _|⟨e,_|⟨u,us⟩⟩
    · simp [pass] at h
    · have hh := hx.cost j e hj h
      exact ⟨by simp [num],by simp [den],hh.2.1,by simp [den,num,mass]⟩
    · simp [pass] at h
  | cons r p ih =>
    cases es with
    | nil => simp [pass] at h
    | cons e es =>
      simp only [pass,Bool.and_eq_true] at h
      have hg := goodCons hp
      obtain ⟨hn,hd,hcap,hlog⟩ := ih es hg.2 h.2
      obtain ⟨hr,_,hc⟩ := hg.1.1.cost j e hj h.1
      rw [num,den,Lmul (by positivity) hd,Lmul (by positivity) hn,Lpow,Lpow,mass,mass]
      have he := mul_le_mul_of_nonneg_left hc (show 0 ≤ (r.copies:ℝ) by positivity)
      unfold krow at *
      unfold R at he
      exact ⟨by positivity,by positivity,hcap,by linarith only [hlog,he]⟩

lemma colBound {xs p : List Row} {x : Row} {c : ℕ × List Cell}
    (hg : Good xs) (hp : Good p) (hx : Local x (plan x))
    (hc : columnPasses xs p x c = true) :
    1 ≤ c.1 ∧ c.1 ≤ (plan x).cap ∧
    (c.1:ℝ)*mass krow p + 128*(mass T xs-mass T p) ≤ (c.1:ℝ)*mass T xs := by
  simp only [columnPasses,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hj,hj'⟩,hpass⟩,hineq⟩ := hc
  obtain ⟨hn,hd,hcap,hlog⟩ := logPass _ hj' x p c.2 hx hp hpass
  obtain ⟨hG,he,hf⟩ := totals xs hg
  have hh := Lmono (by positivity) hineq
  rw [Lmul (by positivity) (by positivity),Lmul (by positivity) (by positivity),
    Lpow,Lpow,hf,Lpow,Lpow,he,Nat.cast_sub hj'] at hh
  norm_num only [Nat.cast_ofNat] at hh
  exact ⟨hj,hcap,by linarith only [hlog,hh]⟩

lemma chargeUpper {x : Row} (h : Local x (plan x)) (d : ℕ) :
    debt d x ≤ 128*T x := by
  unfold debt charge
  split
  · push_cast
    linarith only [h.lo]
  · rename_i hn
    have hh := Nat.mul_le_mul_right (plan x).k (le_of_not_ge hn)
    exact (Nat.cast_le.mpr hh).trans (by rw [Nat.cast_mul];exact h.budget)

lemma massUpper (d : ℕ) (xs : List Row) (h : Good xs) :
    mass (debt d) xs ≤ 128*mass T xs ∧ 0 ≤ mass T xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have hg := goodCons h
    obtain ⟨h1,h2⟩ := ih hg.2
    have ht := le_trans (Nat.cast_nonneg _) hg.1.1.lo
    have h3 := mul_le_mul_of_nonneg_left (chargeUpper hg.1.1 d) (show 0 ≤ (x.copies:ℝ) by positivity)
    rw [mass,mass]
    exact ⟨by linarith only [h3,h1],by positivity⟩

lemma threshold (d : ℕ) (ds p xs : List Row) (cs : List (ℕ × List Cell))
    (h : columnsPass ds p xs cs = true) (hg : Good ds) (hds : ds = p ++ xs)
    (hend : xs = [] → mass krow p ≤ mass T ds) :
    (d:ℝ)*mass krow p + mass (debt d) xs ≤ (d:ℝ)*mass T ds := by
  induction xs generalizing p cs with
  | nil =>
    rw [mass,add_zero]
    exact mul_le_mul_of_nonneg_left (hend rfl) (by positivity)
  | cons x xs ih =>
    cases cs with
    | nil => simp [columnsPass] at h
    | cons c cs =>
      simp only [columnsPass,Bool.and_eq_true] at h
      have hp : Good p := fun a ha => hg a (hds.symm ▸ List.mem_append_left _ ha)
      have hx : Good (x::xs) := fun a ha => hg a (hds.symm ▸ List.mem_append_right _ ha)
      have hl := (goodCons hx).1.1
      obtain ⟨hj,hcap,hc⟩ := colBound hg hp hl h.1
      have hj' : (0:ℝ) < c.1 := by exact_mod_cast (show 0 < c.1 from hj)
      have hm : mass T ds = mass T p + mass T (x::xs) := by rw [hds,massApp]
      by_cases hd : (plan x).cap ≤ d
      · obtain ⟨hup,hpos⟩ := massUpper d _ hx
        have hle : mass krow p ≤ mass T ds := by
          apply le_of_mul_le_mul_left _ hj'
          linarith only [hc,hm,hpos]
        have hcd : (c.1:ℝ) ≤ d := by exact_mod_cast hcap.trans hd
        have hmul := mul_le_mul_of_nonneg_right hcd (sub_nonneg.mpr hle)
        linarith only [hmul,hc,hm,hup]
      · have hds' : ds = (p++[x])++xs := by simp [hds]
        have hlast : xs = [] → mass krow (p++[x]) ≤ mass T ds := by
          intro he
          rw [he,mass,mass,add_zero] at hm
          have ha : (c.1:ℝ)*krow x ≤ 128*T x :=
            (mul_le_mul_of_nonneg_right (show (c.1:ℝ) ≤ (plan x).cap by exact_mod_cast hcap)
              (show 0 ≤ krow x from Nat.cast_nonneg _)).trans hl.budget
          have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ (x.copies:ℝ) by positivity)
          rw [massApp,mass,mass,add_zero]
          apply le_of_mul_le_mul_left _ hj'
          linarith only [hm,hb,hc]
        have hi := ih _ _ h.2 hds' hlast
        have he : debt d x = (d:ℝ)*krow x := by simp [debt,charge,hd,krow]
        rw [massApp,mass,mass,add_zero] at hi
        rw [mass,he]
        linarith only [hi]

lemma budgetAll {xs : List Row} {cs : List (ℕ × List Cell)}
    (hg : Good xs) (h : columnsPass xs [] xs cs = true) (d : ℕ) :
    mass (debt d) xs ≤ (d:ℝ)*mass T xs := by
  have hh := threshold d xs [] xs cs h hg rfl (fun he => by rw [he,mass,mass])
  simpa only [mass,mul_zero,zero_add] using hh
end RateObstruction

/- Sum the budgets with the selected weights and apply strict separation. -/
namespace RateObstruction
open Staged Staged.Verify

lemma combine {xs : List Row} {cs : List (ℕ × List Cell)}
    (hg : Good xs) (h : columnsPass xs [] xs cs = true) :
    mass paid xs ≤ 546063070 * mass T xs := by
  have he : ∀ ys : List Row,
      mass paid ys = (prices.map (fun t => (t.2:ℝ)*mass (debt t.1) ys)).sum := by
    intro ys
    induction ys with
    | nil => simp [prices,mass]
    | cons x ys ih =>
      have hh : paid x = (prices.map (fun t => (t.2:ℝ)*debt t.1 x)).sum := by
        unfold paid bill debt
        simp [prices]
      rw [mass,ih,hh,← List.sum_map_mul_left,← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro t _
      rw [mass]; ring
  rw [he]
  have hb : (prices.map (fun t => (t.2:ℝ)*mass (debt t.1) xs)).sum ≤
      (prices.map (fun t => (t.2:ℝ)*t.1*mass T xs)).sum := by
    apply List.sum_le_sum
    intro t _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (budgetAll hg h t.1) (by positivity)
  apply hb.trans
  simp only [prices,List.map,List.sum_cons,List.sum_nil,Nat.cast_ofNat]
  linarith

lemma separation (xs : List Row) (hg : Good xs) :
    3667*(1000000000*mass grow xs+546063070*mass T xs) ≤
        1333*1000000000*mass T xs + 3667*mass paid xs ∧
    (0 < totalLength xs →
    3667*(1000000000*mass grow xs+546063070*mass T xs) <
        1333*1000000000*mass T xs + 3667*mass paid xs) := by
  induction xs with
  | nil => simp [mass,totalLength]
  | cons x xs ih =>
    have h := goodCons hg
    obtain ⟨hle,hlt⟩ := ih h.2
    have hx : 3667*(1000000000*grow x+546063070*T x) <
              1333*1000000000*T x + 3667*paid x := h.1.1.sep
    rw [totalLength,mass,mass,mass]
    have ha := mul_le_mul_of_nonneg_left hx.le (show 0 ≤ (x.copies:ℝ) by positivity)
    constructor
    · linarith only [ha,hle]
    intro hp
    by_cases hc : x.copies = 0
    · rw [hc,mul_zero,zero_add] at hp
      linarith only [ha,hlt hp]
    · have hu := mul_lt_mul_of_pos_left hx (show 0 < (x.copies:ℝ) by positivity)
      linarith only [hu,hle]

theorem impossible : ¬ Staged.AdmitsRate 1333 5000 := by
  rintro ⟨xs,cs,hok,hcol,hlen,_,_,hrate⟩
  have hg : Good xs := fun x hx => ⟨localOK x (hok x hx),(hok x hx).2.2.1⟩
  have hcost := combine hg hcol
  have hsep := (separation xs hg).2 hlen
  have hh := Lmono (by positivity) hrate
  obtain ⟨_,he,hf⟩ := totals xs hg
  rw [Lpow _ 1333,Lpow _ 5000,hf,he,Nat.cast_ofNat,Nat.cast_ofNat] at hh
  linarith only [hh,hsep,hcost]
end RateObstruction

theorem solution : ¬ Staged.AdmitsRate 1333 5000 := RateObstruction.impossible

