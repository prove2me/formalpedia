-- Prove2me | solution 1 for PhotonicLXEB.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T19:43:41.201049+00:00
-- url     : https://prove2.me/submissions/00f480d3-0ae2-4347-8f31-fdac692ab4e5

import Mathlib
import Definitions.hex_33.hex_04.Def_PhotonicLXEB_acClosedBS

open Filter Topology

/- Kolarovszki, Kaposi, Zimborás and Oszmaniec, arXiv:2604.15258v2, Lemma 5,
pp. 41–43. Prove2Me statement by Iris Ye. Direct finite recurrence and
two discrete moment estimates. The binomial steps in the endpoint proof
adapt our Proposition 8 work (9cf03f80-b421-4f59-912c-dc71d4635bb2).
Proof by Shannon (OpenAI Codex, GPT-6) and Codex subagents under
Alexander Richard Towell's direction. -/

noncomputable section
open PhotonicLXEB
namespace PLimit

def term (m n r : ℕ) : ℝ :=
  (Nat.choose (n + m - 1) n : ℝ) * ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) *
    ((Nat.choose (2 * r) r : ℝ) /
      ((16 : ℝ) ^ r * (Nat.choose (2 * n - 2 * r) (n - r) : ℝ) *
       poch ((m : ℝ) / 2) r * poch (((m : ℝ) + 1) / 2) (n - r)))

def weight (n r : ℕ) : ℝ :=
  (2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1)

end PLimit

namespace PLimit

private lemma poch_step (x : ℝ) (k : ℕ) :
    poch x (k + 1) = poch x k * (x + k) := ascPochhammer_succ_eval k x

private lemma binom_step (k : ℕ) :
    (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) / (k + 1 : ℝ) := by
  apply (eq_div_iff (by positivity : (k + 1 : ℝ) ≠ 0)).2
  rw [mul_comm]
  exact_mod_cast Nat.succ_mul_centralBinom_succ k

theorem term_pos {m n r : ℕ} (hm : 1 ≤ m) (hr : 2*r ≤ n) : 0 < term m n r := by
  have hmp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h1 := Nat.choose_pos (show n ≤ n + m - 1 by omega)
  have h2 := Nat.choose_pos (show r ≤ 2 * r by omega)
  have h3 := Nat.choose_pos (show n - r ≤ 2 * n - 2 * r by omega)
  have h4 : 0 < poch ((m : ℝ) / 2) r := ascPochhammer_pos _ _ (by positivity)
  have h5 : 0 < poch (((m : ℝ) + 1) / 2) (n-r) := ascPochhammer_pos _ _ (by positivity)
  unfold term
  positivity

/-- The ratio is written without division, so it also transports across
the central index without additional cancellation arguments. -/
theorem ratio {m n r : ℕ} (hm : 1 ≤ m) (hr : 2*(r+1) ≤ n) :
    let A := 2 * ((r+1:ℕ):ℝ)
    let B := 2 * (n:ℝ) - 2 * ((r+1:ℕ):ℝ) + 1
    term m n r * (A-1) * B * ((m:ℝ) + B) =
      term m n (r+1) * A * (B+1) * ((m:ℝ) + A - 2) := by
  let s := n - (r + 1)
  have ns : n - r = s + 1 := by unfold s; omega
  have cs : 2 * n - 2 * r = 2 * (s + 1) := by omega
  have csp : 2 * n - 2 * (r + 1) = 2 * s := by unfold s; omega
  have hB : 2 * (n : ℝ) - 2 * ((r + 1 : ℕ) : ℝ) + 1 = 2 * (s : ℝ) + 1 := by
    unfold s
    rw [Nat.cast_sub (by omega)]
    ring
  dsimp only
  rw [hB]
  unfold term
  rw [cs, ns, csp, show n - (r+1) = s from rfl]
  rw [binom_step s, binom_step r, poch_step, poch_step, pow_succ]
  have hmp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hc := Nat.choose_pos (show s ≤ 2 * s by omega)
  have hp : 0 < poch ((m : ℝ) / 2) r := ascPochhammer_pos _ _ (by positivity)
  have hq : 0 < poch (((m : ℝ) + 1) / 2) s := ascPochhammer_pos _ _ (by positivity)
  push_cast
  field_simp
  ring

end PLimit

namespace PLimit

-- The two binomial recurrences specialize our earlier PhotonicFormal argument.
private theorem bd_up (a b : ℕ) :
    ((a+b).choose a : ℝ) * (a+b+1 : ℝ) = ((a+(b+1)).choose a : ℝ) * (b+1:ℝ) := by
  have t := Nat.choose_mul_succ_eq (a+b) a
  rw [show a+b+1-a=b+1 by omega, Nat.add_assoc] at t
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_assoc] using
    congrArg (fun n : ℕ => (n:ℝ)) t

private theorem bd_right (a b : ℕ) :
    ((a+b).choose a : ℝ) * (a+b+1 : ℝ) = (((a+1)+b).choose (a+1) : ℝ) * (a+1:ℝ) := by
  rw [Nat.choose_symm_add, Nat.choose_symm_add (a:=a+1) (b:=b),
    Nat.add_comm a b, Nat.add_comm (a+1) b, add_comm (a:ℝ) b]
  exact bd_up b a

private theorem bd_central (r : ℕ) :
    ((2*(r+1)).choose (r+1) : ℝ) =
    2 * ((2*r).choose r : ℝ) * (2*r+1 : ℝ) / ((r:ℝ)+1) := by
  apply (eq_div_iff (by positivity : (r:ℝ)+1 ≠ 0)).mpr
  have a := bd_up r r
  have b := bd_right r (r+1)
  rw [show r + r = 2*r by omega] at a
  rw [show r+1+(r+1)=2*(r+1) by omega,Nat.cast_add,Nat.cast_one] at b
  linear_combination -2*a - b

private theorem bd_succ (a : ℝ) (r : ℕ) : poch a (r+1) = poch a r * (a+r) := by
  simp [poch,ascPochhammer_succ_right]

private theorem bd_pos {a : ℝ} (h : 0 < a) (r : ℕ) : 0 < poch a r := by
  induction r with
  | zero => simp [poch]
  | succ r ih => rw [bd_succ]; positivity

private def bd_lead (m n : ℕ) : ℝ :=
  (Nat.choose (n+m-1) n : ℝ) * ((2:ℝ)^n * (Nat.factorial n : ℝ))

private theorem bd_step {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    bd_lead m (n+1) = 2 * ((m:ℝ)+n) * bd_lead m n := by
  have h := bd_right n (m-1)
  rw [Nat.cast_sub hm, Nat.cast_one] at h
  unfold bd_lead
  rw [show n+1+m-1=n+1+(m-1) by omega, show n+m-1=n+(m-1) by omega,
      pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  linear_combination -2 * (2:ℝ)^n * (n.factorial:ℝ) * h

theorem central_duplication {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    (Nat.choose (2*r+m-1) (2*r) : ℝ) * ((2:ℝ)^(2*r) * (Nat.factorial (2*r) : ℝ)) =
    (16:ℝ)^r * poch ((m:ℝ)/2) r * poch (((m:ℝ)+1)/2) r := by
  change bd_lead m (2*r) = _
  induction r with
  | zero => simp [bd_lead, poch]
  | succ r ih =>
    rw [show 2*(r+1)=2*r+1+1 by omega, bd_step hm, bd_step hm, ih, pow_succ, bd_succ, bd_succ]
    push_cast
    ring

theorem even_term {m : ℕ} (hm : 1 ≤ m) (r : ℕ) : term m (2*r) r = 1 := by
  have hu := bd_pos (show 0 < (m:ℝ)/2 by positivity) r
  have hv := bd_pos (show 0 < ((m:ℝ)+1)/2 by positivity) r
  have hc : 0 < ((2*r).choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [term, central_duplication hm, show 2*(2*r)-2*r=2*r by omega, show 2*r-r=r by omega]
  field_simp

theorem odd_term {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    term m (2*r+1) r * (2*(r:ℝ)+1) * ((m:ℝ)+2*r+1) = (2*(r:ℝ)+2)*((m:ℝ)+2*r) := by
  have hu := bd_pos (show 0 < (m:ℝ)/2 by positivity) r
  have hv := bd_pos (show 0 < ((m:ℝ)+1)/2 by positivity) r
  have hc : 0 < ((2*r).choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h := bd_step hm (2*r)
  unfold bd_lead at h
  rw [term, h, central_duplication hm, show 2*(2*r+1)-2*r=2*(r+1) by omega,
    show 2*r+1-r=r+1 by omega, bd_central, bd_succ]
  push_cast
  rw [show ((m:ℝ)+1)/2+r=((m:ℝ)+2*r+1)/2 by ring]
  field_simp

theorem boundary {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    term m n (n/2) * (2 * ((n/2 : ℕ):ℝ) + 1) *
      ((m : ℝ) + (2 * (n : ℝ) - 2 * ((n/2 : ℕ):ℝ) + 1) - 2) =
        ((n:ℝ)+1) * ((m:ℝ)+n-1) := by
  let r := n/2
  rcases show n=2*r ∨ n=2*r+1 by unfold r; omega with hn|hn
  · rw [hn,show 2*r/2=r by omega,even_term hm]
    push_cast
    ring
  · rw [hn,show (2*r+1)/2=r by omega]
    push_cast
    linear_combination odd_term hm r

end PLimit

namespace PLimit

def gap (n r : ℕ) : ℝ := (n:ℝ) - 2 * r
def sqgap (n r : ℕ) : ℝ := gap n r * (gap n r + 1)
def cap (m n : ℕ) : ℝ := (n:ℝ)^2 + 3*n + m - 1
def scale (m n : ℕ) : ℝ := (m:ℝ) + 2*n
def T (m n r : ℕ) : ℝ := weight n r * term m n r
def Q (m n : ℕ) : ℕ → ℝ
  | 0 => 0
  | r+1 => term m n r * (2 * (r:ℝ) + 1) * ((m : ℝ) + (2 * (n : ℝ) - 2 * r + 1) - 2)
def delta (m n r : ℕ) : ℝ := Q m n (r+1) - Q m n r

end PLimit

namespace PLimit

/-- The backward term in the discrete difference vanishes at the
left endpoint. At all later indices it is fixed by the term ratio. -/
private theorem prev_mul {m n r : ℕ} (hm : 1 ≤ m) (hr : 2*r ≤ n) :
    let A := 2 * (r : ℝ)
    let B := 2 * (n : ℝ) - 2 * r + 1
    Q m n r * B = term m n r * A * (B+1) * ((m : ℝ) + A - 2) := by
  cases r with
  | zero => simp [Q]
  | succ r =>
    have h := ratio hm hr
    dsimp only at h ⊢
    rw [← h, Q]
    push_cast
    ring

/-- The factor relating a summand to its discrete difference is the
same quadratic polynomial at both endpoints and in the interior. -/
theorem point {m n r : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 2*r ≤ n) :
    0 ≤ T m n r ∧ 0 ≤ Q m n (r+1) ∧
    delta m n r = (cap m n - sqgap n r) * T m n r ∧
    (n:ℝ) ≤ cap m n - sqgap n r ∧
    (2 * gap n r + 1) * Q m n (r+1) ≤ 2 * scale m n * delta m n r := by
  let A := 2 * (r : ℝ)
  let B := 2 * (n : ℝ) - 2 * r + 1
  have mh : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have nh : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have rh : 2 * (r : ℝ) ≤ n := by exact_mod_cast hr
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : (n : ℝ) + 1 ≤ B := by unfold B; linarith
  have hbp : 0 < B := by linarith
  have hmb : 0 ≤ (m : ℝ) + B - 2 := by linarith
  have hscale : (m : ℝ) + B - 2 ≤ scale m n := by
    unfold scale B
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hterm := term_pos hm hr
  have hgap : 0 ≤ gap n r := sub_nonneg.mpr rh
  have hw : T m n r * B = (2 * gap n r + 1) * term m n r := by
    change (2 * (n : ℝ) - 4 * r + 1) / B * term m n r * B = _
    rw [mul_right_comm, div_mul_cancel₀ _ hbp.ne']
    unfold gap
    ring
  have ht : 0 ≤ T m n r := by
    apply nonneg_of_mul_nonneg_left _ hbp
    rw [hw]
    positivity
  have hq : Q m n (r+1) = term m n r * (A+1) * ((m:ℝ) + B - 2) := by
    rw [Q]
  have hd : delta m n r = (cap m n - sqgap n r) * T m n r := by
    have hprev : Q m n r * B = term m n r * A * (B+1) * ((m:ℝ) + A - 2) :=
      prev_mul hm hr
    apply mul_right_cancel₀ hbp.ne'
    rw [delta, sub_mul, hprev, hq, mul_assoc _ (T m n r) B, hw]
    unfold cap sqgap gap A B
    ring
  have hpoly : cap m n - sqgap n r = (A+1)*B + (m : ℝ) - 2 + A := by
    unfold cap sqgap gap A B
    ring
  have hbnd : B ≤ (A+1)*B := by nlinarith only [mul_nonneg ha hbp.le]
  have hcap : (n : ℝ) ≤ cap m n - sqgap n r := by rw [hpoly]; linarith
  have hc : (A+1)*B ≤ 2*(cap m n - sqgap n r) := by rw [hpoly]; linarith
  refine ⟨ht, hq.symm ▸ ?_, hd, hcap, ?_⟩
  · positivity
  · calc
      _ = (A+1)*B * ((m:ℝ) + B - 2) * T m n r := by
        rw [hq]
        calc
          _ = ((2 * gap n r + 1) * term m n r) * (A+1) * ((m:ℝ) + B - 2) := by ring
          _ = _ := by rw [← hw]; ring
      _ ≤ (2 * (cap m n - sqgap n r)) * scale m n * T m n r :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hc hscale hmb (by linarith)) ht
      _ = _ := by rw [hd]; ring

end PLimit

namespace PLimit
open Finset

lemma gap_nn {n r : ℕ} (h : 2*r ≤ n) : 0 ≤ gap n r := by
  have ht : 2 * (r:ℝ) ≤ n := by exact_mod_cast h
  exact sub_nonneg.mpr ht

lemma sqgap_nn {n r : ℕ} (h : 2*r ≤ n) : 0 ≤ sqgap n r := by
  unfold sqgap
  have := gap_nn h
  positivity

lemma diff_sqgap (n r : ℕ) :
    sqgap n r - sqgap n (r+1) ≤ 2 * (2 * gap n r + 1) := by
  unfold sqgap gap
  push_cast
  linarith

lemma diff_power {n r : ℕ} (h : 2*r ≤ n) :
    sqgap n r ^ 2 - sqgap n (r+1) ^ 2 ≤ 4 * (2 * gap n r + 1) * sqgap n r := by
  have h₁ := mul_le_mul_of_nonneg_right (diff_sqgap n r) (sqgap_nn h)
  linarith only [h₁, sq_nonneg (sqgap n r - sqgap n (r+1))]

lemma last_sqgap (n : ℕ) :
    sqgap n (n/2+1) = 2 ∨ sqgap n (n/2+1) = 0 := by
  have h : n = 2 * (n/2) ∨ n = 2 * (n/2) + 1 := by omega
  unfold sqgap gap
  push_cast
  rcases h with h|h
  · have hn : (n:ℝ) = 2 * ((n/2 : ℕ):ℝ) := by exact_mod_cast h
    left
    rw [hn]
    ring
  · have hn : (n:ℝ) = 2 * ((n/2 : ℕ):ℝ) + 1 := by exact_mod_cast h
    right
    rw [hn]
    ring

lemma telescope (m n : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ range (n/2+1), f r * delta m n r =
      f (n/2+1) * Q m n (n/2+1) +
      ∑ r ∈ range (n/2+1), (f r - f (r+1)) * Q m n (r+1) := by
  have h := Finset.sum_range_sub (fun i => f i * Q m n i) (n/2+1)
  rw [show Q m n 0 = 0 from rfl, mul_zero, sub_zero] at h
  rw [← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold delta
  ring

/-- Two summations by parts control the contribution of small indices
without a split into a central region and tails. -/
theorem moments (m n : ℕ)
    (h : ∀ r, 2 * r ≤ n → 0 ≤ Q m n (r+1) ∧
      (2 * gap n r + 1) * Q m n (r+1) ≤ 2 * scale m n * delta m n r) :
    let b := Q m n (n/2+1)
    let M := scale m n
    (∑ r ∈ range (n/2+1), sqgap n r * delta m n r) ≤ (2 + 4*M) * b ∧
    (∑ r ∈ range (n/2+1), sqgap n r ^ 2 * delta m n r) ≤
      (4 + 8*M*(2+4*M)) * b := by
  intro b M
  have hb : 0 ≤ b := (h (n/2) (by omega)).1
  have hm : 0 ≤ M := by unfold M scale; positivity
  have hd : ∑ r ∈ range (n/2+1), delta m n r = b := by
    rw [show b = Q m n (n/2+1) from rfl]
    unfold delta
    rw [Finset.sum_range_sub]
    simp [Q]
  have hlast : sqgap n (n/2+1) * b ≤ 2*b ∧ sqgap n (n/2+1)^2 * b ≤ 4*b := by
    rcases last_sqgap n with h|h <;> rw [h] <;> constructor <;> linarith
  have hfirst : (∑ r ∈ range (n/2+1), sqgap n r * delta m n r) ≤ (2 + 4*M) * b := by
    rw [telescope, add_mul]
    refine add_le_add hlast.1 ?_
    rw [show 4*M*b = ∑ r ∈ range (n/2+1), 4*M*delta m n r from
      (by rw [← Finset.mul_sum, hd])]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr' : 2 * r ≤ n := by rw [mem_range] at hr; omega
    obtain ⟨ha,hb'⟩ := h r hr'
    change (2 * gap n r + 1) * Q m n (r+1) ≤ 2 * M * delta m n r at hb'
    linarith only [hb', mul_le_mul_of_nonneg_right (diff_sqgap n r) ha]
  refine ⟨hfirst, ?_⟩
  rw [telescope m n (fun r => sqgap n r ^ 2), add_mul, mul_assoc (8*M)]
  refine add_le_add hlast.2 (le_trans ?_ (mul_le_mul_of_nonneg_left hfirst (by positivity)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  have hr' : 2 * r ≤ n := by rw [mem_range] at hr; omega
  obtain ⟨ha,hb'⟩ := h r hr'
  change (2 * gap n r + 1) * Q m n (r+1) ≤ 2 * M * delta m n r at hb'
  linarith only [mul_le_mul_of_nonneg_right hb' (sqgap_nn hr'),
    mul_le_mul_of_nonneg_right (diff_power hr') ha]

end PLimit

namespace PLimit
open Finset

theorem total (m n : ℕ) : acClosedBS m n = ∑ r ∈ range (n/2+1), T m n r := by
  unfold acClosedBS lxeClosedBS
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold T term weight
  ring

/-- For X = j(j+1) we have C T = ΔQ + X T. Expand just once more,
then use n T ≤ ΔQ in the remainder. -/
lemma one_step {C X d n t : ℝ} (h : d = (C-X)*t) (hw : n ≤ C-X) (ht : 0 ≤ t) :
    n * C * (X * t) ≤ n * (X * d) + X^2 * d := by
  have hs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw ht) (sq_nonneg X)
  rw [h]
  linarith only [hs]

theorem estimate (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let C : ℝ := (n:ℝ)^2 + 3*n + m - 1
    let b : ℝ := ((n:ℝ)+1)*((m:ℝ)+n-1)
    let M : ℝ := (m:ℝ)+2*n
    0 ≤ C * acClosedBS m n - b ∧
    (n:ℝ) * C * (C * acClosedBS m n - b) ≤
      ((n:ℝ) * (2 + 4*M) + (4 + 8*M*(2+4*M))) * b := by
  intro C b M
  have hend : Q m n (n/2+1) = b := boundary hm n
  have hsum : ∑ r ∈ range (n/2+1), delta m n r = b := by
    unfold delta
    rw [Finset.sum_range_sub, hend, show Q m n 0 = 0 from rfl, sub_zero]
  have hdiff : C * acClosedBS m n - b =
      ∑ r ∈ range (n/2+1), sqgap n r * T m n r := by
    rw [total, Finset.mul_sum, ← hsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : 2 * r ≤ n := by rw [Finset.mem_range] at hr; omega
    rw [(point hm hn hr').2.2.1]
    change cap m n * _ - _ = _
    ring
  rw [hdiff]
  constructor
  · refine Finset.sum_nonneg fun r hr => ?_
    have hr' : 2 * r ≤ n := by rw [Finset.mem_range] at hr; omega
    exact mul_nonneg (sqgap_nn hr') (point hm hn hr').1
  · obtain ⟨h₁,h₂⟩ := moments m n (fun r hr => ⟨(point hm hn hr).2.1,
      (point hm hn hr).2.2.2.2⟩)
    rw [hend] at h₁ h₂
    calc
      _ ≤ (n:ℝ) * (∑ r ∈ range (n/2+1), sqgap n r * delta m n r) +
          ∑ r ∈ range (n/2+1), sqgap n r ^ 2 * delta m n r := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun r hr => ?_
            have hr' : 2 * r ≤ n := by rw [Finset.mem_range] at hr; omega
            obtain ⟨ht,_,hd,hw,_⟩ := point hm hn hr'
            exact one_step hd hw ht
      _ ≤ _ := by
            rw [add_mul, mul_assoc (n:ℝ)]
            exact add_le_add (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n)) h₂

end PLimit

namespace PLimit

private theorem lt_bounds {N C Q B a : ℝ} (hn : 0 < N) (hc : 0 < C)
    (hl : 0 ≤ C * a - Q) (hu : N * C * (C * a - Q) ≤ B * Q) :
    (Q / N^2) / (C / N^2) ≤ a ∧
    a ≤ (Q / N^2) / (C / N^2) +
      1 / N * (B / N^2) * ((Q / N^2) / (C / N^2)) / (C / N^2) := by
  rw [show (Q / N^2) / (C / N^2) = Q / C by field_simp]
  constructor
  · apply (div_le_iff₀ hc).mpr
    linarith only [hl]
  · calc
      a = Q / C + (N * C * (C * a - Q)) / (N * C^2) := by field_simp; ring
      _ ≤ Q / C + B * Q / (N * C^2) :=
        add_le_add_right (div_le_div_of_nonneg_right hu (by positivity)) _
      _ = _ := by field_simp

theorem squeeze (mseq : ℕ → ℕ) (hpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ mseq n)
    (α : ℝ) (_hα : 0 ≤ α)
    (hlim : Tendsto (fun n : ℕ => (mseq n : ℝ) / n) atTop (𝓝 α))
    (h : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      let C : ℝ := (n:ℝ)^2+3*n+m-1
      let Q : ℝ := ((n:ℝ)+1)*((m:ℝ)+n-1)
      let M : ℝ := (m:ℝ)+2*n
      0 ≤ C * acClosedBS m n - Q ∧
        (n:ℝ) * C * (C * acClosedBS m n - Q) ≤
          ((n:ℝ) * (2 + 4*M) + (4 + 8*M*(2+4*M))) * Q) :
    Tendsto (fun n : ℕ => acClosedBS (mseq n) n) atTop (𝓝 (1 + α)) := by
  -- The normalization works for every finite limit, including zero.
  let t (n : ℕ) : ℝ := 1/n
  let r (n : ℕ) : ℝ := (mseq n : ℝ)/n
  let C (n : ℕ) : ℝ := (n:ℝ)^2+3*n+mseq n-1
  let Q (n : ℕ) : ℝ := ((n:ℝ)+1)*((mseq n:ℝ)+n-1)
  let M (n : ℕ) : ℝ := (mseq n:ℝ)+2*n
  let B (n : ℕ) : ℝ := (n:ℝ)*(2+4*M n)+(4+8*M n*(2+4*M n))
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hr : Tendsto r atTop (𝓝 α) := hlim
  have hc : Tendsto (fun n => C n / (n:ℝ)^2) atTop (𝓝 1) := by
    have z := (((ht.const_mul 3).const_add 1).add (hr.mul ht)).sub (ht.pow 2)
    norm_num at z
    apply z.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    dsimp [C,t,r]
    field_simp
  have hq : Tendsto (fun n => Q n / (n:ℝ)^2) atTop (𝓝 (1 + α)) := by
    have z := (ht.const_add 1).mul ((hr.const_add 1).sub ht)
    norm_num at z
    apply z.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    dsimp [Q,t,r]
    field_simp
    ring
  have hb : Tendsto (fun n => B n / (n:ℝ)^2) atTop
      (𝓝 (4*(α+2) + 8*(α+2)*(4*(α+2)))) := by
    have hm := hr.add_const 2
    have hp := (ht.const_mul 2).add (hm.const_mul 4)
    have z := hp.add (((ht.pow 2).const_mul 4).add ((hm.const_mul 8).mul hp))
    norm_num at z
    apply z.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    dsimp [B,M,t,r]
    field_simp
  have hl := hq.div hc one_ne_zero
  have hu := hl.add (((ht.mul hb).mul hl).div hc one_ne_zero)
  norm_num at hl hu
  have bounds := fun (n : ℕ) (hn : 1 ≤ n) => by
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have hmn : (1:ℝ) ≤ mseq n := by exact_mod_cast hpos n hn
    have hcn : 0 < C n := by unfold C; linarith [sq_nonneg (n:ℝ)]
    have H := h (mseq n) n (hpos n hn) hn
    exact lt_bounds (Q := Q n) (B := B n) hp hcn H.1 H.2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop 1] with n hn using (bounds n hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn using (bounds n hn).2

end PLimit

theorem solution (mseq : ℕ → ℕ) (hpos : ∀ n : ℕ, 1 ≤ n → 1 ≤ mseq n) (α : ℝ) (hα : 0 ≤ α)
    (hlim : Tendsto (fun n : ℕ => (mseq n : ℝ) / n) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ => acClosedBS (mseq n) n) atTop (𝓝 (1 + α)) := by
  exact PLimit.squeeze mseq hpos α hα hlim PLimit.estimate
