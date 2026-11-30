-- Prove2me | solution 1 for GRH.stretched_exponential_cancellation_in_reduced_moebius_progressions
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T09:59:50.593373+00:00
-- url     : https://prove2.me/submissions/d0176b6a-d534-476f-89b8-23e704fdfc84

import Theorems.hex_25.hex_c9.Thm_GRH_finite_prefix_coprime_reciprocal_transfer_at_cube_root_log_weight
import Theorems.hex_9c.hex_09.Thm_GRH_split_moebius_prime_convolution_in_reduced_progressions
import Theorems.hex_4f.hex_1d.Thm_GRH_cube_root_log_cutoff_for_moebius_prime_progression_errors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Topology GRH.LogarithmicMoebius GRH.LogMoments GRH.ExponentialMoebius
open scoped Classical

private theorem sc1 (n : ℕ) : 1 ≤ scale n := by
  unfold scale
  linarith [Real.log_nonneg (by simp : (1:ℝ) ≤ (n:ℝ)+1)]
private theorem r1 (n : ℕ) : 1 ≤ rootLog n :=
  Real.one_le_rpow (sc1 n) (by norm_num)
private theorem rcube (n : ℕ) : rootLog n ^ 3 = scale n := by
  unfold rootLog
  rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans (sc1 n))]
  norm_num
private theorem rm {m n : ℕ} (h : m≤n) : rootLog m ≤ rootLog n := by
  apply Real.rpow_le_rpow (zero_le_one.trans (sc1 _)) _ (by norm_num)
  exact add_le_add_right (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)) 1
private theorem wp (c : ℝ) (n : ℕ) : 0<damping c n := Real.exp_pos _
private theorem wm {c : ℝ} (hc : 0≤c) {m n : ℕ} (h : m≤n) : damping c m ≤ damping c n :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (rm h) hc)
private def evenFactor (q : ℕ) := if 2 ∣ q then 2 else 1

private theorem evenFactor_le (p q : ℕ) : evenFactor q ≤ evenFactor (p*q) := by
  by_cases h : 2 ∣ q
  · simp [evenFactor,h,dvd_mul_of_dvd_right h p]
  · simp only [evenFactor,if_neg h]
    split <;> decide

private theorem totientSquare (q : ℕ) : q ≤ evenFactor q*q.totient^2 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hz : q=0
    · subst q; simp
    by_cases h1 : q=1
    · subst q; decide
    obtain ⟨p,hp,d,rfl⟩ := Nat.exists_prime_and_dvd h1
    have hd : 0<d := Nat.pos_of_ne_zero (by rintro rfl; simp at hz)
    have lt : d<p*d := by simpa only [one_mul] using (Nat.mul_lt_mul_right hd).mpr hp.one_lt
    have h := ih d lt
    by_cases hpdiv : p ∣ d
    · rw [Nat.totient_mul_of_prime_of_dvd hp hpdiv,mul_pow]
      calc
        _ ≤ p*(evenFactor d*d.totient^2) := Nat.mul_le_mul_left p h
        _ ≤ p^2*(evenFactor (p*d)*d.totient^2) := Nat.mul_le_mul
          (by simpa only [pow_two] using Nat.le_mul_of_pos_right p hp.pos)
          (Nat.mul_le_mul_right _ (evenFactor_le p d))
        _ = _ := by ring
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpdiv,mul_pow]
      by_cases h2 : p=2
      · subst p
        simpa [evenFactor,hpdiv] using Nat.mul_le_mul_left 2 h
      · have hp3 : 3≤p := by have := hp.two_le; omega
        have hh : p ≤ (p-1)^2 := by
          calc p ≤ 2*(p-1) := by omega
               _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
        calc
          _ ≤ p*(evenFactor d*d.totient^2) := Nat.mul_le_mul_left p h
          _ ≤ (p-1)^2*(evenFactor (p*d)*d.totient^2) := Nat.mul_le_mul hh
            (Nat.mul_le_mul_right _ (evenFactor_le p d))
          _ = _ := by ring

private theorem phiLower (q : ℕ) : (q:ℝ) ≤ 2*(q.totient:ℝ)^2 := by
  have h : evenFactor q ≤ 2 := by unfold evenFactor; split <;> decide
  exact_mod_cast (totientSquare q).trans (Nat.mul_le_mul_right _ h)

private noncomputable def delta (j : ℕ) : ℝ := Real.log ((j:ℝ)+1)-Real.log (j:ℝ)

private theorem deltaBounds {j : ℕ} (hj : 0<j) : 0≤delta j ∧ (j:ℝ)*delta j≤1 := by
  have p : (0:ℝ)<j := by exact_mod_cast hj
  constructor
  · unfold delta
    exact sub_nonneg.mpr (Real.log_le_log p (by linarith))
  · unfold delta
    rw [← Real.log_div (by positivity) p.ne']
    calc
      _ ≤ (j:ℝ)*(((j:ℝ)+1)/j-1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) p.le
      _ = 1 := by field_simp;ring

private theorem byParts {q : ℕ} (a : ZMod q) (N : ℕ) :
    residue a N * scale N = residueLog a N + residue a N + ∑ j ∈ Ioc 0 N, residue a j*delta j := by
  induction N with
  | zero => simp [residue,residueLog]
  | succ N ih =>
    have hi : Ioc 0 (N+1)=insert (N+1) (Ioc 0 N) := by ext n;simp;omega
    let f : ℝ := if ((N+1:ℕ):ZMod q)=a then (ArithmeticFunction.moebius (N+1):ℝ) else 0
    have m : residue a (N+1)=residue a N+f := by
      unfold residue f;rw [hi,sum_insert (by simp),add_comm]
    have ml : residueLog a (N+1)=residueLog a N+f*Real.log ((N:ℝ)+1) := by
      unfold residueLog f
      rw [hi,sum_insert (by simp),add_comm]
      split_ifs <;> simp
    rw [hi,sum_insert (by simp),m,ml]
    dsimp [scale,delta] at *
    push_cast
    linarith only [ih]

private theorem trivialR {q : ℕ} (a : ZMod q) (n : ℕ) : |residue a n| ≤ n := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ Ioc 0 n, (1:ℝ) := sum_le_sum (fun j _ => by
      split_ifs
      · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=j)
      · norm_num)
    _ = _ := by simp

private theorem abel {q : ℕ} (a : ZMod q) (n : ℕ) (np : 0<n) :
    residue a n*Real.log n = residueLog a n + ∑ j ∈ Ioc 0 (n-1), residue a j*delta j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero np.ne'
  have h := byParts a (m+1)
  have hi : Ioc 0 (m+1)=insert (m+1) (Ioc 0 m) := by ext z;simp;omega
  rw [hi,sum_insert (by simp)] at h
  unfold scale delta at h
  unfold delta
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  linarith only [h]

private theorem abelError {q : ℕ} (a : ZMod q) (c C : ℝ) (cp : 0<c) (hC : 0≤C)
    (N : ℕ) (g : Window c N)
    (ih : ∀ j : ℕ, j<N → |residue a j| * damping c j ≤ C*j) :
    |∑ j ∈ Ioc 0 (N-1), residue a j * delta j| * damping c N ≤ (1+Real.exp 1*C)*N := by
  let D := N/splitPoint N
  let W := damping c N
  let E := Real.exp 1
  have ep : 0<E := Real.exp_pos _
  have wp' : 0<W := wp .. 
  have yp : 1<splitPoint N := g.two_le
  have np : 0<N := by
    have h : 0<splitPoint N*splitPoint N := Nat.mul_pos (by omega) (by omega)
    exact h.trans_le g.square_le
  have dlt : D<N := Nat.div_lt_self np yp
  have small : (D:ℝ)*W ≤ N := (mul_le_mul_of_nonneg_left g.weight_le (Nat.cast_nonneg (α:=ℝ) D)).trans
    (by exact_mod_cast Nat.div_mul_le_self N (splitPoint N))
  have rows (j : ℕ) (hj : j ∈ Ioc 0 (N-1)) :
      |residue a j*delta j| * W ≤ (if j≤D then W else 0)+E*C := by
    obtain ⟨jp,jl⟩ := mem_Ioc.mp hj
    obtain ⟨dz,jd⟩ := deltaBounds jp
    rw [abs_mul,abs_of_nonneg dz]
    by_cases lo : j≤D
    · rw [if_pos lo]
      have h := (mul_le_mul_of_nonneg_right (trivialR a j) dz).trans jd
      exact (mul_le_mul_of_nonneg_right h wp'.le).trans (by nlinarith only [mul_nonneg ep.le hC])
    · rw [if_neg lo,zero_add]
      have cmp := g.near_weight.trans (mul_le_mul_of_nonneg_left (wm cp.le (by omega : D≤j)) ep.le)
      have row := ih j (by omega)
      have v : |residue a j| *W ≤ E*(C*j) := (mul_le_mul_of_nonneg_left cmp (abs_nonneg _)).trans (by
        nlinarith only [mul_le_mul_of_nonneg_left row ep.le])
      nlinarith only [mul_le_mul_of_nonneg_right v dz,mul_le_mul_of_nonneg_left jd (mul_nonneg ep.le hC)]
  have h := sum_le_sum rows
  rw [←sum_mul,sum_add_distrib,←sum_filter] at h
  have eq : (Ioc 0 (N-1)).filter (fun j => j≤D) = Ioc 0 D := by ext j;simp;omega
  rw [eq] at h
  simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at h
  have rr : ((N-1:ℕ):ℝ)≤N := by exact_mod_cast Nat.sub_le N 1
  exact (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) wp'.le).trans
    (by nlinarith only [h,small,mul_le_mul_of_nonneg_right rr (mul_nonneg ep.le hC)])

private theorem weightedStep {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (N : ℕ) (c C P J : ℝ)
    (cp : 0<c) (c1 : 1≤C) (jp : 0≤J) (g : Window c N)
    (near : (∑ d ∈ Ioc 0 (N/splitPoint N), |psi (divided a d : ZMod q) (N/d)-
        (N:ℝ)/d/q.totient|)*damping c N ≤ P*N)
    (hH : |GRH.reducedMoebiusHarmonic q (N/splitPoint N)| *damping c (N/splitPoint N) ≤ J*(C+1)*Real.sqrt q)
    (ih : ∀ j : ℕ, j<N → ∀ b : (ZMod q)ˣ, |residue (b:ZMod q) j| *damping c j ≤ C*j) :
    |residueLog (a:ZMod q) N| * damping c N ≤
      (4*Real.exp 1*J*C + P + 4*Real.exp 1*C*(rootLog N)^2)*N := by
  let Y := splitPoint N
  let D := N/Y
  let W := damping c N
  let E := Real.exp 1
  have ep : 0<E := Real.exp_pos _
  have hC : 0≤C := zero_le_one.trans c1
  have yp : 1<Y := g.two_le
  have y0 : 0<Y := by omega
  have np : 0<N := (Nat.mul_pos y0 y0).trans_le g.square_le
  have main : ((N:ℝ)/q.totient)*|GRH.reducedMoebiusHarmonic q D| *W ≤ 4*E*J*C*N := by
    have sq : Real.sqrt q ≤ 2*(q.totient:ℝ) := by
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) q),phiLower q,Real.sqrt_nonneg (q:ℝ),Nat.cast_nonneg (α:=ℝ) q.totient]
    have ph : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    have h := hH.trans (mul_le_mul_of_nonneg_left sq (mul_nonneg jp (by linarith)))
    have cap : |GRH.reducedMoebiusHarmonic q D| *W ≤ E*(J*(C+1)*(2*q.totient)) :=
      (mul_le_mul_of_nonneg_left g.near_weight (abs_nonneg _)).trans (by
        nlinarith only [mul_le_mul_of_nonneg_left h ep.le])
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (div_le_iff₀ ph).mpr
    nlinarith only [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) N),
      mul_le_mul_of_nonneg_left c1 (show 0≤2*E*J*(N:ℝ)*q.totient by positivity)]
  let tail := fun e : ℕ => ArithmeticFunction.vonMangoldt e*
      (|residue (divided a e : ZMod q) (N/e)|+|residue (divided a e : ZMod q) D|)
  have term (e : ℕ) (he : e ∈ Ioc 0 Y) :
      tail e * W ≤ (2*E*C*N)*(ArithmeticFunction.vonMangoldt e/(e:ℝ)) := by
    obtain ⟨ee,ey⟩ := mem_Ioc.mp he
    by_cases one : e=1
    · subst e;simp [tail]
    have nlt := Nat.div_lt_self np (by omega : 1<e)
    have dm : D≤N/e := Nat.div_le_div_left ey ee
    have row (j : ℕ) (dj : D≤j) (uj : j≤N/e) : |residue (divided a e : ZMod q) j| *W ≤ E*C*((N:ℝ)/e) := by
      have cmp := g.near_weight.trans (mul_le_mul_of_nonneg_left (wm cp.le dj) ep.le)
      have jj : (j:ℝ)≤(N:ℝ)/e := (by exact_mod_cast uj : (j:ℝ)≤((N/e:ℕ):ℝ)).trans Nat.cast_div_le
      have v := (ih j (uj.trans_lt nlt) (divided a e)).trans (mul_le_mul_of_nonneg_left jj hC)
      exact (mul_le_mul_of_nonneg_left cmp (abs_nonneg _)).trans (by
        nlinarith only [mul_le_mul_of_nonneg_left v ep.le])
    have vv := mul_le_mul_of_nonneg_left (add_le_add (row (N/e) dm le_rfl) (row D le_rfl dm))
      (ArithmeticFunction.vonMangoldt_nonneg (n:=e))
    dsimp only [tail]
    simp only [div_eq_mul_inv] at vv ⊢
    nlinarith only [vv]
  have ts := sum_le_sum term
  rw [←sum_mul,←mul_sum] at ts
  have av := (GRH.cube_root_log_cutoff_for_moebius_prime_progression_errors.2.1 Y y0).trans
    (mul_le_mul_of_nonneg_left g.log_upper (by norm_num))
  have tailCap := ts.trans (mul_le_mul_of_nonneg_left av (show 0≤2*E*C*N by positivity))
  have v := mul_le_mul_of_nonneg_right (GRH.split_moebius_prime_convolution_in_reduced_progressions q a N Y y0) (wp c N).le
  change _ ≤ ((N:ℝ)/q.totient * |GRH.reducedMoebiusHarmonic q D| + _ + ∑ e ∈ Ioc 0 Y, tail e)*W at v
  change _*W≤_ at near ⊢
  change _*W≤_ at tailCap
  nlinarith only [v,main,near,tailCap]

theorem solution : ∀ A : ℕ, 0<A → ∃ c : ℝ, 0<c ∧ c≤1/2 ∧ ∃ R₀ : ℝ, 8≤R₀ ∧
    ∀ R : ℝ, R₀≤R → ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (n : ℕ),
      (q:ℝ)≤R^(2*A) → |residue (a:ZMod q) n| * damping c n ≤ Real.exp (c*R)*n := by
  intro A ap
  obtain ⟨c,cp,cs,P,pp,prime⟩ := GRH.cube_root_log_cutoff_for_moebius_prime_progression_errors.2.2 A ap
  obtain ⟨J,jp,harm⟩ := GRH.finite_prefix_coprime_reciprocal_transfer_at_cube_root_log_weight
  let E := Real.exp 1
  let T := 4*E*J+P+5*E+3
  have ep : 0<E := Real.exp_pos _
  have tp : 0≤T := by dsimp [T];positivity
  refine ⟨c,cp,cs,8+4*T,by linarith,?_⟩
  intro R hr
  let C := Real.exp (c*R)
  have r8 : 8≤R := by linarith
  have c1 : 1≤C := Real.one_le_exp (by positivity)
  suffices allN : ∀ n : ℕ, ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ), (q:ℝ)≤R^(2*A) →
      |residue (a:ZMod q) n| *damping c n≤C*n by
    intro q _ a n h;exact allN n q a h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q _ a qq
    let u := rootLog n
    by_cases sm : u≤R
    · have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left sm cp.le)
      exact (mul_le_mul (trivialR (a:ZMod q) n) h (wp c n).le (Nat.cast_nonneg (α:=ℝ) n)).trans_eq (mul_comm ..)
    have ur : R≤u := (lt_of_not_ge sm).le
    have u8 := r8.trans ur
    have g := GRH.cube_root_log_cutoff_for_moebius_prime_progression_errors.1 c cp cs n u8
    let D := n/splitPoint n
    have y2 := g.two_le
    have np : 0<n := (Nat.mul_pos (by omega : 0<splitPoint n) (by omega : 0<splitPoint n)).trans_le g.square_le
    have dn : D<n := Nat.div_lt_self np (by omega)
    have q1 : ((1:ℕ):ℝ)≤R^(2*A) := by
      simp only [Nat.cast_one];exact one_le_pow₀ (show (1:ℝ)≤R by linarith)
    have hh := harm c C cp cs (zero_le_one.trans c1) D (fun j hj => ih j (hj.trans_lt dn) 1 1 q1) q D le_rfl
    have v := weightedStep a n c C P J cp c1 jp g
      (prime q a n u8 (qq.trans (pow_le_pow_left₀ (by linarith) ur _))) hh (fun j hj b => ih j hj q b qq)
    have ab := abelError (a:ZMod q) c C cp (zero_le_one.trans c1) n g (fun j hj => ih j hj q a qq)
    have ln := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast np)
    have h := abs_add_le (residueLog (a:ZMod q) n) (∑ j ∈ Ioc 0 (n-1), residue (a:ZMod q) j*delta j)
    rw [←abel _ _ np,abs_mul,abs_of_nonneg ln] at h
    have lg : scale n ≤ 2+Real.log n := by
      have nx : (n:ℝ)+1≤2*n := by have := (show (1:ℝ)≤n by exact_mod_cast np);linarith
      have l := Real.log_le_log (by positivity) nx
      rw [Real.log_mul (by norm_num) (by exact_mod_cast np.ne')] at l
      unfold scale;linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have u2 : 1≤u^2 := one_le_pow₀ (r1 n)
    have uc : u^3=scale n := rcube n
    have lb : T*(1+u^2) ≤ Real.log n := by
      nlinarith only [lg,uc,tp,mul_nonneg tp (sq_nonneg u),mul_nonneg (by linarith : 0≤u-(8+4*T)) (sq_nonneg u),u2,
        mul_nonneg tp (by linarith : 0≤u^2-1)]
    have lpos : 0<Real.log n := by nlinarith only [uc,lg,u8,u2,mul_nonneg (by linarith : 0≤u-8) (sq_nonneg u)]
    have hC := zero_le_one.trans c1
    have nn := Nat.cast_nonneg (α:=ℝ) n
    have constant : 4*E*J*C+P+4*E*C*u^2+(1+E*C) ≤ C*(T*(1+u^2)) := by
      dsimp only [T]
      nlinarith only [mul_nonneg pp (sub_nonneg.mpr c1),c1,mul_nonneg ep.le hC,
        mul_nonneg (show 0≤C*(4*E*J+P+E+3) by positivity) (sq_nonneg u)]
    apply le_of_mul_le_mul_right _ lpos
    have bound := (mul_le_mul_of_nonneg_left (constant.trans (mul_le_mul_of_nonneg_left lb hC)) nn)
    change _ ≤ (4*E*J*C+P+4*E*C*u^2)*n at v
    change _ ≤ (1+E*C)*n at ab
    nlinarith only [mul_le_mul_of_nonneg_right h (wp c n).le,v,ab,bound]
