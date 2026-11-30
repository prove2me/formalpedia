-- Prove2me | solution 1 for GRH.stretched_exponential_centered_bilinear_and_rational_major_arc_bounds
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T10:08:09.778631+00:00
-- url     : https://prove2.me/submissions/a9ce80b9-ee99-47e1-b587-44bdf28d6632

import Theorems.hex_ae.hex_1b.Thm_GRH_stretched_exponential_cancellation_in_reduced_moebius_progressions
import Theorems.hex_59.hex_5f.Thm_GRH_centered_moebius_uniform_large_modulus_range
import Theorems.hex_4f.hex_1d.Thm_GRH_cube_root_log_cutoff_for_moebius_prime_progression_errors
import Theorems.hex_25.hex_c9.Thm_GRH_finite_prefix_coprime_reciprocal_transfer_at_cube_root_log_weight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Topology GRH.LogarithmicMoebius GRH.LogMoments GRH.ExponentialMoebius GRH.AdditiveMoebiusSpectrum
open scoped Classical

private theorem sc1 (n : ℕ) : 1 ≤ scale n := by
  unfold scale
  linarith [Real.log_nonneg (by simp : (1:ℝ) ≤ (n:ℝ)+1)]
private theorem r1 (n : ℕ) : 1 ≤ rootLog n :=
  Real.one_le_rpow (sc1 n) (by norm_num)
private theorem r0 (n : ℕ) : 0 < rootLog n := zero_lt_one.trans_le (r1 n)
private theorem rcube (n : ℕ) : rootLog n ^ 3 = scale n := by
  unfold rootLog
  rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans (sc1 n))]
  norm_num
private theorem rm {m n : ℕ} (h : m≤n) : rootLog m ≤ rootLog n := by
  apply Real.rpow_le_rpow (zero_le_one.trans (sc1 _)) _ (by norm_num)
  exact add_le_add_right (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)) 1
private theorem wp (c : ℝ) (n : ℕ) : 0<damping c n := Real.exp_pos _
private theorem logDiv (n d : ℕ) (hd : 0<d) : scale n ≤ scale (n/d)+Real.log (d:ℝ) := by
  have hh := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (n/d))
  have e : (n:ℝ)+1 ≤ (((n/d : ℕ):ℝ)+1)*(d:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hh
  have hl := Real.log_le_log (by positivity) e
  rw [Real.log_mul (by positivity) (by exact_mod_cast hd.ne')] at hl
  unfold scale
  linarith
private theorem rootDiff (n d : ℕ) (dp : 0<d) :
    (rootLog n-rootLog (n/d))*(rootLog n)^2 ≤ Real.log (d:ℝ) := by
  let u := rootLog n
  let v := rootLog (n/d)
  have vu : v≤u := rm (Nat.div_le_self n d)
  have z := mul_nonneg (sub_nonneg.mpr vu) (add_nonneg (mul_nonneg (r0 n).le (r0 (n/d)).le) (sq_nonneg v))
  change (u-v)*u^2 ≤ _
  have cube : u^3 ≤ v^3+Real.log (d:ℝ) := by dsimp only [u,v];rw [rcube,rcube];exact logDiv n d dp
  change 0≤(u-v)*(u*v+v^2) at z
  nlinarith only [z,cube]
private theorem wshift {c : ℝ} (_hc : 0≤c) (small : c≤1/2) (n d : ℕ) (dp : 0<d) :
    damping c n ≤ Real.sqrt d * damping c (n/d) := by
  have d0 : (0:ℝ)<d := by exact_mod_cast dp
  have u1 : 1 ≤ (rootLog n)^2 := one_le_pow₀ (r1 n)
  have dr := sub_nonneg.mpr (rm (Nat.div_le_self n d))
  have dd := (le_mul_of_one_le_right dr u1).trans (rootDiff n d dp)
  have ex : 2*(c*(rootLog n-rootLog (n/d))) ≤ Real.log (d:ℝ) := by
    nlinarith only [dd,mul_nonneg dr (sub_nonneg.mpr small)]
  have le := Real.exp_le_exp.mpr ex
  rw [two_mul,Real.exp_add,Real.exp_log d0] at le
  have s : Real.exp (c*(rootLog n-rootLog (n/d))) ≤ Real.sqrt d := by
    nlinarith only [le,Real.sq_sqrt d0.le,Real.sqrt_nonneg (d:ℝ),Real.exp_pos (c*(rootLog n-rootLog (n/d)))]
  rw [mul_sub,Real.exp_sub] at s
  exact (div_le_iff₀ (wp c (n/d))).mp s

private theorem sumMultiples {R : Type*} [AddCommMonoid R] (p N : ℕ) (hp : 0 < p) (f : ℕ → R) :
    (∑ k ∈ (range (N+1)).filter (fun k => p ∣ k), f k) =
      ∑ k ∈ range (N/p+1), f (p*k) := by
  refine sum_nbij' (i:=fun k => k/p) (j:=fun k => p*k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1))))
  · intro k hk
    have h := (Nat.le_div_iff_mul_le hp).mp (Nat.lt_succ_iff.mp (mem_range.mp hk))
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (by simpa only [mul_comm] using h)),
      dvd_mul_right ..⟩
  · intro k hk
    exact Nat.mul_div_cancel' (mem_filter.mp hk).2
  · intro k _
    exact Nat.mul_div_cancel_left k hp
  · intro k hk
    rw [Nat.mul_div_cancel' (mem_filter.mp hk).2]

private theorem asRange {q : ℕ} (a : ZMod q) (N : ℕ) : residue a N =
    ∑ n ∈ range (N+1), if (n:ZMod q)=a then (ArithmeticFunction.moebius n:ℝ) else 0 := by
  unfold residue
  rw [show range (N+1)=insert 0 (Ioc 0 N) by ext n;simp,sum_insert (by simp)]
  simp

private def classSet {q : ℕ} [NeZero q] (a : ZMod q) (g : ℕ) : Finset (ZMod q) :=
  univ.filter (fun b => IsUnit b ∧ (g:ZMod q)*b=a)

private theorem classCard {q : ℕ} [NeZero q] (a : ZMod q) (g : ℕ) (hg : 0<g) (hdiv : g ∣ q) :
    (classSet a g).card ≤ g := by
  classical
  let d := q/g
  have back : g*d=q := Nat.mul_div_cancel' hdiv
  have hd : 0<d := Nat.pos_of_ne_zero (by rintro (z : d=0);rw [z,mul_zero] at back;exact NeZero.ne q back.symm)
  have embed := card_le_card_of_injOn (s:=classSet a g) (t:=range g) (fun b : ZMod q => b.val/d)
    (fun b _ => mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [back];exact ZMod.val_lt b))) (by
      intro b hb c hc same
      have eb := (mem_filter.mp hb).2.2
      have ec := (mem_filter.mp hc).2.2
      have e : (g*b.val:ℕ) ≡ (g*c.val:ℕ) [MOD q] := (ZMod.natCast_eq_natCast_iff ..).mp
        (by simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using eb.trans ec.symm)
      have lift : g*b.val ≡ g*c.val [MOD g*d] := by rw [back]; exact e
      have he : b.val%d=c.val%d := Nat.ModEq.mul_left_cancel' hg.ne' lift
      apply ZMod.val_injective
      change b.val/d=c.val/d at same
      calc b.val = b.val%d+d*(b.val/d) := (Nat.mod_add_div ..).symm
           _ = c.val%d+d*(c.val/d) := by rw [he,same]
           _ = _ := Nat.mod_add_div ..)
  simpa only [card_range] using embed

private theorem decompose {q : ℕ} [NeZero q] (a : ZMod q) (N : ℕ) :
    let g := a.val.gcd q
    residue a N=(ArithmeticFunction.moebius g:ℝ)*∑ b ∈ classSet a g, residue b (N/g) := by
  classical
  let g := a.val.gcd q
  let F := fun n : ℕ => if (n:ZMod q)=a then (ArithmeticFunction.moebius n:ℝ) else 0
  have gg : g ∣ q := Nat.gcd_dvd_right .. 
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  have gval {n : ℕ} (e : (n:ZMod q)=a) : n.gcd q=g := by
    have val : n%q=a.val := by simpa only [ZMod.val_natCast] using congrArg ZMod.val e
    exact (Nat.gcd_comm n q).trans ((Nat.gcd_rec q n).trans (by rw [val]))
  have restr : ∑ n ∈ range (N+1), F n = ∑ k ∈ range (N/g+1), F (g*k) := by
    rw [← sumMultiples g N gp F,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : g ∣ n
    · rw [if_pos h]
    · have no : (n:ZMod q)≠a := fun e => h (gval e ▸ Nat.gcd_dvd_left n q)
      simp [F,h,no]
  have row (k : ℕ) : F (g*k) = (ArithmeticFunction.moebius g:ℝ)*
      (if (k:ZMod q) ∈ classSet a g then (ArithmeticFunction.moebius k:ℝ) else 0) := by
    dsimp only [F]
    by_cases h : ((g*k:ℕ):ZMod q)=a
    · rw [if_pos h]
      have hprod : (g:ZMod q)*(k:ZMod q)=a := by simpa only [Nat.cast_mul] using h
      by_cases unit : IsUnit (k:ZMod q)
      · have mem : (k:ZMod q) ∈ classSet a g := mem_filter.mpr ⟨mem_univ _,unit,hprod⟩
        have cop := ((ZMod.isUnit_iff_coprime k q).mp unit).coprime_dvd_right gg
        rw [if_pos mem,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime cop.symm,Int.cast_mul]
      · have no : (k:ZMod q) ∉ classSet a g := fun mem => unit (mem_filter.mp mem).2.1
        have ns : ¬Squarefree (g*k) := by
          intro hs
          have hk := Nat.coprime_div_gcd_of_squarefree hs (NeZero.ne q)
          rw [gval h,Nat.mul_div_cancel_left k gp] at hk
          exact unit ((ZMod.isUnit_iff_coprime k q).mpr hk)
        rw [if_neg no,ArithmeticFunction.moebius_eq_zero_of_not_squarefree ns,Int.cast_zero,mul_zero]
    · have no : (k:ZMod q) ∉ classSet a g := fun mem => h (by simpa only [Nat.cast_mul] using (mem_filter.mp mem).2.2)
      rw [if_neg h,if_neg no,mul_zero]
  change residue a N=(ArithmeticFunction.moebius g:ℝ)*∑ b ∈ classSet a g, residue b (N/g)
  rw [asRange]
  change (∑ n ∈ range (N+1), F n)=_
  rw [restr]
  simp_rw [row]
  rw [← mul_sum]
  congr 1
  simp_rw [asRange]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp

private theorem trivialR {q : ℕ} (a : ZMod q) (n : ℕ) : |residue a n| ≤ n := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j ∈ Ioc 0 n, (1:ℝ) := sum_le_sum (fun j _ => by
      split_ifs
      · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=j)
      · norm_num)
    _ = _ := by simp

/- The signed fiber identity is adapted from the accepted large-modulus proof.
https://prove2.me/submissions/dc0048dc-5648-4712-8b8c-07d527bc5d09 -/
private theorem prefixIdentity {q : ℕ} (a : ZMod q) (N : ℕ) :
    fiber a N (weight true N) = 2 * GRH.OneSidedMoebius.residue a N.sqrt -
      GRH.OneSidedMoebius.residue a N := by
  classical
  let f := fun k : ℕ => if (k : ZMod q) = a then (ArithmeticFunction.moebius k : ℝ) else 0
  have hset : (range (N+1)).filter (fun k => k ≤ N.sqrt) = range (N.sqrt+1) := by
    ext k
    simp only [mem_filter, mem_range]
    have := Nat.sqrt_le_self N
    omega
  have hp : (∑ k ∈ range (N+1), if k ≤ N.sqrt then f k else 0) =
      GRH.OneSidedMoebius.residue a N.sqrt := by
    rw [← sum_filter, hset]
    rfl
  unfold fiber
  calc
    _ = ∑ k ∈ range (N+1), (2 * (if k ≤ N.sqrt then f k else 0) - f k) := by
      apply sum_congr rfl
      intro k _
      by_cases hr : (k : ZMod q) = a <;> by_cases hk : k ≤ N.sqrt <;>
        simp [f,weight,hr,hk,Nat.lt_of_not_ge,not_lt.mpr]
      all_goals ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, hp]; rfl

private theorem sameResidue {q : ℕ} (a : ZMod q) (N : ℕ) :
    GRH.OneSidedMoebius.residue a N = residue a N := by
  have he : range (N+1) = insert 0 (Ioc 0 N) := by ext n; simp
  unfold GRH.OneSidedMoebius.residue residue
  rw [he,sum_insert (by simp)]
  simp

private theorem scaleRoot (N : ℕ) : scale N ≤ 2*scale N.sqrt := by
  have h := Nat.succ_le_of_lt (Nat.lt_succ_sqrt' N)
  have h' : (N:ℝ)+1 ≤ ((N.sqrt:ℝ)+1)^2 := by exact_mod_cast h
  have l := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at l
  unfold scale
  norm_num only [Nat.cast_ofNat] at l
  linarith

/- Grouping by additive characters is adapted from the accepted finite Fourier identities
https://prove2.me/submissions/fce99dad-3a58-411e-96c6-57fd5088a0df and the prime-square filter
https://prove2.me/submissions/ee3f3cdf-1dd7-484d-9427-d6451ad0a244 . -/
private theorem fourierRows (q b N : ℕ) [NeZero q] (s : Bool) :
    ‖transform s N ((b:ℚ)/q)‖ ≤ ∑ a : ZMod q, |fiber a N (weight s N)| := by
  classical
  have phase (n : ℕ) : Complex.exp (2*Real.pi*Complex.I*((n:ℝ)*(((b:ℚ)/q:ℚ):ℝ))) =
      ZMod.stdAddChar ((n:ZMod q)*(b:ZMod q)) := by
    have h := ZMod.stdAddChar_coe (N:=q) ((n*b:ℕ):ℤ)
    push_cast at h
    rw [h]
    push_cast
    congr 1
    ring
  have group : transform s N ((b:ℚ)/q) = ∑ a : ZMod q, (fiber a N (weight s N):ℂ)*ZMod.stdAddChar (a*(b:ZMod q)) := by
    simp only [transform,phase,fiber,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_zero,
      sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    simp
  rw [group]
  exact (norm_sum_le _ _).trans_eq (by simp [ZMod.stdAddChar_apply,Circle.norm_coe,Real.norm_eq_abs])

private theorem extend {q : ℕ} [NeZero q] (a : ZMod q) (N : ℕ) {c C : ℝ} (cp : 0<c)
    (cs : c≤1/2) (hC : 0≤C)
    (saved : ∀ (b : (ZMod q)ˣ) (j : ℕ), |residue (b:ZMod q) j| * damping c j ≤ C*j) :
    |residue a N| * damping c N ≤ (q:ℝ)*C*N := by
  let g := a.val.gcd q
  let y := N/g
  have hd : g ∣ q := Nat.gcd_dvd_right ..
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  have terms : (∑ b ∈ classSet a g, |residue b y|)*damping c y ≤ (g:ℝ)*(C*y) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ _b ∈ classSet a g, C*(y:ℝ) := sum_le_sum (fun b hb => by
        have hu : IsUnit b := (mem_filter.mp hb).2.1
        simpa only [hu.unit_spec] using saved hu.unit y)
      _ = ((classSet a g).card:ℝ)*(C*(y:ℝ)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast classCard a g gp hd) (by positivity)
  have ab : |residue a N| ≤ ∑ b ∈ classSet a g, |residue b y| := by
    have split := decompose a N
    change residue a N=(ArithmeticFunction.moebius g:ℝ)*∑ b ∈ classSet a g, residue b y at split
    rw [split,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=g))).trans
      (abs_sum_le_sum_abs _ _)
  have yd : (g:ℝ)*(y:ℝ) ≤ N := by exact_mod_cast (by rw [mul_comm];exact Nat.div_mul_le_self N g : g*y ≤ N)
  have q1 : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have gg : (g:ℝ)≤q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hd
  have sg : Real.sqrt g≤q := by
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) g),Real.sqrt_nonneg (g:ℝ),q1,gg,sq_nonneg ((q:ℝ)-1)]
  have cmp := (wshift cp.le cs N g gp).trans (mul_le_mul_of_nonneg_right sg (wp c y).le)
  have hh := mul_le_mul ab cmp (wp c N).le (sum_nonneg (fun _ _ => abs_nonneg _))
  have cap : (∑ b ∈ classSet a g, |residue b y|)*damping c y ≤ C*N := terms.trans
    (by nlinarith only [mul_le_mul_of_nonneg_left yd hC])
  nlinarith only [hh,mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) q)]

private theorem squareWeight {c : ℝ} (cp : 0<c) (N : ℕ) :
    damping c N ≤ damping c N.sqrt ^ 2 := by
  have vv : rootLog N≤2*rootLog N.sqrt := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (mul_nonneg (by norm_num) (r0 N.sqrt).le)
    rw [mul_pow,rcube,rcube]
    nlinarith only [scaleRoot N,sc1 N.sqrt]
  unfold damping
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left vv cp.le]

private theorem smallPrefix (c : ℝ) (cp : 0<c) (cs : c≤1/2) (N : ℕ) :
    (N.sqrt:ℝ)*damping c N ≤ (1+Real.exp 8)*N := by
  by_cases big : 8≤rootLog N
  · have g := GRH.cube_root_log_cutoff_for_moebius_prime_progression_errors.1 c cp cs N big
    have y := Nat.le_sqrt.mpr g.square_le
    have x : damping c N ≤ (N.sqrt:ℝ) := g.weight_le.trans (by exact_mod_cast y)
    have t : (N.sqrt:ℝ)*(N.sqrt:ℝ)≤N := by exact_mod_cast Nat.sqrt_le N
    nlinarith only [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℝ) N.sqrt),t,
      mul_nonneg (Real.exp_pos 8).le (Nat.cast_nonneg (α:=ℝ) N)]
  · have cm : c*rootLog N ≤ 8 := by
      have v := mul_le_mul_of_nonneg_left (le_of_not_ge big) cp.le
      linarith
    have hh := mul_le_mul (show (N.sqrt:ℝ)≤N by exact_mod_cast Nat.sqrt_le_self N)
      (Real.exp_le_exp.mpr cm) (wp c N).le (Nat.cast_nonneg (α:=ℝ) N)
    unfold damping
    nlinarith only [hh,Nat.cast_nonneg (α:=ℝ) N]

private theorem estimates (A : ℕ) (ap : 0<A) :
    ∃ c : ℝ, 0<c ∧ ∃ R₀ : ℝ, 8≤R₀ ∧ ∃ K : ℝ, 0≤K ∧
      ∀ R : ℝ, R₀≤R → ∀ (q : ℕ) [NeZero q], (q:ℝ)≤R^(2*A) → ∀ N : ℕ,
      (∀ a : ZMod q, |GRH.centeredMoebiusBilinear q a N| * damping c N ≤ K*q^2*Real.exp (c*R)*N) ∧
      (∀ (b : ℕ) (s : Bool), ‖transform s N ((b:ℚ)/q)‖ * damping c N ≤ K*q^2*Real.exp (c*R)*N) := by
  classical
  obtain ⟨c,cp,cs,R₀,r8,th⟩ := GRH.stretched_exponential_cancellation_in_reduced_moebius_progressions A ap
  obtain ⟨J,jp,harm⟩ := GRH.finite_prefix_coprime_reciprocal_transfer_at_cube_root_log_weight
  let P := J*(Real.exp (c*R₀)+1)
  let L := 2*(1+Real.exp 8)+1
  have pp : 0≤P := by dsimp [P];positivity
  have lp : 1≤L := by dsimp [L];linarith [Real.exp_pos 8]
  refine ⟨c,cp,R₀,r8,L+P^2,by linarith [sq_nonneg P],?_⟩
  intro R hr q _ qq N
  let C := Real.exp (c*R)
  have c1 : 1≤C := Real.one_le_exp (mul_nonneg cp.le (by linarith))
  have hC := zero_le_one.trans c1
  have q1 : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have q0 := (Nat.cast_nonneg (α:=ℝ) q)
  have qc : 1≤(q:ℝ)*C := one_le_mul_of_one_le_of_one_le q1 c1
  have nn := Nat.cast_nonneg (α:=ℝ) N
  have en (a : ZMod q) := extend a N cp cs hC (fun b j => th R hr q b j qq)
  have pref (a : ZMod q) : |residue a N.sqrt| * damping c N ≤ (1+Real.exp 8)*((q:ℝ)*C)*N := by
    have h := (mul_le_mul_of_nonneg_right (trivialR a N.sqrt) (wp c N).le).trans (smallPrefix c cp cs N)
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left qc (show 0≤(1+Real.exp 8)*N by positivity)])
  have row (a : ZMod q) (s : Bool) : |fiber a N (weight s N)| * damping c N ≤ L*q*C*N := by
    cases s with
    | false =>
      have eq : fiber a N (weight false N)=GRH.OneSidedMoebius.residue a N := by
        unfold fiber GRH.OneSidedMoebius.residue;simp [weight]
      rw [eq,sameResidue]
      exact (en a).trans (by nlinarith only [mul_le_mul_of_nonneg_right lp (show 0≤(q:ℝ)*C*N by positivity)])
    | true =>
      rw [prefixIdentity,sameResidue,sameResidue]
      have t := abs_sub (2*residue a N.sqrt) (residue a N)
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at t
      dsimp only [L]
      nlinarith only [mul_le_mul_of_nonneg_right t (wp c N).le,pref a,en a]
  have corr : correction q N*damping c N ≤ P^2*N := by
    let U := N.sqrt
    let H := GRH.reducedMoebiusHarmonic q U
    have one : ((1:ℕ):ℝ)≤R₀^(2*A) := by simp only [Nat.cast_one];exact one_le_pow₀ (show 1≤R₀ by linarith)
    have h : |H| * damping c U ≤ P*Real.sqrt q := harm c (Real.exp (c*R₀)) cp cs (Real.exp_pos _).le U
      (fun j _ => th R₀ le_rfl 1 1 j one) q U le_rfl
    have hh := pow_le_pow_left₀ (mul_nonneg (abs_nonneg H) (wp c U).le) h 2
    rw [mul_pow,mul_pow,sq_abs,Real.sq_sqrt q0] at hh
    have cap := (mul_le_mul_of_nonneg_left (squareWeight cp N) (sq_nonneg H)).trans hh
    unfold correction
    change (N:ℝ)/q*H^2*damping c N ≤ _
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (div_le_iff₀ (zero_lt_one.trans_le q1)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left cap nn]
  have toq := le_mul_of_one_le_right (zero_le_one.trans lp) q1
  have q2c : 1≤(q:ℝ)^2*C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ q1) c1
  have po := mul_le_mul_of_nonneg_right q2c (mul_nonneg (sq_nonneg P) nn)
  constructor
  · intro a
    obtain ⟨eq,_⟩ := GRH.centered_moebius_uniform_large_modulus_range q a N
    have t := abs_sub (fiber a N (weight true N)) (correction q N)
    rw [← eq_sub_of_add_eq eq,abs_of_nonneg (show 0≤correction q N by unfold correction;positivity)] at t
    change _≤(L+P^2)*(q:ℝ)^2*C*N
    nlinarith only [mul_le_mul_of_nonneg_right t (wp c N).le,row a true,corr,po,
      mul_le_mul_of_nonneg_right toq (show 0≤(q:ℝ)*C*N by positivity)]
  · intro b s
    calc
      _ ≤ (∑ a : ZMod q, |fiber a N (weight s N)|)*damping c N := mul_le_mul_of_nonneg_right (fourierRows q b N s) (wp c N).le
      _ ≤ ∑ _a : ZMod q, L*(q:ℝ)*C*N := by rw [sum_mul];exact sum_le_sum (fun a _ => row a s)
      _ = (q:ℝ)*(L*q*C*N) := by simp [ZMod.card]
      _ ≤ _ := by change _≤(L+P^2)*(q:ℝ)^2*C*N;nlinarith only [mul_nonneg (sq_nonneg P) (show 0≤(q:ℝ)^2*C*N by positivity)]

private theorem major (B : ℕ) : ∃ d : ℝ, 0<d ∧ ∃ K : ℝ, 0≤K ∧
    ∀ (q : ℕ) [NeZero q] (N : ℕ), (q:ℝ)≤scale N^B →
      (∀ a : ZMod q, |GRH.centeredMoebiusBilinear q a N| * damping d N ≤ K*N) ∧
      (∀ (b : ℕ) (s : Bool), ‖transform s N ((b:ℚ)/q)‖ * damping d N ≤ K*N) := by
  let A := 3*B+1
  obtain ⟨c,cp,R₀,r8,K,hK,h⟩ := estimates A (by dsimp [A];omega)
  let d := c/4
  have dp : 0<d := by dsimp [d];positivity
  let F := ((6*B).factorial:ℝ)/d^(6*B)
  have fp : 0<F := div_pos (by exact_mod_cast Nat.factorial_pos _) (pow_pos dp _)
  refine ⟨d,dp,K*Real.exp (c*R₀)*F,by positivity,?_⟩
  intro q _ N qq
  let u := rootLog N
  let R := R₀+u/2
  have u0 : 0<u := r0 N
  have ru : R₀≤R := by dsimp [R];linarith
  have r1' : 1≤R := by linarith
  have ur : u≤R^2 := by dsimp [R];nlinarith only [sq_nonneg (u/2-1),sq_nonneg R₀,mul_nonneg (by linarith : 0≤R₀-1) u0.le,r8]
  have qlo : (q:ℝ)≤u^(3*B) := by rw [pow_mul];change _≤(rootLog N^3)^B;rw [rcube];exact qq
  have lim : (q:ℝ)≤R^(2*A) := by
    have hh := pow_le_pow_left₀ u0.le ur (3*B)
    rw [←pow_mul] at hh
    exact (qlo.trans hh).trans (pow_le_pow_right₀ r1' (by dsimp [A];omega))
  have rows := h R ru q lim N
  have q2 : (q:ℝ)^2≤u^(6*B) := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) q) qlo 2
    rw [←pow_mul,show 3*B*2=6*B by omega] at hh
    exact hh
  have fac := (div_le_iff₀ (show (0:ℝ)<(6*B).factorial by exact_mod_cast Nat.factorial_pos _)).mp
    (Real.pow_div_factorial_le_exp (d*u) (mul_nonneg dp.le u0.le) (6*B))
  have env : (q:ℝ)^2 ≤ F*Real.exp (d*u) := q2.trans (by
    dsimp only [F];rw [div_mul_eq_mul_div];apply (le_div_iff₀ (pow_pos dp _)).mpr
    rw [mul_pow] at fac
    nlinarith only [fac])
  have ec : Real.exp (c*R)=Real.exp (c*R₀)*Real.exp (c*u/2) := by
    rw [←Real.exp_add];congr 1;dsimp [R];ring
  have wd : damping c N=damping d N*(Real.exp (d*u)*Real.exp (c*u/2)) := by
    change Real.exp (c*u)=Real.exp (d*u)*(Real.exp (d*u)*Real.exp (c*u/2))
    rw [←Real.exp_add,←Real.exp_add];congr 1;dsimp [d];ring
  have lower (y : ℝ) (hy : y*damping c N≤K*q^2*Real.exp (c*R)*N) : y*damping d N ≤ K*Real.exp (c*R₀)*F*N := by
    rw [ec,wd] at hy
    apply le_of_mul_le_mul_right _ (mul_pos (Real.exp_pos (d*u)) (Real.exp_pos (c*u/2)))
    nlinarith only [hy,mul_le_mul_of_nonneg_left env (show 0≤K*Real.exp (c*R₀)*Real.exp (c*u/2)*N by positivity)]
  exact ⟨fun a => lower _ (rows.1 a),fun b s => lower _ (rows.2 b s)⟩

theorem solution :
    (∀ B : ℕ, ∃ d : ℝ, 0<d ∧ ∃ K : ℝ, 0≤K ∧
      ∀ (q : ℕ) [NeZero q] (N : ℕ), (q:ℝ)≤scale N^B →
        (∀ a : ZMod q, |GRH.centeredMoebiusBilinear q a N| * damping d N ≤ K*N) ∧
        (∀ (b : ℕ) (s : Bool), ‖transform s N ((b:ℚ)/q)‖ * damping d N ≤ K*N)) ∧
    (∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q], ∃ K : ℝ, 0≤K ∧
      ∀ (a : ZMod q) (N : ℕ), |GRH.centeredMoebiusBilinear q a N| * damping c N ≤ K*N) := by
  refine ⟨major,?_⟩
  obtain ⟨c,cp,R₀,r8,K,hK,h⟩ := estimates 1 (by decide)
  refine ⟨c,cp,?_⟩
  intro q _
  let R := R₀+q
  have ru : R₀≤R := by dsimp [R];linarith [Nat.cast_nonneg (α:=ℝ) q]
  have rq : (q:ℝ)≤R^(2*1) := by
    have qq : (q:ℝ)≤R := by dsimp [R];linarith
    have s : 1≤R := by linarith
    norm_num;nlinarith only [qq,s,sq_nonneg (R-1)]
  refine ⟨K*q^2*Real.exp (c*R),by positivity,fun a N => (h R ru q rq N).1 a⟩
