-- Prove2me | solution 1 for syracuse_descent_residual_fifteen_after_repeated_growth_runs
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-26T04:57:14.092456+00:00
-- url     : https://prove2.me/submissions/b7d30218-0855-4ff0-a9a5-4f31067fb7a4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_34.hex_91.Def_syracuseBudgetDescent
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Finset.Insert
import Definitions.hex_9b.hex_01.Def_syrFifteenStep15Chunk1
import Definitions.hex_df.hex_13.Def_syrFifteenStep15Chunk2
import Definitions.hex_24.hex_1f.Def_syrFifteenStep15Chunk3
import Definitions.hex_52.hex_bb.Def_syrFifteenStep15Chunk4
import Definitions.hex_59.hex_bf.Def_syrFifteenStep15Chunk5
import Definitions.hex_ad.hex_28.Def_syrFifteenStep15Chunk6
import Definitions.hex_bf.hex_35.Def_syrFifteenStep15Chunk7
import Definitions.hex_0f.hex_80.Def_syrFifteenStep15Chunk8
import Definitions.hex_46.hex_b5.Def_syrFifteenStep15Chunk9
import Definitions.hex_7e.hex_6c.Def_syrFifteenStep15Chunk10
import Definitions.hex_b7.hex_e9.Def_syrFifteenStep15Chunk11
import Definitions.hex_ee.hex_26.Def_syrFifteenStep15Chunk12
import Definitions.hex_35.hex_0c.Def_syrFifteenStep15Chunk13
import Definitions.hex_d9.hex_d5.Def_syrFifteenStep15Chunk14
import Definitions.hex_a4.hex_0c.Def_syrFifteenStep15Chunk15
import Definitions.hex_91.hex_47.Def_syrFifteenStep15Chunk16
import Definitions.hex_d4.hex_32.Def_syrFifteenStep16Chunk1
import Definitions.hex_cd.hex_ed.Def_syrFifteenStep16Chunk2
import Definitions.hex_f0.hex_70.Def_syrFifteenStep16Chunk3
import Definitions.hex_82.hex_97.Def_syrFifteenStep16Chunk4
import Definitions.hex_ee.hex_aa.Def_syrFifteenStep16Chunk5
import Definitions.hex_de.hex_ae.Def_syrFifteenStep16Chunk6
import Definitions.hex_33.hex_53.Def_syrFifteenStep16Chunk7
import Definitions.hex_fc.hex_82.Def_syrFifteenStep16Chunk8
import Definitions.hex_7b.hex_f2.Def_syrFifteenStep16Chunk9
import Definitions.hex_7b.hex_e9.Def_syrFifteenStep16Chunk10
import Definitions.hex_72.hex_ca.Def_syrFifteenStep16Chunk11
import Definitions.hex_0d.hex_14.Def_syrFifteenStep16Chunk12
import Definitions.hex_1a.hex_c8.Def_syrFifteenStep16Chunk13
import Definitions.hex_20.hex_78.Def_syrFifteenStep16Chunk14
import Definitions.hex_e5.hex_93.Def_syrFifteenStep16Chunk15
import Definitions.hex_5b.hex_03.Def_syrFifteenStep16Chunk16
import Definitions.hex_29.hex_90.Def_syrFifteenStep16Chunk17
import Definitions.hex_6d.hex_70.Def_syrFifteenStep16Chunk18
import Definitions.hex_5d.hex_15.Def_syrFifteenStep16Chunk19
import Definitions.hex_98.hex_bc.Def_syrFifteenStep16Chunk20
import Definitions.hex_07.hex_0d.Def_syrFifteenStep16Chunk21
import Definitions.hex_79.hex_1b.Def_syrFifteenStep16Chunk22
import Definitions.hex_58.hex_ba.Def_syrFifteenStep16Chunk23
import Definitions.hex_0c.hex_d8.Def_syrFifteenStep16Chunk24
import Definitions.hex_ce.hex_eb.Def_syrFifteenStep16Chunk25
import Definitions.hex_e9.hex_76.Def_syrFifteenStep16Chunk26
import Definitions.hex_89.hex_dd.Def_syrFifteenStep16Chunk27
import Definitions.hex_f8.hex_ac.Def_syrFifteenStep16Chunk28
import Definitions.hex_2b.hex_2a.Def_syrFifteenStep16Chunk29
import Definitions.hex_ae.hex_e0.Def_syrFifteenStep16Chunk30
import Definitions.hex_97.hex_15.Def_syrFifteenStep16Chunk31
import Definitions.hex_2e.hex_8a.Def_syrFifteenStep16Chunk32
import Definitions.hex_84.hex_a4.Def_syrFifteenStep17Chunk1
import Definitions.hex_27.hex_59.Def_syrFifteenStep17Chunk2
import Definitions.hex_5d.hex_60.Def_syrFifteenStep17Chunk3
import Definitions.hex_ee.hex_4e.Def_syrFifteenStep17Chunk4
import Definitions.hex_c8.hex_02.Def_syrFifteenStep17Chunk5
import Definitions.hex_55.hex_b8.Def_syrFifteenStep17Chunk6
import Definitions.hex_ce.hex_5b.Def_syrFifteenStep17Chunk7
import Definitions.hex_bf.hex_7a.Def_syrFifteenStep17Chunk8
import Definitions.hex_aa.hex_ef.Def_syrFifteenStep17Chunk9
import Definitions.hex_ca.hex_b3.Def_syrFifteenStep17Chunk10
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Theorems.hex_dc.hex_b6.Thm_syracuse_descent_residual_fifteen_after_affine_two_run_words
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

open Nat

private theorem syracuse_step_trailing_ones (l q : ℕ) (hq : 0 < q) :
    syracuseStep (2^(l+1)*q-1)=ordCompl[2] (2^l*(3*q)-1) := by
  have hpos : 0<2^l*q := Nat.mul_pos (Nat.two_pow_pos l) hq
  have hleft : 2^(l+1)*q=2*(2^l*q) := by rw [pow_succ]; ring
  have hright : 2^l*(3*q)=3*(2^l*q) := by ring
  have he : 3*(2^(l+1)*q-1)+1=2*(2^l*(3*q)-1) := by
    rw [hleft,hright]
    omega
  unfold syracuseStep
  rw [he]
  exact Nat.ordCompl_self_pow_mul _ 1 Nat.prime_two

private theorem odd_part_trailing_ones (l q : ℕ) (hq : 0<q) :
    ordCompl[2] (2^(l+1)*q-1)=2^(l+1)*q-1 := by
  apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
  apply Or.inr
  rw [Nat.dvd_iff_mod_eq_zero]
  have hpos : 0<2^l*q := Nat.mul_pos (Nat.two_pow_pos l) hq
  have hp : 2^(l+1)*q=2*(2^l*q) := by rw [pow_succ]; ring
  omega

/-- The accelerated map absorbs the terminal halving segment in the
last step of a prescribed odd run. -/
private theorem syracuse_prescribed_odd_run_exact (L q : ℕ) (hL : 0<L) (hq : 0<q) :
    syracuseStep^[L] (2^L*q-1)=ordCompl[2] (3^L*q-1) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  clear hL
  induction l generalizing q with
  | zero =>
    simpa using syracuse_step_trailing_ones 0 q hq
  | succ l ih =>
    have hh : 3^(l+1)*(3*q)=3^l.succ.succ*q := by
      simp only [Nat.succ_eq_add_one,pow_succ]
      ring
    rw [Function.iterate_succ_apply,syracuse_step_trailing_ones (l+1) q hq,
      odd_part_trailing_ones l (3*q) (by omega),ih (3*q) (by omega),hh]

/-- The first maximal odd run is determined by the valuation of
`n + 1`. Its Syracuse endpoint is the odd part of the shortcut peak. -/
private theorem syracuse_maximal_odd_run_exact (n : ℕ) (hodd : n%2=1) :
    let L := (n+1).factorization 2
    let q := (n+1)/2^L
    syracuseStep^[L] n=ordCompl[2] (3^L*q-1) := by
  let L := (n+1).factorization 2
  let q := (n+1)/2^L
  change syracuseStep^[L] n=ordCompl[2] (3^L*q-1)
  have hd : 2∣n+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hL : 0<L := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero n)).mp hd
  have hx : 2^L*q=n+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hq : 0<q := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hx
    omega
  conv_lhs => rw [show n=2^L*q-1 by omega]
  exact syracuse_prescribed_odd_run_exact L q hL hq

private theorem syracuse_prescribed_odd_run_prefix (L q i : ℕ)
    (hq : 0<q) (hi : i<L) :
    syracuseStep^[i] (2^L*q-1)=3^i*(2^(L-i)*q)-1 := by
  cases i with
  | zero => simp
  | succ i =>
    have hf : 2^L*q=2^(i+1)*(2^(L-(i+1))*q) := by
      rw [←Nat.mul_assoc,←pow_add,show i+1+(L-(i+1))=L by omega]
    have hpos : 0<2^(L-(i+1))*q := Nat.mul_pos (Nat.two_pow_pos _) hq
    have hterm := syracuse_prescribed_odd_run_exact (i+1) (2^(L-(i+1))*q) (by omega) hpos
    rw [←hf] at hterm
    rw [hterm]
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show L-(i+1)≠0 by omega)
    have he : 3^(i+1)*(2^(L-(i+1))*q)=2^(j+1)*(3^(i+1)*q) := by
      rw [hj,Nat.succ_eq_add_one]
      ring
    rw [he,odd_part_trailing_ones j _ (Nat.mul_pos (Nat.pow_pos (by decide)) hq)]

private theorem syracuse_prescribed_odd_run_no_early_descent (L q i : ℕ)
    (hq : 0<q) (hi : i<L) : 2^L*q-1≤syracuseStep^[i] (2^L*q-1) := by
  rw [syracuse_prescribed_odd_run_prefix L q i hq hi]
  apply Nat.sub_le_sub_right
  calc
    _ = 2^i*(2^(L-i)*q) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le hi.le]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)

/-- Jump to the next odd state after the maximal run of ascending
shortcut steps and its terminal halving segment. -/
private def syracuseRunExit (x : ℕ) : ℕ :=
  let L := (x+1).factorization 2
  ordCompl[2] (3^L*((x+1)/2^L)-1)

private theorem syracuse_run_exit_properties (x : ℕ) (ho : x%2=1) :
    let L := (x+1).factorization 2
    0<L ∧ syracuseRunExit x%2=1 ∧ (∀ i<L, x≤syracuseStep^[i] x) := by
  let L := (x+1).factorization 2
  let q := (x+1)/2^L
  let w := 3^L*q-1
  change 0<L ∧ (ordCompl[2] w)%2=1 ∧ (∀ i<L, x≤syracuseStep^[i] x)
  have hd : 2∣x+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hL : 0<L := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero x)).mp hd
  have hx : 2^L*q=x+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hq : 0<q := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hx
    omega
  have hp : (3:ℕ)^1≤3^L := Nat.pow_le_pow_right (by decide) hL
  have hmul := Nat.le_mul_of_pos_right ((3:ℕ)^L) hq
  have hw : w≠0 := by dsimp [w]; omega
  have hodd := Nat.not_dvd_ordCompl Nat.prime_two hw
  rw [Nat.dvd_iff_mod_eq_zero] at hodd
  refine ⟨hL,by omega,?_⟩
  intro i hi
  have hpref := syracuse_prescribed_odd_run_no_early_descent L q i hq hi
  rwa [show 2^L*q-1=x by omega] at hpref

private theorem syracuse_run_exit_iterate_reached (j x : ℕ) (ho : x%2=1) :
    ∃ t : ℕ, syracuseStep^[t] x=syracuseRunExit^[j] x ∧ syracuseRunExit^[j] x%2=1 := by
  induction j with
  | zero => exact ⟨0,rfl,ho⟩
  | succ j ih =>
    obtain ⟨t,ht,hod⟩ := ih
    let y := syracuseRunExit^[j] x
    let L := (y+1).factorization 2
    refine ⟨L+t,?_,?_⟩
    · rw [Function.iterate_add_apply,ht,Function.iterate_succ_apply']
      exact syracuse_maximal_odd_run_exact y hod
    · rw [Function.iterate_succ_apply']
      exact (syracuse_run_exit_properties y hod).2.1

private theorem syracuse_floor_from_run_exits (t x floor : ℕ) (ho : x%2=1)
    (hfloor : ∀ j : ℕ, floor≤syracuseRunExit^[j] x) :
    floor≤syracuseStep^[t] x := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    let L := (x+1).factorization 2
    obtain ⟨hL,hy,hprefix⟩ := syracuse_run_exit_properties x ho
    by_cases ht : t<L
    · exact (hfloor 0).trans (hprefix t ht)
    · have hless : t-L<t := by omega
      have hnext (j : ℕ) : floor≤syracuseRunExit^[j] (syracuseRunExit x) := by
        rw [←Function.iterate_succ_apply]
        exact hfloor (j+1)
      have he : syracuseStep^[L] x=syracuseRunExit x := syracuse_maximal_odd_run_exact x ho
      rw [show t=(t-L)+L by omega,Function.iterate_add_apply,he]
      exact ih (t-L) hless _ hy hnext

/-- Sampling only the maximal run exits preserves whether strict
descent below the original odd start ever occurs. -/
private theorem syracuse_descent_iff_run_exit_descent (n : ℕ) (hodd : n%2=1) :
    (∃ t : ℕ, syracuseStep^[t] n<n) ↔ ∃ j : ℕ, syracuseRunExit^[j] n<n := by
  constructor
  · rintro ⟨t,ht⟩
    by_contra! h
    exact (not_lt_of_ge (syracuse_floor_from_run_exits t n n hodd h)) ht
  · rintro ⟨j,hj⟩
    obtain ⟨t,ht,_⟩ := syracuse_run_exit_iterate_reached j n hodd
    exact ⟨t,ht ▸ hj⟩

private theorem factorization_two_mul_pow_odd (e q : ℕ) (hq : q%2=1) :
    (2^e*q).factorization 2=e := by
  have hne : q≠0 := by omega
  have hnd : ¬2∣q := by rw [Nat.dvd_iff_mod_eq_zero,hq]; decide
  rw [Nat.factorization_mul (Nat.two_pow_pos e).ne' hne, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hnd,add_zero]

private theorem syracuse_run_exit_of_shifted_factorization {x e a : ℕ}
    (hx : x+1=2^e*a) (ha : a%2=1) :
    syracuseRunExit x=ordCompl[2] (3^e*a-1) := by
  have he : (x+1).factorization 2=e := by rw [hx,factorization_two_mul_pow_odd e a ha]
  unfold syracuseRunExit
  dsimp only
  rw [he,hx,Nat.mul_div_cancel_left _ (Nat.two_pow_pos e)]

private theorem three_pow_odd (l : ℕ) : ((3:ℕ)^l)%2=1 := by
  rw [Nat.pow_mod]
  norm_num

private theorem two_pow_even (l : ℕ) (hl : 0<l) : ((2:ℕ)^l)%2=0 := by
  apply Nat.mod_eq_zero_of_dvd
  simpa only [pow_one] using pow_dvd_pow 2 (show 1≤l from hl)

private theorem syracuse_run_exit_from_affine_odd_target (l s x y : ℕ) (hs : 0<s)
    (hy : y%2=1) (hDy : 2^(l+s)*y=3^l*x+(3^l-2^l)) :
    syracuseRunExit x=y := by
  let P := (3:ℕ)^l
  let D := (2:ℕ)^(l+s)
  let E := (2:ℕ)^l
  let B := P-E
  change D*y=P*x+B at hDy
  have hE : E≤P := Nat.pow_le_pow_left (by decide) l
  have hBE : B+E=P := Nat.sub_add_cancel hE
  have hpf : P*(x+1)=E*(2^s*y+1) := calc
    _ = P*x+(B+E) := by rw [hBE]; ring
    _ = D*y+E := by rw [←Nat.add_assoc,←hDy]
    _ = _ := by dsimp [D,E]; rw [pow_add]; ring
  have hcop : E.Coprime P := ((show Nat.Coprime 2 3 by decide).pow_left l).pow_right l
  obtain ⟨u,hu⟩ := hcop.dvd_mul_left.mp ⟨2^s*y+1,hpf⟩
  have hunit : P*u=2^s*y+1 := by
    have hh : E*(P*u)=E*(2^s*y+1) := by
      calc
        _ = P*(E*u) := by ring
        _ = _ := by rw [←hu]; exact hpf
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos l) hh
  have hpar : (P*u)%2=u%2 := by rw [Nat.mul_mod,three_pow_odd l,one_mul,Nat.mod_mod]
  have huodd : u%2=1 := by
    have hprod : (2^s*y)%2=0 := by rw [Nat.mul_mod,two_pow_even s hs,zero_mul,Nat.zero_mod]
    omega
  rw [syracuse_run_exit_of_shifted_factorization hu huodd]
  change ordCompl[2] (P*u-1)=y
  rw [hunit,Nat.add_sub_cancel]
  apply Nat.ordCompl_pow_mul_of_not_dvd s Nat.prime_two
  rw [Nat.dvd_iff_mod_eq_zero,hy]
  decide

private theorem affine_dyadic_repetitions (f z : ℕ → ℕ) (P k m x q : ℕ)
    (hstep : ∀ y u : ℕ, z y=2*(2^k*u) → y≤f y ∧ 2^k*z (f y)=P*z y)
    (hshift : z x=2^(k*m+1)*q) :
    x≤f^[m] x ∧ z (f^[m] x)=2*(P^m*q) := by
  induction m generalizing x q with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero,one_mul]
    exact ⟨le_rfl,by simpa using hshift⟩
  | succ m ih =>
    have hspl : k*(m+1)+1=k+(k*m+1) := by rw [Nat.mul_add,mul_one]; omega
    have hz : z x=2^k*(2^(k*m+1)*q) := by rw [hshift,hspl,pow_add,Nat.mul_assoc]
    have hsfx : z x=2*(2^k*(2^(k*m)*q)) := by rw [hz,pow_succ]; ring
    obtain ⟨hmono,hrow⟩ := hstep x (2^(k*m)*q) hsfx
    have hnext : z (f x)=2^(k*m+1)*(P*q) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k)
      rw [hrow,hz]
      ring
    obtain ⟨hrest,hval⟩ := ih (f x) (P*q) hnext
    rw [Function.iterate_succ_apply]
    refine ⟨hmono.trans hrest,?_⟩
    rw [hval,pow_succ]
    ring

private theorem affine_dyadic_progression_repetitions (f : ℕ → ℕ) (P B k r m x q : ℕ)
    (hk : 0<k) (hP : 2^k<P) (hodd : P%2=1)
    (hr : 2^(k+1)∣(P-2^k)*r+B)
    (hrow : ∀ y : ℕ, y ≡ r [MOD (2^(k+1))] → 2^k*f y=P*y+B)
    (hx : (P-2^k)*x+B=2^(k*m+1)*q) :
    x≤f^[m] x ∧ (P-2^k)*f^[m] x+B=2*(P^m*q) := by
  let D := (2:ℕ)^k
  let A := P-D
  have hAD : A+D=P := Nat.sub_add_cancel hP.le
  have ha : A%2=1 := by
    have he := two_pow_even k hk
    dsimp [A,D]
    omega
  have hnd : ¬2∣A := by rw [Nat.dvd_iff_mod_eq_zero,ha]; decide
  have hcop : (2^(k+1)).Coprime A := (Nat.prime_two.coprime_iff_not_dvd.mpr hnd).pow_left _
  apply affine_dyadic_repetitions f (fun y => A*y+B) P k m x q _ hx
  intro y u hy
  have hd : 2^(k+1)∣A*y+B := ⟨u,by rw [hy,pow_succ]; ring⟩
  have hmod : y ≡ r [MOD 2^(k+1)] := Nat.ModEq.cancel_left_of_coprime hcop
    (Nat.ModEq.add_right_cancel' B
      ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm))
  have hEq : D*f y=P*y+B := hrow y hmod
  have hm : D*y≤D*f y := calc
    _ ≤ P*y := Nat.mul_le_mul_right y hP.le
    _ ≤ _ := by rw [hEq]; omega
  refine ⟨Nat.le_of_mul_le_mul_left hm (Nat.two_pow_pos k),?_⟩
  change D*(A*f y+B)=P*(A*y+B)
  calc
    _ = A*(D*f y)+D*B := by ring
    _ = P*(A*y)+(A+D)*B := by rw [hEq]; ring
    _ = _ := by rw [hAD]; ring

/-- Closed-form endpoint of the maximal repeated block for any
growing dyadic affine progression. -/
private theorem affine_dyadic_progression_endpoint (f : ℕ → ℕ) (P B k r x : ℕ)
    (hk : 0<k) (hP : 2^k<P) (hodd : P%2=1)
    (hr : 2^(k+1)∣(P-2^k)*r+B)
    (hrow : ∀ y : ℕ, y ≡ r [MOD (2^(k+1))] → 2^k*f y=P*y+B)
    (hz : 0<(P-2^k)*x+B) (heven : 2∣(P-2^k)*x+B) :
    let z := (P-2^k)*x+B
    let m := (z.factorization 2-1)/k
    f^[m] x=(P^m*(z/2^(k*m))-B)/(P-2^k) ∧ x≤f^[m] x := by
  let z := (P-2^k)*x+B
  let K := z.factorization 2
  let m := (K-1)/k
  change f^[m] x=(P^m*(z/2^(k*m))-B)/(P-2^k) ∧ x≤f^[m] x
  have hK : 1≤K := (Nat.prime_two.dvd_iff_one_le_factorization hz.ne').mp heven
  have hbound : k*m+1≤K := by
    have hdiv := Nat.div_mul_le_self (K-1) k
    change m*k≤K-1 at hdiv
    rw [Nat.mul_comm] at hdiv
    omega
  obtain ⟨q,hq⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization hz.ne').mpr hbound
  change z=2^(k*m+1)*q at hq
  obtain ⟨hm,hvalue⟩ :=
    affine_dyadic_progression_repetitions f P B k r m x q hk hP hodd hr hrow hq
  have hquot : z/2^(k*m)=2*q := by
    rw [hq,show (2:ℕ)^(k*m+1)*q=2^(k*m)*(2*q) by rw [pow_succ]; ring,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  refine ⟨?_,hm⟩
  rw [hquot,show P^m*(2*q)=2*(P^m*q) by ring,←hvalue,Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hP)]

private theorem syracuse_exact_run_affine_equation (x : ℕ) :
    let l := (x+1).factorization 2
    let s := (3^l*((x+1)/2^l)-1).factorization 2
    2^(l+s)*syracuseRunExit x=3^l*x+(3^l-2^l) := by
  let l := (x+1).factorization 2
  let u := (x+1)/2^l
  let P := (3:ℕ)^l
  let w := P*u-1
  let s := w.factorization 2
  change 2^(l+s)*syracuseRunExit x=P*x+(P-2^l)
  have hu : 2^l*u=x+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hupos : 0<u := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hu
    omega
  have hw : w+1=P*u := Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) hupos)
  have hy : 2^s*syracuseRunExit x=w := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hE : 2^l≤P := Nat.pow_le_pow_left (by decide) _
  have hsum : (P-2^l)+2^l=P := Nat.sub_add_cancel hE
  have hcalc : 2^(l+s)*syracuseRunExit x+2^l=(P*x+(P-2^l))+2^l := calc
    _ = 2^l*(2^s*syracuseRunExit x+1) := by rw [pow_add,Nat.mul_add,mul_one]; ring
    _ = 2^l*(P*u) := by rw [hy,hw]
    _ = P*(2^l*u) := by ring
    _ = _ := by rw [hu, Nat.add_assoc,hsum]; ring
  omega

private theorem syracuse_terminal_halvings_pos (x : ℕ) (hx : x%2=1) :
    let l := (x+1).factorization 2
    0<(3^l*((x+1)/2^l)-1).factorization 2 := by
  let l := (x+1).factorization 2
  let u := (x+1)/2^l
  let w := (3:ℕ)^l*u-1
  change 0<w.factorization 2
  have hlo : 0<l := (syracuse_run_exit_properties x hx).1
  have hnd : ¬2∣u := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero x)
  have hu : u%2=1 := by rw [Nat.dvd_iff_mod_eq_zero] at hnd; omega
  have hp : (3:ℕ)^1≤3^l := Nat.pow_le_pow_right (by decide) hlo
  have huz : 0<u := Nat.pos_of_ne_zero (by intro he; simp [he] at hu)
  have hlarge := Nat.le_mul_of_pos_right ((3:ℕ)^l) huz
  have hw : w≠0 := by dsimp [w]; rw [pow_one] at hp; omega
  have hprod : (3^l*u)%2=1 := by
    rw [Nat.mul_mod,three_pow_odd l,hu]
  have hd : 2∣w := Nat.dvd_of_mod_eq_zero (by dsimp [w]; omega)
  exact (Nat.prime_two.dvd_iff_one_le_factorization hw).mp hd

private theorem syracuse_run_affine_lift (x u r : ℕ) (hx : x%2=1) (hr : 0<r) :
    let l := (x+1).factorization 2
    let s := (3^l*((x+1)/2^l)-1).factorization 2
    u ≡ x [MOD 2^(l+s+r)] →
      2^(l+s)*syracuseRunExit u=3^l*u+(3^l-2^l) ∧
      syracuseRunExit u ≡ syracuseRunExit x [MOD 2^r] := by
  let l := (x+1).factorization 2
  let s := (3^l*((x+1)/2^l)-1).factorization 2
  let D := (2:ℕ)^(l+s)
  let P := (3:ℕ)^l
  let B := P-2^l
  change u ≡ x [MOD 2^(l+s+r)] → D*syracuseRunExit u=P*u+B ∧
    syracuseRunExit u ≡ syracuseRunExit x [MOD 2^r]
  intro hmod
  rw [pow_add] at hmod
  have hc : P*u+B ≡ P*x+B [MOD D*2^r] := (hmod.mul_left P).add_right B
  have hrow : D*syracuseRunExit x=P*x+B := syracuse_exact_run_affine_equation x
  rw [←hrow] at hc
  have hc' : P*u+B ≡ 0 [MOD D] :=
    (hc.of_dvd (dvd_mul_right _ _)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
  obtain ⟨v,hv⟩ := Nat.modEq_zero_iff_dvd.mp hc'
  have he : v ≡ syracuseRunExit x [MOD 2^r] :=
    Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos (l+s)).ne' (hv ▸ hc)
  have h2 : 2∣2^r := by simpa only [pow_one] using pow_dvd_pow 2 (show 1≤r from hr)
  have hr2 : v%2=syracuseRunExit x%2 := he.of_dvd h2
  have ho : v%2=1 := hr2.trans (syracuse_run_exit_properties x hx).2.1
  have hJ := syracuse_run_exit_from_affine_odd_target l s u v
    (syracuse_terminal_halvings_pos x hx) ho hv.symm
  exact ⟨by rw [hJ,hv],by rw [hJ]; exact he⟩

/-- Integers describing the affine map of a finite run word. -/
private structure SyracuseRunAffineWord where
  exponent : ℕ
  multiplier : ℕ
  offset : ℕ

/-- Read the actual run word and compose its affine rows. -/
private def syracuseRunAffineWord : ℕ → ℕ → SyracuseRunAffineWord
  | 0, _ => ⟨0,1,0⟩
  | t+1, x =>
    let l := (x+1).factorization 2
    let s := (3^l*((x+1)/2^l)-1).factorization 2
    let tail := syracuseRunAffineWord t (syracuseRunExit x)
    ⟨l+s+tail.exponent, tail.multiplier*3^l,
      tail.multiplier*(3^l-2^l)+2^(l+s)*tail.offset⟩

private theorem syracuse_run_word_multiplier_odd (t x : ℕ) :
    (syracuseRunAffineWord t x).multiplier%2=1 := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [syracuseRunAffineWord]
    dsimp only
    rw [Nat.mul_mod,ih,three_pow_odd]

/-- Every finite run word gives a verified affine row on a dyadic
progression, with one or more output bits preserved. -/
private theorem syracuse_run_affine_word_lifts (t x u r : ℕ) (hx : x%2=1) (hr : 0<r) :
    let word := syracuseRunAffineWord t x
    u ≡ x [MOD 2^(word.exponent+r)] →
      2^word.exponent*syracuseRunExit^[t] u=word.multiplier*u+word.offset ∧
      syracuseRunExit^[t] u ≡ syracuseRunExit^[t] x [MOD 2^r] := by
  induction t generalizing x u with
  | zero => simp [syracuseRunAffineWord]
  | succ t ih =>
    let l := (x+1).factorization 2
    let s := (3^l*((x+1)/2^l)-1).factorization 2
    let P := (3:ℕ)^l
    let B := P-2^l
    let w := syracuseRunAffineWord t (syracuseRunExit x)
    change u ≡ x [MOD 2^(l+s+w.exponent+r)] →
      2^(l+s+w.exponent)*syracuseRunExit^[t+1] u=
        (w.multiplier*P)*u+(w.multiplier*B+2^(l+s)*w.offset) ∧
      syracuseRunExit^[t+1] u ≡ syracuseRunExit^[t+1] x [MOD 2^r]
    intro hc
    have hc' : u ≡ x [MOD 2^(l+s+(w.exponent+r))] := by rwa [←Nat.add_assoc]
    obtain ⟨hhead,hmod⟩ := syracuse_run_affine_lift x u (w.exponent+r) hx (by omega) hc'
    obtain ⟨htail,hfinal⟩ := ih (syracuseRunExit x) (syracuseRunExit u)
      (syracuse_run_exit_properties x hx).2.1 hmod
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    refine ⟨?_,hfinal⟩
    calc
      _ = 2^(l+s)*(2^w.exponent*syracuseRunExit^[t] (syracuseRunExit u)) := by
        rw [pow_add,Nat.mul_assoc]
      _ = w.multiplier*(2^(l+s)*syracuseRunExit u)+2^(l+s)*w.offset := by
        change 2^w.exponent*syracuseRunExit^[t] (syracuseRunExit u)=
          w.multiplier*syracuseRunExit u+w.offset at htail
        rw [htail]
        ring
      _ = _ := by
        change 2^(l+s)*syracuseRunExit u=P*u+B at hhead
        rw [hhead]
        ring

private theorem affine_shift_divisible_of_odd_pair (k P B x y : ℕ)
    (hg : 2^k<P) (hx : x%2=1) (hy : y%2=1) (heq : 2^k*y=P*x+B) :
    2^(k+1)∣(P-2^k)*x+B := by
  let D := (2:ℕ)^k
  let z := (P-D)*x+B
  change D<P at hg
  change D*y=P*x+B at heq
  change 2^(k+1)∣z
  have hPD : P-D+D=P := Nat.sub_add_cancel hg.le
  have hsum : z+D*x=P*x+B := by
    calc
      _ = (P-D+D)*x+B := by dsimp [z]; ring
      _ = _ := by rw [hPD]
  have hsub : D*(y-x)=z := by
    rw [Nat.mul_sub,heq,←hsum,Nat.add_sub_cancel]
  obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero (by omega : (y-x)%2=0)
  exact ⟨q,by rw [←hsub,hq,pow_succ]; dsimp [D]; ring⟩

/-- Compile a word and then skip its maximal repetition if its
combined multiplier is greater than one. -/
private def syracuseAffineWordGrowthEnd (t x : ℕ) : ℕ :=
  let word := syracuseRunAffineWord t x
  let k := word.exponent
  let P := word.multiplier
  let B := word.offset
  if 0<k ∧ 2^k<P then
    let A := P-2^k
    let z := A*x+B
    let m := (z.factorization 2-1)/k
    (P^m*(z/2^(k*m))-B)/A
  else x

/-- The compiled block gives an exact endpoint on the original
run-exit orbit, including for mixed words. -/
private theorem syracuse_affine_word_growth_end_reached (t x : ℕ) (hx : x%2=1) :
    ∃ m : ℕ, syracuseRunExit^[t*m] x=syracuseAffineWordGrowthEnd t x := by
  let w := syracuseRunAffineWord t x
  let k := w.exponent
  let P := w.multiplier
  let B := w.offset
  let z := (P-2^k)*x+B
  let m := (z.factorization 2-1)/k
  change ∃ m' : ℕ, syracuseRunExit^[t*m'] x=
    (if 0<k ∧ 2^k<P then (P^m*(z/2^(k*m))-B)/(P-2^k) else x)
  by_cases hg : 0<k ∧ 2^k<P
  · rw [if_pos hg]
    obtain ⟨_,_,ho⟩ := syracuse_run_exit_iterate_reached t x hx
    have hrow (y : ℕ) (hy : y ≡ x [MOD 2^(k+1)]) :
        2^k*syracuseRunExit^[t] y=P*y+B :=
      ((syracuse_run_affine_word_lifts t x y 1 hx (by decide)) hy).1
    have halign : 2^(k+1)∣z :=
      affine_shift_divisible_of_odd_pair k P B x _ hg.2 hx ho (hrow x (Nat.ModEq.refl x))
    have hpos : 0<z := Nat.add_pos_left
      (Nat.mul_pos (Nat.sub_pos_of_lt hg.2) (by omega : 0<x)) _
    have heven : 2∣z := by
      have hd := (pow_dvd_pow 2 (show 1≤k+1 by omega)).trans halign
      simpa only [pow_one] using hd
    have he := affine_dyadic_progression_endpoint (syracuseRunExit^[t]) P B k x x
      hg.1 hg.2 (syracuse_run_word_multiplier_odd t x) halign hrow hpos heven
    refine ⟨m,?_⟩
    rw [Function.iterate_mul]
    exact he.1
  · rw [if_neg hg]
    exact ⟨0,by simp⟩

private theorem syracuse_after_affine_word_growth_descent (t n : ℕ) (hodd : n%2=1)
    (hdrop : syracuseRunExit (syracuseAffineWordGrowthEnd t (syracuseRunExit n))<n) :
    ∃ i : ℕ, syracuseStep^[i] n<n := by
  let x := syracuseRunExit n
  obtain ⟨m,hm⟩ := syracuse_affine_word_growth_end_reached t x
    (syracuse_run_exit_properties n hodd).2.1
  apply (syracuse_descent_iff_run_exit_descent n hodd).mpr
  refine ⟨t*m+2,?_⟩
  rw [show t*m+2=(t*m+1)+1 by omega, Function.iterate_succ_apply,
    Function.iterate_succ_apply']
  change syracuseRunExit (syracuseRunExit^[t*m] x)<n
  rw [hm]
  exact hdrop

theorem solution (n : ℕ)
    (h : n % 16 = 15)
    (h128 : n % 128 ≠ 15)
    (h256 : n % 256 ≠ 79 ∧ n % 256 ≠ 95 ∧ n % 256 ≠ 175)
    (h1024 : n % 1024 ≠ 287 ∧ n % 1024 ≠ 367 ∧ n % 1024 ≠ 575 ∧ n % 1024 ≠ 735 ∧ n % 1024 ≠ 815 ∧ n % 1024 ≠ 975)
    (h4096 : n % 4096 ≠ 383 ∧ n % 4096 ≠ 463 ∧ n % 4096 ≠ 879 ∧ n % 4096 ≠ 1087 ∧ n % 4096 ≠ 1231 ∧ n % 4096 ≠ 1647 ∧ n % 4096 ≠ 1823 ∧ n % 4096 ≠ 1855 ∧ n % 4096 ≠ 2031 ∧ n % 4096 ≠ 2239 ∧ n % 4096 ≠ 2351 ∧ n % 4096 ≠ 2591 ∧ n % 4096 ≠ 2975 ∧ n % 4096 ≠ 3119 ∧ n % 4096 ≠ 3295 ∧ n % 4096 ≠ 4063)
    (h8192 : n % 8192 ∉ ({191, 207, 255, 303, 543, 623, 719, 799, 1071, 1135,
      1215, 1247, 1327, 1567, 1727, 1983, 2015, 2079, 2095, 2271,
      2431, 2607, 3039, 3135, 3455, 3551, 3903, 3967, 4079, 4159,
      4223, 4927, 5023, 5103, 5439, 5615, 5871, 6047, 6559, 6607,
      6815, 7023, 7375, 7631, 7791, 7967, 8047} : Finset ℕ))
    (h32768 : n % 32768 ∉ ({127, 415, 831, 1151, 1775, 1903, 2303, 2719, 2767, 2799,
      2847, 3743, 4031, 4287, 4655, 5231, 5311, 5599, 5631, 6175,
      6255, 6783, 7199, 7487, 8063, 8431, 9087, 9375, 9679, 9711,
      10655, 10735, 10863, 11119, 11567, 11679, 11807, 11967, 12063, 12143,
      12511, 12543, 13007, 13087, 13567, 13695, 14031, 14271, 14399, 14895,
      15295, 15343, 15839, 15919, 16287, 16863, 17727, 18639, 18751, 18895,
      19199, 19919, 20079, 20527, 20783, 20927, 21023, 21103, 21471, 21727,
      21807, 22047, 22207, 22655, 22751, 22911, 23231, 23359, 23615, 23935,
      24303, 24559, 24639, 25247, 25503, 25583, 26527, 27759, 27839, 27855,
      28703, 28879, 29743, 30591, 30687, 30767, 31711, 32239, 32575} : Finset ℕ))
    (h65536 : n % 65536 ∉ ({479, 559, 767, 1183, 1519, 1535, 2367, 2495, 2671, 2687,
      2927, 3103, 3487, 3535, 3695, 4319, 4335, 4799, 4815, 4895,
      4991, 5087, 5343, 5375, 5423, 5583, 5663, 5823, 6207, 6639,
      6703, 6975, 7103, 7231, 7471, 7551, 7711, 7871, 8095, 8671,
      8863, 9119, 9199, 9599, 9935, 10559, 11247, 11727, 11823, 11887,
      12319, 12495, 12799, 13279, 13535, 13615, 13855, 13951, 14015, 14207,
      14303, 14383, 14543, 15103, 15167, 15423, 15487, 15599, 15743, 15855,
      16191, 16431, 16511, 16831, 17055, 17135, 17311, 17391, 18159, 18559,
      19135, 19151, 19231, 20127, 20207, 20511, 20591, 20687, 21039, 21615,
      21695, 22015, 22399, 22495, 22575, 23167, 23583, 23663, 23711, 23743,
      24047, 24383, 24703, 24815, 25471, 25599, 26015, 26063, 26351, 26367,
      27039, 27119, 27343, 27423, 27903, 27951, 28095, 28191, 28319, 28351,
      28447, 28527, 28927, 29087, 29231, 29631, 29807, 29823, 29887, 30079,
      30207, 30415, 30575, 30655, 30975, 31199, 31359, 31471, 31727, 31775,
      32223, 32303, 32703, 33007, 33087, 33663, 34111, 34255, 34271, 34927,
      35023, 35231, 35279, 35311, 35583, 36143, 36159, 36383, 36543, 36639,
      36719, 36911, 37119, 37167, 37311, 37407, 37487, 38047, 38271, 38607,
      38847, 39039, 39135, 39295, 39535, 39615, 39919, 40351, 40415, 40495,
      40687, 40943, 41023, 41183, 42239, 42303, 42911, 43071, 43215, 43471,
      43775, 43967, 44143, 44223, 44239, 44959, 45103, 45359, 45503, 45535,
      45599, 45679, 46127, 47231, 47327, 47423, 47487, 47807, 48095, 48879,
      49135, 49215, 49311, 49567, 49983, 50143, 50303, 50847, 51055, 51103,
      51455, 51871, 51951, 52031, 52335, 52415, 52431, 52735, 53183, 53439,
      53887, 53919, 54303, 54319, 54751, 55327, 55407, 55535, 56191, 56287,
      56639, 57215, 57375, 57759, 57839, 58175, 58495, 58527, 58863, 59247,
      59263, 59647, 60015, 60063, 60143, 60271, 60831, 60911, 61135, 61375,
      61631, 61663, 62159, 62239, 62719, 62943, 63023, 63519, 63551, 63599,
      64047, 64207, 64287, 64447, 64831, 65183, 65407, 65439} : Finset ℕ))
    (h262144 : n % 262144 ∉ ([511, 1023, 1791, 2159, 3183, 3263, 3327, 3375, 3583, 3615, 3775, 4143, 4543, 5167, 5839, 5999, 6079, 6367, 6399, 6527, 6767, 6847, 9471, 10095, 10399, 10447, 10495, 11007, 11375, 11423, 11455, 12479, 12591, 12831, 12911, 13359, 13471, 13727, 15775, 16031, 16543, 17567, 18079, 18287, 18687, 19311, 19663, 19871, 20383, 20671, 20719, 20799, 21151, 22767, 22847, 23023, 24479, 24991, 25071, 25759, 26943, 27295, 27375, 27455, 27503, 27631, 28063, 28143, 29311, 30335, 31551, 31615, 31871, 32063, 32671, 33695, 33775, 34287, 34687, 34943, 35135, 35455, 37759, 38447, 38783, 38975, 39743, 40767, 41087, 41439, 41519, 41887, 41967, 42015, 42367, 43455, 44063, 44479, 44591, 45615, 45759, 46015, 46047, 46975, 48159, 48191, 48431, 48511, 48671, 48831, 48847, 48959, 49087, 49199, 49279, 49599, 50895, 51311, 51903, 52223, 52527, 52767, 52927, 52991, 53279, 53359, 53759, 53807, 54015, 54991, 55231, 55263, 55343, 55503, 55919, 56063, 56351, 56431, 56511, 58367, 58623, 59135, 59599, 60111, 60159, 60191, 60671, 60719, 60959, 61119, 61743, 61983, 62063, 62575, 62655, 62975, 63183, 63343, 63423, 63743, 64671, 65695, 66975, 67023, 67231, 67791, 68351, 68815, 68847, 69407, 69487, 69887, 69935, 70047, 70175, 70255, 70303, 70383, 70815, 71919, 72431, 73119, 74047, 74143, 74223, 76239, 76447, 76527, 77007, 77119, 77295, 77727, 80191, 81215, 81647, 82335, 83439, 83871, 84031, 84447, 84607, 84639, 84719, 84799, 86495, 86655, 86911, 88127, 88959, 89407, 90591, 90943, 91103, 91263, 91519, 91631, 92031, 93743, 95199, 95263, 95711, 95791, 96319, 97343, 97663, 98175, 98335, 98351, 98751, 98783, 98863, 100799, 101055, 101407, 102095, 102431, 102511, 102623, 103103, 103391, 104415, 104447, 104495, 104959, 105007, 105167, 105247, 105407, 105535, 105583, 105663, 105775, 105855, 105983, 106015, 106175, 107263, 107519, 108031, 108239, 108287, 109263, 109343, 109823, 110623, 111103, 111727, 111807, 111839, 111919, 112079, 112127, 112159, 112319, 112495, 112607, 112687, 112847, 112895, 113407, 116175, 117455, 117535, 118559, 118639, 118991, 119039, 119919, 119967, 119999, 120319, 122015, 122095, 122271, 123631, 124319, 124367, 125391, 126623, 126703, 126751, 126831, 126879, 127231, 127391, 129343, 129775, 130799, 131311, 131391, 132735, 133023, 133535, 133583, 133615, 133951, 134271, 134463, 135807, 136319, 137695, 138111, 138223, 138991, 140095, 140415, 140607, 140767, 141183, 141215, 141375, 143839, 144863, 144943, 145535, 146879, 147327, 147439, 147519, 147679, 148015, 148287, 148415, 148447, 148607, 149951, 150463, 150559, 151775, 152255, 152607, 153055, 154159, 154559, 154591, 154927, 155167, 155327, 155519, 155679, 157391, 159231, 159439, 159679, 159967, 160255, 160991, 161071, 161311, 161471, 161823, 161903, 161999, 162351, 162511, 162559, 162591, 162751, 164607, 165375, 166511, 168095, 168143, 168655, 168735, 169183, 169215, 169263, 169423, 169503, 169631, 169663, 171167, 171679, 173295, 173471, 174319, 175567, 175727, 175775, 176335, 176367, 176543, 176623, 178671, 178927, 179439, 180463, 180543, 180895, 180975, 182687, 182767, 183279, 183615, 183967, 184047, 185983, 187375, 187519, 187887, 188655, 189759, 190191, 190527, 190591, 190879, 190959, 192991, 193663, 194687, 195039, 195199, 195567, 196591, 196671, 197503, 197599, 197951, 198111, 200127, 201663, 201759, 202111, 202879, 203743, 204255, 204335, 204735, 204783, 204831, 204863, 204911, 205023, 206959, 207807, 208591, 208831, 208943, 209343, 209919, 210687, 210975, 211055, 211167, 211327, 211567, 211647, 211663, 211743, 211935, 212223, 213759, 214271, 214527, 215663, 216175, 216255, 216575, 217023, 217807, 217887, 218159, 218367, 218575, 219167, 219247, 221343, 222879, 223087, 223487, 223855, 224719, 224879, 225471, 225951, 225999, 226079, 226559, 227567, 228591, 229023, 229871, 230047, 230127, 230559, 232303, 232863, 232911, 232943, 233071, 233199, 233711, 236015, 237039, 237183, 237471, 238207, 238239, 239343, 239935, 240255, 240511, 240623, 242559, 242815, 243327, 244191, 244351, 244543, 244863, 245231, 246655, 246687, 246767, 247167, 247263, 247343, 247535, 247935, 249391, 251263, 251327, 251775, 252351, 252543, 253407, 253487, 253759, 253999, 254079, 254175, 254399, 254655, 254847, 256703, 256959, 257471, 258095, 258159, 258495, 258607, 259007, 259455, 260319, 260479, 260799, 261151, 261231, 261311, 261599, 261679, 262079, 5287, 6055, 8519, 10567, 12199, 13031, 13127, 13479, 13639, 17639, 19271, 19783, 20391, 20551, 24423, 25447, 26695, 26855, 27463, 27495, 27751, 29799, 30055, 30567, 31591, 32103, 33895, 34407, 35175, 38503, 39015, 39783, 41319, 42087, 46695, 47719, 55463, 55911, 56039, 58087, 59719, 60071, 62183, 62695, 62791, 66791, 67303, 68935, 69287, 69703, 70375, 74215, 74983, 75847, 76007, 77127, 78695, 79719, 80999, 81255, 83431, 84039, 84071, 84199, 84327, 84839, 87143, 88167, 90471, 91751, 96359, 97895, 98471, 98663, 100519, 104615, 105127, 109223, 109287, 109735, 112359, 112807, 115431, 116455, 116647, 117415, 118439, 119111, 119271, 120039, 123367, 123719, 124647, 125863, 126183, 126631, 131559, 132583, 132935, 133991, 136039, 136295, 138343, 140647, 140775, 140903, 141415, 147047, 147559, 151719, 154791, 155239, 157863, 158887, 161703, 162119, 162471, 164167, 164583, 165799, 166631, 167079, 168263, 168615, 168775, 169191, 169703, 172871, 173383, 173991, 175015, 175335, 175847, 176455, 176615, 180295, 181063, 182087, 182119, 182759, 183207, 183527, 183655, 185191, 185703, 187495, 189511, 189799, 190279, 190567, 194919, 196711, 197991, 204903, 207015, 209063, 211623, 212135, 215367, 215783, 217767, 218279, 218439, 218855, 219047, 221511, 222535, 224999, 225191, 225351, 225767, 225959, 226119, 229447, 230727, 231911, 232263, 233191, 235367, 236903, 237639, 238663, 239975, 240103, 243047, 244071, 244583, 246855, 246887, 251495, 252263, 258215, 260711, 261287, 1691, 1883, 2043, 2459, 2651, 2811, 6139, 7419, 8603, 8955, 9883, 12059, 13595, 14331, 15355, 16667, 16795, 19739, 20763, 21275, 23547, 23579, 28187, 28955, 34907, 37403, 37979, 44123, 44891, 47355, 49403, 51035, 51867, 51963, 52315, 52475, 56475, 58107, 58619, 59227, 59387, 63259, 64283, 65531, 65691, 66299, 66331, 66587, 68635, 68891, 69403, 70427, 70939, 72731, 73243, 74011, 77339, 77851, 78619, 80155, 80923, 85531, 86555, 94299, 94747, 94875, 96923, 98555, 98907, 101019, 101531, 101627, 105627, 106139, 107771, 108123, 108539, 109211, 113051, 113819, 114683, 114843, 115963, 117531, 118555, 119835, 120091, 122267, 122875, 122907, 123035, 123163, 123675, 125979, 127003, 129307, 130587, 135195, 136731, 137307, 137499, 139355, 143451, 143963, 148059, 148123, 148571, 151195, 151643, 154267, 155291, 155483, 156251, 157275, 157947, 158107, 158875, 162203, 162555, 163483, 164699, 165019, 165467, 170395, 171419, 171771, 172827, 174875, 175131, 177179, 179483, 179611, 179739, 180251, 185883, 186395, 190555, 193627, 194075, 196699, 197723, 200539, 200955, 201307, 203003, 203419, 204635, 205467, 205915, 207099, 207451, 207611, 208027, 208539, 211707, 212219, 212827, 213851, 214171, 214683, 215291, 215451, 219131, 219899, 220923, 220955, 221595, 222043, 222363, 222491, 224027, 224539, 226331, 228347, 228635, 229115, 229403, 233755, 235547, 236827, 243739, 245851, 247899, 250459, 250971, 254203, 254619, 256603, 257115, 257275, 257691, 257883, 260347, 261371] : List ℕ))
    (h1048576 : n % 1048576 ∉ ([239, 1439, 2175, 2255, 2511, 2879, 3199, 3279, 3871, 4351, 4511, 5247, 5679, 7583,
      7615, 7999, 8319, 8607, 8751, 9023, 9343, 10687, 11471, 11711, 12847, 13871, 14463, 15231,
      15807, 16079, 16799, 16943, 17215, 17375, 17535, 18127, 18303, 18879, 20223, 21247, 21375, 22223,
      23087, 23295, 23423, 23519, 25631, 26319, 26495, 27391, 27679, 28367, 29727, 31279, 31439, 31487,
      32047, 32639, 32799, 33535, 35327, 35871, 36895, 37359, 37375, 37583, 39423, 40127, 40239, 40447,
      41455, 42495, 44527, 45087, 45551, 45567, 46271, 46383, 46543, 46591, 47599, 50639, 50671, 51263,
      51695, 52463, 54463, 54783, 55359, 56559, 56815, 58751, 58831, 59455, 59855, 59887, 61087, 64575,
      64895, 65599, 65647, 65775, 68047, 68287, 68415, 68735, 69631, 69743, 70655, 70783, 71039, 71679,
      72815, 73791, 73839, 73951, 74559, 74719, 74751, 74879, 75887, 78847, 78959, 79407, 79983, 79999,
      80095, 80255, 80575, 81343, 82479, 82751, 82911, 83071, 84415, 85103, 85711, 87199, 88175, 88623,
      88783, 89055, 90271, 90863, 90879, 91855, 93903, 93935, 96575, 96815, 96975, 97023, 97919, 98031,
      98943, 99055, 99071, 99487, 99967, 102127, 103039, 103119, 104927, 106111, 107135, 107999, 108271, 108863,
      109183, 111087, 112095, 112255, 113119, 113135, 113279, 115647, 116191, 116463, 117231, 117695, 121471, 121791,
      122335, 122351, 122927, 124991, 125423, 125887, 127023, 127935, 129231, 130527, 131007, 131135, 131295, 134399,
      135215, 135375, 136239, 136575, 136607, 137151, 137471, 139327, 139375, 139487, 140543, 140703, 141423, 141519,
      141567, 143775, 144383, 144431, 144799, 145519, 145631, 145791, 146111, 146847, 149759, 149919, 150511, 150639,
      150735, 150943, 151711, 153711, 154607, 155807, 156063, 158703, 159135, 162687, 163823, 164591, 164847, 164895,
      165023, 165759, 167551, 167663, 168831, 168991, 169599, 169855, 171647, 172063, 172671, 173039, 173087, 173807,
      174399, 174719, 175135, 177791, 178047, 178207, 178655, 178799, 178815, 179231, 179503, 181727, 181759, 181999,
      182895, 183599, 184351, 184831, 185279, 185807, 186991, 187007, 187423, 187583, 187871, 188351, 188463, 190111,
      191423, 191727, 191791, 191951, 192111, 192559, 192815, 193135, 193183, 193471, 193727, 194047, 194799, 195823,
      195839, 196063, 196543, 197279, 197887, 198095, 198303, 199919, 199935, 200751, 201007, 201327, 201375, 201775,
      202687, 202991, 203007, 206079, 207055, 207103, 207311, 207519, 209967, 210047, 210335, 212383, 214575, 215295,
      215711, 215871, 216271, 216479, 216623, 218559, 219583, 220719, 221599, 221631, 222015, 222175, 222335, 224127,
      224239, 224671, 224815, 225727, 226175, 226271, 226863, 228223, 229823, 229935, 230383, 231167, 231295, 231871,
      233167, 234367, 234463, 235375, 235391, 235487, 236079, 236239, 238335, 238575, 238623, 239311, 239359, 239471,
      240335, 240671, 243567, 243583, 243679, 244479, 244767, 244927, 245039, 246271, 248527, 248687, 249135, 249711,
      249759, 249887, 250367, 252399, 252527, 252959, 253119, 253855, 257327, 257903, 257951, 258351, 258671, 259263,
      259583, 263071, 263631, 263839, 264095, 264687, 265455, 266543, 266863, 266911, 268527, 272287, 272447, 272847,
      273055, 273215, 275135, 278047, 278207, 278591, 278751, 280687, 281247, 281407, 281599, 282143, 282303, 282847,
      283327, 284207, 286239, 286399, 287279, 287551, 287711, 287871, 289215, 290351, 290975, 291039, 291359, 291807,
      292063, 292383, 292399, 292543, 292975, 294047, 294607, 295071, 295359, 295471, 296655, 297407, 298703, 298751,
      299167, 299759, 299775, 299999, 300255, 300575, 300735, 301023, 301615, 301775, 301807, 301823, 302239, 303423,
      303871, 304847, 304895, 305871, 305903, 306495, 309103, 309215, 309999, 310015, 310591, 311615, 312047, 313823,
      313983, 314063, 314687, 315119, 315247, 315871, 317055, 319967, 320831, 321263, 323439, 323487, 324063, 326111,
      326271, 327727, 329023, 329183, 329631, 329791, 330223, 332735, 333871, 334623, 335103, 335327, 335807, 337823,
      337983, 338719, 338879, 339199, 339903, 340015, 342271, 342815, 343295, 344127, 344287, 345343, 347935, 348095,
      348383, 348415, 348863, 348959, 349231, 349439, 350207, 351647, 351775, 351935, 354559, 356575, 357151, 357599,
      357631, 357919, 358079, 358511, 363391, 363935, 364703, 365791, 366111, 366271, 367487, 367775, 369391, 370559,
      371583, 371695, 372463, 373631, 375535, 376703, 377151, 377583, 377727, 377839, 378495, 379935, 380223, 380655,
      382591, 382847, 383455, 384303, 385535, 385919, 386367, 386527, 386799, 388607, 389599, 389631, 390447, 391647,
      391807, 392223, 392383, 393727, 394175, 394559, 394719, 396223, 396479, 396591, 396799, 398271, 399007, 399983,
      400863, 401055, 401343, 402671, 403695, 404415, 404671, 405151, 405439, 405551, 405695, 405743, 405807, 406127,
      408351, 408831, 409247, 409839, 410879, 411295, 413631, 413887, 413935, 414367, 414495, 414767, 414975, 415983,
      416895, 419967, 420095, 420511, 420671, 422687, 423167, 424063, 424767, 425087, 426975, 428159, 429039, 429471,
      429503, 431663, 432959, 433119, 433871, 433983, 434303, 434735, 436671, 437119, 437231, 437695, 437807, 437967,
      438015, 438831, 439039, 439167, 439263, 440063, 441039, 442063, 442175, 442495, 442815, 443135, 443263, 443375,
      444111, 446207, 447023, 447183, 447231, 448207, 448383, 448479, 449279, 451455, 452351, 453327, 453375, 456399,
      456559, 457327, 457759, 457919, 459247, 459263, 461567, 462015, 462127, 462319, 462335, 462703, 465519, 466415,
      467439, 468639, 470207, 470511, 470943, 471231, 471343, 471663, 471711, 473327, 474783, 476543, 476655, 476831,
      477087, 477247, 479423, 479471, 479903, 480639, 481343, 481519, 483551, 484031, 484735, 484847, 486047, 486079,
      486207, 487535, 489471, 489535, 489695, 489855, 490175, 490303, 490559, 490607, 490623, 490879, 492543, 493103,
      493695, 494271, 494703, 495151, 495727, 495839, 496319, 497087, 497199, 497663, 498111, 498495, 498751, 498799,
      499071, 499231, 499391, 499519, 499839, 500159, 500271, 500735, 501919, 502207, 502943, 503231, 503343, 504367,
      504799, 504943, 504991, 505055, 505375, 505535, 507599, 507647, 507711, 508031, 508351, 509087, 509647, 509695,
      511743, 512319, 512559, 512767, 513135, 513183, 513743, 513903, 514015, 514367, 514815, 515231, 516847, 517759,
      517887, 518463, 518863, 518911, 519919, 520831, 521855, 521935, 522095, 522559, 522991, 524015, 524607, 525951,
      527103, 527679, 528239, 528287, 529023, 530911, 532207, 532975, 533439, 533823, 533983, 536047, 536479, 537055,
      537535, 538079, 540607, 541631, 542191, 542623, 542783, 543679, 546271, 546751, 546879, 547023, 547775, 550143,
      550271, 550383, 551119, 552895, 553663, 555071, 555215, 555807, 555967, 556095, 556415, 556575, 556735, 558495,
      559103, 559807, 560127, 560335, 561263, 561359, 561375, 561567, 561855, 561951, 562431, 563199, 564287, 564335,
      564607, 564767, 564927, 565663, 566271, 566687, 569551, 569759, 570479, 570591, 570911, 571071, 572575, 575903,
      576495, 578287, 578431, 578671, 578719, 580335, 580591, 580767, 581951, 582383, 584095, 585023, 585455, 586783,
      588095, 588527, 588783, 589551, 589807, 589855, 590143, 590719, 591487, 592351, 593215, 593951, 594399, 594559,
      594975, 596447, 596479, 597183, 597503, 597743, 597999, 598047, 599359, 599519, 599551, 602591, 603327, 603599,
      603615, 603647, 604191, 604783, 607167, 607695, 607743, 608879, 609215, 609471, 609791, 611791, 611807, 612383,
      613151, 613311, 613615, 616095, 616911, 617071, 617935, 618095, 618431, 618687, 619167, 620751, 620783, 621343,
      621503, 621807, 622239, 623263, 625471, 625791, 626127, 626287, 626895, 626927, 627487, 627839, 627967, 631455,
      631615, 631935, 632223, 632367, 635087, 635295, 636031, 636351, 636463, 637375, 637759, 638079, 638399, 639535,
      640559, 641151, 641439, 641471, 642031, 642607, 644543, 645567, 645679, 646127, 646703, 646975, 647295, 647615,
      648911, 649631, 650687, 651711, 651823, 654079, 654319, 654895, 655343, 656255, 657151, 659903, 660511, 661199,
      661359, 663535, 663583, 665455, 666367, 667135, 668143, 669727, 670191, 670319, 673279, 673647, 674287, 674415,
      674671, 675007, 675327, 675743, 677327, 677535, 677919, 678383, 679583, 679839, 680431, 681199, 681631, 682047,
      682223, 682607, 682863, 683471, 683503, 683631, 684223, 684271, 684703, 686319, 687343, 687775, 688031, 688191,
      688799, 689055, 689647, 691663, 691823, 692463, 694335, 695423, 696431, 696991, 697247, 697727, 698479, 698495,
      699391, 701119, 701439, 701567, 702575, 703295, 703551, 703615, 703871, 704031, 704191, 705983, 706095, 706671,
      706687, 707263, 707583, 708031, 708127, 708143, 708287, 708719, 710079, 711103, 711791, 712239, 712511, 712831,
      712863, 713151, 713727, 716223, 716319, 716479, 717247, 717343, 717359, 717551, 717935, 718591, 720031, 720431,
      721055, 721647, 722687, 724719, 725439, 725535, 725743, 726175, 726735, 726895, 727791, 728703, 729407, 729727,
      730863, 730991, 731615, 731775, 731887, 731903, 732479, 735551, 735711, 735871, 736575, 737007, 737775, 738783,
      739183, 739807, 739967, 740079, 740207, 740847, 741279, 741855, 742015, 743919, 744767, 744927, 745375, 745519,
      745951, 745967, 748399, 748479, 749039, 749615, 751071, 753567, 753711, 754143, 754591, 755071, 755183, 756991,
      758831, 759855, 759871, 760063, 760607, 760767, 762559, 762783, 763263, 764159, 764607, 764703, 765183, 766063,
      766655, 767391, 768047, 768207, 768255, 769023, 769087, 769135, 769407, 769439, 769567, 769727, 771071, 772207,
      772799, 772895, 773119, 773535, 773663, 773823, 773919, 774255, 774351, 774399, 777327, 777631, 779263, 779679,
      780447, 781295, 781471, 781855, 782015, 782111, 782591, 782751, 782879, 783471, 783519, 785279, 785567, 786591,
      787439, 788351, 788895, 790847, 791071, 791279, 791711, 792447, 792895, 793327, 793471, 793583, 794943, 795679,
      796543, 797423, 797727, 798015, 799359, 801087, 801823, 802095, 802111, 802543, 802687, 802799, 805343, 805503,
      805615, 805919, 806191, 807391, 807423, 807551, 807967, 809583, 810287, 810303, 810879, 811039, 811487, 814591,
      815407, 815615, 815727, 816431, 816607, 816799, 817183, 819247, 819679, 820463, 820735, 820895, 821487, 821871,
      822511, 823967, 824623, 824783, 824991, 825391, 825551, 825583, 826143, 826303, 827039, 828655, 829679, 830111,
      830239, 830719, 830927, 831087, 831135, 831727, 833583, 833743, 833791, 834799, 835823, 836255, 837023, 838431,
      839327, 839455, 839887, 839935, 840095, 842879, 843167, 844015, 844767, 845215, 845951, 847407, 847647, 848127,
      848287, 848863, 849023, 850047, 852415, 852959, 854431, 855487, 855759, 857855, 858079, 858239, 858831, 859007,
      859103, 859119, 859695, 860927, 861951, 862079, 862927, 863951, 864703, 865311, 866047, 866159, 867023, 867295,
      868223, 868335, 868383, 869119, 871455, 872303, 873167, 873503, 875007, 875823, 876031, 876415, 876575, 878079,
      878447, 880127, 880543, 881151, 881359, 881967, 882127, 882719, 885231, 886271, 886687, 887407, 887663, 888303,
      890095, 890159, 890319, 890527, 891375, 892143, 892399, 892575, 892831, 894191, 895215, 896463, 896623, 896671,
      897263, 900335, 900591, 901343, 901359, 901791, 901823, 902047, 902527, 904319, 904863, 905439, 905919, 906367,
      906623, 908415, 908831, 908991, 909535, 909551, 910015, 911487, 912063, 913519, 914559, 914655, 914815, 914975,
      915135, 915583, 915679, 915839, 916159, 916591, 916927, 918495, 918527, 919663, 919711, 920687, 920735, 921023,
      921119, 921279, 921759, 923775, 923871, 924031, 924351, 924639, 924831, 925231, 927903, 928879, 928927, 929487,
      930111, 930239, 930335, 930975, 931583, 932559, 932591, 932831, 934047, 934207, 934655, 935071, 937279, 938303,
      938703, 939647, 940351, 943263, 943423, 943983, 944447, 944879, 946655, 946671, 946815, 946895, 947839, 948719,
      949567, 950767, 952639, 952959, 953199, 953839, 955327, 956911, 957935, 958367, 958399, 958943, 962495, 963519,
      965407, 965887, 966127, 966591, 966703, 967583, 967935, 968063, 971551, 972031, 972159, 972735, 972847, 973007,
      974959, 975071, 975551, 976127, 977007, 977103, 977599, 977695, 978175, 979055, 979967, 980351, 980927, 981215,
      981247, 981375, 981695, 982127, 984063, 984479, 985199, 985295, 986223, 986319, 986655, 986815, 986911, 987391,
      987551, 989343, 989407, 989567, 989887, 990623, 991391, 991647, 993439, 994175, 994415, 994463, 994511, 995871,
      996223, 996511, 999583, 999839, 1000319, 1000607, 1003839, 1004415, 1005887, 1006463, 1007231, 1008255, 1008799, 1009535,
      1009983, 1010303, 1010415, 1012351, 1012767, 1013375, 1014271, 1014975, 1015103, 1015295, 1015679, 1015839, 1016319, 1018175,
      1018495, 1018911, 1019071, 1019391, 1019935, 1022463, 1023167, 1023279, 1023487, 1024047, 1024479, 1025535, 1028127, 1028287,
      1028607, 1029055, 1029311, 1029423, 1029583, 1029631, 1031839, 1032127, 1032239, 1033679, 1035519, 1036527, 1037503, 1037823,
      1038271, 1038383, 1038543, 1038591, 1039599, 1041663, 1041871, 1042639, 1042895, 1043231, 1043263, 1043583, 1043711, 1044127,
      1045919, 1046463, 1046783, 1047359, 1047679, 1047967] : List ℕ))
    (hlarge : 2310000 ≤ n) (hclass : n % 4194304 ≠ 1007)
    (hc1 : n % 8388608 ∉ ([159, 319, 639, 751, 959, 1279, 1343, 1919, 2463, 3231, 4719, 4735,
      4767, 4847, 5055, 5279, 6015, 6463, 7151, 7919, 8831, 9151, 9455, 9535,
      9695, 9967, 10719, 10991, 11295, 11759, 11935, 12607, 12991, 13791, 14655, 15391,
      15663, 15679, 16447, 16623, 16879, 17343, 17663, 17903, 18495, 18911, 19183, 19999,
      20015, 21183, 21279, 21535, 21983, 22463, 22783, 23487, 23551, 23679, 23855, 23871,
      24031, 25055, 25855, 25983, 26751, 27071, 27583, 28207, 28719, 29375, 29471, 30159,
      30783, 30847, 31679, 31807, 32159, 32927, 33247, 33439, 33727, 33759, 34175, 34207,
      34463, 34975, 35263, 35519, 36047, 37279, 37567, 37615, 37631, 37663, 37935, 38191,
      38767, 38911, 39119, 39151, 39167, 39903, 39999, 40047, 40383, 41631, 41663, 41983,
      42399, 43519, 43807, 44031, 44655, 44703, 44751, 44799, 45167, 45295, 45471, 45823,
      45951, 46495, 46623, 46959, 47103, 47311, 47359, 47823, 48239, 48287, 48543, 49391,
      49823, 50079, 50159, 50591, 51615, 51679, 51999, 52895, 53407, 53503, 53967, 53999,
      54143, 55167, 55743, 56047, 56303, 56447, 56479, 56735, 56879, 57583, 57663, 58687,
      58783, 59503, 59807, 60399, 60575, 60735, 61167, 61935, 62591, 62623, 63007, 64191,
      64239, 64319, 64495, 64543, 64703, 65071, 65279, 65855, 66047, 66287, 66559, 66879,
      67455, 67695, 67743, 68063, 68079, 68911, 68927, 69327, 69951, 70111, 70687, 71647,
      71999, 72383, 72895, 73263, 73343, 74495, 75071, 75231, 75263, 75423, 75519, 75631,
      75647, 75935, 76831, 77247, 77519, 78303, 78383, 79903, 80351, 80623, 80767, 82143,
      82687, 83327, 83407, 83455, 83823, 84591, 85023, 85311, 85695, 86815, 87039, 87679,
      87759, 88063, 88095, 88303, 88559, 88575, 88863, 89327, 89599, 90335, 91071, 91647,
      91807, 92015, 92623, 92783, 92831, 92863, 93807, 94143, 94511, 94687, 94703, 95007,
      95231, 95535, 95871, 96255, 96287, 96415, 96479, 97055, 97087, 97391, 97407, 97439,
      97519, 99839, 99887, 100255, 100975, 101183, 101231, 101615, 101999, 102143, 103199, 103551,
      103663, 103727, 103887, 104607, 104943, 105279, 105631, 105711, 105967, 106143, 106431, 106815,
      106943, 107055, 107647, 107935, 108079, 109215, 110015, 110063, 110319, 110831, 111151, 111487,
      111583, 112031, 113439, 113471, 113791, 113903, 114159, 114367, 114623, 115007, 115135, 115359,
      115391, 115871, 115951, 116271, 116431, 116735, 117375, 117887, 118511, 118527, 119007, 119199,
      119343, 120191, 120527, 120799, 122399, 122559, 123327, 123583, 123647, 123871, 124383, 124543,
      124671, 125135, 125247, 125567, 125631, 125647, 125695, 126111, 126399, 127087, 127535, 127615,
      127679, 127967, 128223, 128383, 128543, 128719, 129151, 129407, 129855, 130239, 130687, 131055,
      131183, 131519, 132575, 133279, 133327, 133887, 134255, 134303, 135023, 135071, 135327, 135487,
      136127, 136223, 136911, 137263, 137343, 137599, 137919, 138495, 138799, 139247, 139295, 139311,
      139759, 140031, 142031, 142079, 142447, 142495, 142783, 142831, 142847, 143263, 143679, 143919,
      144319, 144415, 144623, 145439, 146127, 146159, 146303, 146687, 147183, 148223, 148975, 148991,
      150127, 151039, 151327, 151407, 151455, 151871, 152303, 152575, 153295, 153631, 153663, 153807,
      153855, 154111, 154223, 154495, 156143, 156911, 156927, 157167, 157343, 157551, 158319, 158367,
      158447, 158575, 159183, 159215, 159647, 160047, 160239, 160415, 160447, 161231, 161247, 161407,
      161855, 161919, 162031, 162287, 163055, 163135, 163199, 163231, 163871, 163903, 164335, 164511,
      165359, 165791, 166367, 166591, 166911, 167151, 167375, 167423, 168047, 168639, 169375, 170047,
      170479, 171391, 171455, 171551, 172079, 172143, 172447, 172511, 175359, 175599, 176063, 176831,
      177119, 177151, 177263, 177279, 178287, 179583, 180159, 180671, 181151, 181807, 181887, 182975,
      183295, 183423, 183455, 183839, 183855, 184431, 184543, 184735, 185071, 185455, 185471, 185503,
      185727, 185903, 186575, 187695, 188095, 188543, 188575, 188863, 188927, 189167, 189407, 190575,
      190671, 191183, 191231, 191263, 191743, 192031, 192831, 192927, 193215, 193263, 193567, 193647,
      193919, 193983, 194079, 194239, 194783, 194815, 194879, 195263, 195583, 195887, 196031, 196143,
      196719, 196767, 196831, 197103, 197119, 197631, 198271, 198399, 198767, 198815, 199135, 199167,
      199423, 199791, 199839, 199887, 200559, 200735, 200959, 201119, 201455, 201887, 202607, 202975,
      203455, 203471, 203519, 204191, 204287, 204415, 204927, 205295, 205439, 206143, 206239, 206495,
      206575, 207007, 207295, 207327, 207599, 207615, 207743, 207983, 208031, 208079, 208799, 209215,
      210079, 210111, 211183, 211263, 211423, 211695, 212287, 212863, 213487, 213887, 214687, 214895,
      215487, 215519, 215791, 215919, 215999, 216383, 216991, 217407, 217839, 217855, 218751, 219375,
      219455, 219631, 220031, 220127, 220479, 220639, 221055, 221663, 221679, 221823, 222367, 223695,
      224063, 224111, 224191, 224495, 225215, 225327, 225759, 225775, 225791, 226943, 227535, 227551,
      228735, 228863, 229247, 229407, 229855, 230783, 231743, 231903, 231935, 232255, 232575, 232639,
      233471, 233503, 233679, 234191, 234271, 234543, 234623, 234751, 235167, 235775, 236927, 237055,
      237503, 237615, 238127, 238271, 238975, 239007, 239855, 240415, 241695, 241775, 242175, 242799,
      242847, 242879, 243151, 243199, 243743, 243919, 243967, 244159, 244511, 244799, 244847, 245119,
      245151, 245183, 245279, 245695, 246319, 247295, 247503, 247551, 248303, 248431, 248607, 248815,
      248831, 249087, 249535, 249551, 249967, 250063, 250815, 250991, 251039, 251071, 251135, 251391,
      252223, 252463, 253039, 253343, 254063, 254719, 255231, 255359, 255391, 255695, 255743, 256111,
      256207, 256495, 257007, 257023, 257279, 257727, 258303, 259183, 259231, 259775, 260415, 260927,
      261183, 261279, 261359, 261375, 261759, 262367, 262783, 263039, 264063, 264319, 264399, 265423,
      265663, 266655, 267423, 267823, 268287, 268607, 269423, 269807, 270143, 270559, 270655, 271487,
      271775, 272255, 273439, 273615, 273855, 274991, 275183, 276015, 276223, 276511, 276799, 276975,
      277375, 278255, 279519, 279679, 280063, 280111, 280447, 281023, 281199, 281215, 281535, 281631,
      281791, 282319, 283391, 284367, 284703, 284831, 285295, 285439, 285567, 285663, 286335, 286367,
      287167, 287423, 287775, 288639, 288831, 289391, 289823, 290543, 290927, 291007, 291055, 292143,
      292895, 293247, 293375, 293583, 293631, 294127, 294431, 294559, 294783, 294943, 295583, 295679,
      296447, 297471, 297583, 297983, 298015, 298479, 298495, 298735, 299119, 299247, 299503, 299519,
      300287, 300335, 300447, 301103, 301503, 301567, 302623, 302751, 303151, 303775, 304607, 305279,
      305791, 305823, 306175, 306671, 307391, 307439, 307695, 307711, 308223, 308447, 308527, 309279,
      309295, 309359, 309743, 310511, 310943, 311791, 311807, 311967, 312575, 312799, 312831, 312879,
      313967, 314351, 315167, 315295, 315551, 315599, 315631, 315647, 316351, 316863, 317887, 319023,
      319295, 319599, 319935, 320239, 320895, 321663, 321999, 322031, 322687, 323231, 323359, 323839,
      323999, 324031, 324543, 324575, 325023, 325759, 326463, 326655, 326895, 326911, 327215, 327743,
      327791, 328127, 328431, 328671, 328735, 330879, 331295, 333183, 333439, 333951, 334303, 334335,
      334543, 335407, 335487, 335935, 335983, 335999, 336031, 336639, 336703, 337023, 337775, 337791,
      338367, 338639, 338687, 338751, 339391, 340415, 340527, 340735, 341023, 342495, 342655, 342911,
      343759, 344223, 344559, 344831, 344895, 345215, 345647, 345967, 346559, 347167, 347247, 347855,
      348015, 348063, 348927, 349215, 349903, 350703, 350719, 350767, 351199, 351535, 351679, 352127,
      352159, 352191, 352415, 352671, 352703, 352751, 352815, 354159, 355567, 356255, 356543, 356863,
      357535, 357679, 357839, 358959, 360095, 360127, 360175, 360943, 361375, 361631, 362191, 362399,
      362495, 363007, 363647, 363775, 364271, 364751, 364783, 365183, 365263, 365599, 365615, 365871,
      366031, 366239, 366847, 366911, 367087, 368287, 368543, 369471, 369567, 370143, 370943, 371007,
      372207, 372735, 372943, 372975, 374175, 374207, 374239, 375423, 376111, 376191, 376223, 376511,
      376943, 377327, 377343, 377759, 377791, 377855, 378095, 378351, 378943, 378991, 379375, 380031,
      380143, 380319, 380831, 381151, 382079, 382335, 382399, 382911, 383535, 383615, 383935, 384703,
      385071, 386047, 386431, 386719, 387135, 387199, 387231, 387567, 387967, 388255, 389663, 390255,
      390271, 390303, 390527, 390687, 391103, 391167, 391391, 391407, 391871, 392063, 392255, 392319,
      392639, 393279, 393327, 393439, 394111, 394207, 394223, 394239, 394655, 394911, 395375, 395423,
      395967, 396399, 396447, 396543, 396735, 397631, 398335, 398495, 399295, 399359, 399583, 399599,
      399679, 400063, 400111, 400495, 401471, 401519, 401631, 402399, 402431, 402463, 402687, 402847,
      403567, 403615, 404287, 404591, 404639, 404799, 405823, 405919, 405951, 406047, 406143, 406655,
      406687, 406991, 407039, 407871, 408175, 408255, 408271, 408303, 409327, 410783, 412063, 412479,
      412863, 412879, 412975, 412991, 413391, 413439, 414015, 414175, 414207, 414591, 415183, 415359,
      415855, 416063, 416367, 416463, 416751, 417951, 418351, 419903, 420159, 420735, 421615, 422191,
      422367, 422383, 422527, 423071, 423391, 423551, 423583, 426031, 426543, 426911, 426991, 427039,
      427727, 427775, 428271, 428911, 429295, 429695, 429807, 430975, 431135, 431743, 431999, 432447,
      432927, 433343, 433647, 434079, 434111, 434927, 435103, 435183, 435231, 435679, 435711, 435919,
      435967, 436095, 436335, 436351, 436863, 437503, 439855, 439935, 440191, 440351, 441119, 441375,
      441647, 441839, 441855, 441983, 442303, 442415, 443295, 443647, 443855, 443871, 443887, 443903,
      444527, 444543, 445039, 445295, 445471, 445743, 446879, 446975, 447423, 447743, 448047, 448575,
      448991, 449023, 449567, 449727, 449775, 450367, 450495, 451263, 451551, 451583, 452047, 452255,
      452719, 452815, 453055, 453887, 453935, 454191, 454255, 454767, 454815, 455071, 455103, 455615,
      455983, 457087, 457407, 457471, 457967, 457983, 458687, 458975, 459775, 460239, 460911, 461007,
      461503, 462031, 462367, 463263, 463295, 463871, 464639, 464831, 465135, 465279, 465599, 465615,
      465647, 465663, 465791, 465903, 466591, 467103, 467711, 468383, 468863, 469151, 469199, 469247,
      469455, 469663, 470223, 470335, 470783, 471279, 471535, 471583, 472111, 472943, 473215, 474655,
      475007, 475119, 475167, 476319, 476719, 477439, 477855, 478015, 478207, 478239, 478335, 478623,
      479711, 480671, 480927, 481791, 482175, 482847, 482943, 483199, 483231, 483359, 483743, 483775,
      484479, 484511, 485247, 485615, 485695, 486815, 486911, 487583, 487935, 488063, 488319, 488415,
      488671, 488751, 489087, 489983, 490367, 491391, 491423, 491503, 491551, 491967, 493183, 493471,
      493887, 494623, 494751, 495103, 495311, 495775, 496511, 496607, 496671, 496863, 496943, 497311,
      497631, 498175, 498463, 499359, 499407, 499743, 499759, 500463, 500975, 501503, 501631, 501999,
      502015, 502479, 503247, 503407, 503999, 504047, 504127, 504319, 505135, 505823, 505887, 507071,
      507183, 507551, 507839, 507951, 508143, 508415, 508655, 509439, 510575, 510671, 511007, 511103,
      511391, 511423, 511647, 511855, 511903, 512223, 512239, 512703, 512959, 513983, 514047, 514527,
      514559, 515263, 515775, 517375, 517791, 518351, 519295, 519631, 520047, 520095, 520735, 520815,
      520863, 521519, 521631, 521919, 521983, 522447, 522479, 522719, 522863, 523071, 523135, 523391,
      523503, 523519, 524527, 524959, 525567, 525727, 525775, 525871, 525983, 526543, 526799, 527487,
      527519, 527807, 528639, 528927, 529007, 529055, 530671, 531327, 531423, 532127, 532607, 532927,
      533311, 533631, 534975, 535199, 535359, 535791, 535999, 536271, 536303, 536815, 536895, 537135,
      537215, 537279, 537727, 538367, 538847, 539519, 539615, 540367, 540655, 540735, 541503, 541823,
      542255, 543167, 543391, 543551, 543743, 543871, 544239, 544287, 544303, 544511, 545023, 545407,
      545471, 545487, 545535, 546511, 546975, 547375, 547711, 547807, 548383, 548895, 548911, 549311,
      549423, 550207, 550527, 551023, 551359, 551807, 552447, 552495, 552655, 553119, 553583, 553679,
      553951, 555119, 555567, 555711, 557087, 557103, 557215, 557503, 557615, 558015, 558079, 558319,
      558799, 558847, 559551, 559615, 560287, 560623, 561055, 561823, 561871, 561903, 561919, 562143,
      562399, 563055, 564159, 564943, 565887, 566511, 566991, 567023, 567039, 567455, 568015, 568047,
      568783, 568815, 569663, 570831, 570879, 571247, 571903, 572415, 572671, 572735, 572927, 573951,
      574335, 574367, 574719, 574847, 575215, 575551, 575967, 575983, 576207, 576367, 576751, 577391,
      577439, 578335, 579071, 579647, 580079, 580847, 581087, 581743, 581855, 582111, 582527, 582975,
      583039, 583119, 583407, 583743, 583791, 584143, 584175, 584383, 584639, 585263, 585375, 585583,
      585631, 585775, 586751, 587391, 588255, 588399, 588479, 588863, 588911, 589279, 589887, 589935,
      590063, 590495, 590783, 590847, 591167, 591983, 592287, 592335, 592367, 593087, 593439, 593599,
      593967, 595839, 595967, 596127, 596591, 596671, 596959, 596975, 597103, 597471, 598079, 598127,
      598175, 598239, 599007, 599039, 599967, 600175, 600223, 600863, 600895, 601023, 601087, 601279,
      601855, 602047, 602159, 602415, 602879, 603007, 603135, 603695, 604015, 604271, 604415, 604863,
      605151, 605215, 605727, 606143, 606367, 606431, 607199, 608703, 609279, 609983, 609999, 610239,
      611023, 611103, 611375, 611583, 612351, 612799, 613071, 613343, 613791, 613823, 613919, 613935,
      614079, 614559, 614959, 616559, 616575, 616655, 617087, 617455, 618191, 618223, 618655, 618719,
      619215, 619295, 619743, 619775, 620159, 621247, 621263, 621311, 621727, 621759, 621887, 622287,
      623583, 623615, 624255, 624335, 624511, 624767, 625279, 625535, 626415, 626431, 626847, 627407,
      627935, 628271, 629919, 630591, 631103, 631263, 631535, 632287, 632687, 632703, 632991, 633471,
      633727, 633839, 633887, 634479, 634527, 634607, 635375, 635775, 635839, 636543, 637167, 637647,
      637823, 638783, 638911, 639199, 639215, 639295, 639727, 639871, 640031, 640383, 640415, 640479,
      641519, 641663, 642079, 642719, 642799, 645055, 645167, 645375, 645599, 645615, 645887, 646271,
      647391, 647407, 648671, 648751, 648943, 649423, 649711, 650015, 650047, 652223, 652591, 652927,
      653247, 653311, 653519, 653791, 653951, 654143, 654447, 654463, 654527, 654751, 655295, 655391,
      655583, 656319, 656799, 656863, 656943, 657615, 658367, 658623, 659135, 659151, 659231, 660415,
      660527, 661439, 661471, 661551, 661759, 662127, 662687, 662783, 663007, 663199, 663775, 663967,
      663999, 664991, 665807, 665855, 666559, 667071, 667343, 667695, 667839, 667887, 668207, 668671,
      669807, 670143, 670591, 670975, 671135, 671391, 671423, 671679, 672063, 672159, 673535, 674047,
      675231, 675583, 675615, 676031, 676079, 676095, 676735, 676863, 677119, 677583, 677999, 678783,
      680351, 680767, 681471, 681599, 682111, 682191, 682655, 682751, 683167, 683423, 685087, 685311,
      686207, 686975, 687407, 687823, 688111, 688159, 688239, 689119, 689311, 690815, 691183, 691951,
      692127, 692255, 692543, 693119, 693183, 693279, 694831, 695487, 695535, 695599, 696015, 696127,
      696351, 696815, 696959, 697071, 697855, 698095, 698239, 698687, 699007, 699375, 699887, 701375,
      701407, 701631, 702143, 702495, 703359, 703743, 703791, 704127, 704207, 704959, 705279, 705407,
      705695, 705999, 706015, 706031, 706047, 706175, 707007, 707183, 707615, 708639, 709567, 710703,
      710719, 711135, 711871, 711919, 711983, 712351, 712751, 713215, 713599, 714191, 714287, 714399,
      715071, 715455, 715471, 715519, 715711, 716239, 716847, 717039, 717311, 717423, 717439, 717471,
      717503, 717759, 717823, 718015, 718127, 719087, 719471, 720111, 720127, 720255, 720351, 720415,
      720927, 721007, 721391, 721407, 721855, 722175, 722383, 722591, 723007, 723647, 723711, 723775,
      724159, 724767, 724847, 724991, 725615, 725631, 725663, 726015, 726063, 726143, 726687, 727199,
      727279, 727295, 727663, 728735, 729503, 729583, 730367, 730783, 731135, 731199, 731807, 732351,
      732415, 733087, 733375, 733423, 733487, 734255, 734319, 734335, 735359, 735471, 736671, 736703,
      736927, 737695, 737839, 738863, 738975, 739231, 739391, 739775, 739823, 739999, 740159, 740911,
      741567, 741615, 741791, 742127, 742559, 742783, 742815, 743663, 743871, 744383, 744415, 745007,
      745167, 745471, 745887, 745919, 746239, 746751, 747215, 747647, 748271, 748351, 748415, 749103,
      750271, 750559, 750623, 751135, 751839, 751935, 752319, 752447, 752575, 752959, 753023, 753279,
      753775, 753887, 754111, 754175, 754223, 754303, 754655, 754687, 755327, 755455, 755583, 755839,
      756159, 756191, 756847, 757183, 757983, 758479, 758751, 759231, 759327, 759343, 759663, 759679,
      760287, 760959, 761135, 761215, 761535, 761551, 761663, 762335, 762415, 762623, 762879, 763599,
      763647, 763759, 764063, 764623, 764959, 765087, 765887, 767087, 767135, 767519, 767855, 767871,
      768495, 768719, 768751, 769055, 769327, 769743, 769791, 769855, 769919, 770559, 771103, 771231,
      771519, 771791, 771839, 772511, 772543, 772591, 772815, 772975, 773055, 773439, 773999, 774047,
      774175, 774463, 774703, 774895, 775279, 775327, 775807, 776399, 776447, 776511, 776959, 777199,
      777247, 777711, 780031, 780607, 780703, 780783, 781087, 781119, 782079, 782191, 782239, 782815,
      782847, 782975, 783551, 783999, 784079, 784591, 784639, 784703, 785007, 785135, 785391, 785823,
      786159, 786655, 788127, 788383, 788959, 788975, 789311, 789823, 790255, 791679, 792223, 792815,
      794015, 794047, 794095, 794351, 794559, 794847, 795183, 795583, 796063, 796911, 797135, 797311,
      797503, 797567, 797935, 798191, 799199, 799391, 800191, 800223, 800991, 801151, 801215, 801567,
      802239, 802335, 802495, 802751, 803039, 803375, 803775, 803839, 804319, 804559, 804927, 805359,
      805695, 805823, 805871, 805887, 805999, 806591, 807071, 807135, 807871, 808415, 810527, 811567,
      811647, 811711, 811839, 812751, 813215, 813263, 813311, 813519, 814703, 815215, 815263, 815807,
      816351, 817535, 817855, 817951, 818111, 818335, 818431, 818687, 818719, 819423, 819759, 819951,
      820223, 820943, 822271, 822479, 822687, 822719, 822895, 822991, 823023, 823039, 823327, 823407,
      823455, 823711, 824543, 824575, 825311, 825791, 826495, 826527, 826879, 826911, 827007, 827711,
      828031, 828159, 828415, 829135, 829167, 829183, 829599, 830079, 830143, 831519, 831903, 832703,
      832735, 833055, 833215, 833279, 833503, 833567, 834015, 834159, 834687, 835903, 836335, 836767,
      837055, 837087, 837119, 837359, 838255, 838271, 838639, 839407, 840431, 840639, 840895, 841167,
      842367, 842479, 842735, 843231, 843247, 843423, 844527, 845551, 846143] : List ℕ))
    (hc2 : n % 8388608 ∉ ([846239, 846783, 847167, 847919, 848111, 848511, 848831, 849535, 849567, 850399, 850671, 851183,
      851199, 851423, 851951, 851999, 852639, 853471, 853919, 854079, 854255, 855359, 855535, 855551,
      855791, 856111, 856175, 856543, 856703, 857023, 858159, 858591, 858623, 859391, 859615, 860143,
      860191, 861823, 862111, 862207, 862847, 863167, 863231, 863487, 864303, 864735, 864879, 864927,
      865695, 866687, 867583, 867631, 868287, 868863, 869855, 869935, 870271, 871631, 871935, 872223,
      872671, 872703, 873119, 873407, 873727, 873919, 874431, 874943, 875295, 875455, 876063, 876079,
      876223, 876655, 876959, 876991, 877295, 877311, 877823, 878799, 879599, 879647, 880079, 880239,
      880831, 880863, 881311, 881343, 881887, 881919, 882207, 882799, 883487, 883647, 883967, 884351,
      884383, 884415, 885487, 885503, 885743, 886175, 886255, 886431, 886655, 886783, 887935, 888271,
      888367, 888991, 889039, 889071, 890079, 890623, 890943, 891087, 891119, 891359, 892543, 893055,
      893087, 893679, 893759, 893983, 894079, 894831, 894847, 895423, 895679, 895807, 895983, 896031,
      896559, 897231, 898047, 898495, 899183, 899551, 899567, 899823, 899903, 900223, 900255, 900399,
      900991, 901151, 901247, 901615, 901631, 901871, 902015, 902127, 902783, 903583, 903615, 903871,
      904223, 904495, 904751, 905119, 905727, 905967, 905983, 906687, 907119, 907743, 907759, 907823,
      907887, 908271, 908591, 909439, 909631, 909823, 909871, 910207, 911775, 912831, 913711, 913967,
      914735, 914943, 915311, 915935, 916095, 916463, 917487, 917535, 918015, 918399, 918431, 918463,
      919199, 919247, 920031, 920767, 920815, 920879, 921807, 921903, 923007, 923039, 923343, 923503,
      923887, 924271, 925343, 925679, 925727, 927487, 927983, 928495, 928575, 928959, 929279, 929727,
      929983, 930031, 930095, 931231, 931279, 931327, 932463, 933167, 933183, 933535, 933567, 934383,
      934399, 934911, 935423, 935583, 936047, 936095, 936431, 936559, 936687, 936767, 937071, 937151,
      937471, 937919, 938175, 938223, 939055, 939471, 939567, 939967, 940063, 940271, 941055, 941295,
      941375, 941567, 942559, 942639, 942911, 943071, 943231, 943343, 943487, 944191, 944255, 944287,
      944591, 944959, 945311, 945615, 945647, 945775, 946847, 947359, 947759, 949311, 949967, 949999,
      950335, 950751, 950831, 951199, 951263, 951711, 951967, 952015, 952447, 953807, 953967, 954687,
      955439, 955631, 955951, 956415, 956479, 956623, 956655, 956671, 956735, 956975, 957135, 957167,
      957183, 957247, 957503, 957551, 957567, 958159, 958271, 958575, 959023, 959391, 959871, 960047,
      960207, 960255, 960623, 960639, 961311, 961343, 961407, 961855, 961983, 963119, 963263, 963583,
      964063, 964143, 964351, 964719, 964815, 964863, 965231, 965247, 965327, 965375, 965695, 965759,
      965791, 966047, 966351, 966463, 967359, 967551, 967615, 967663, 968127, 968399, 968815, 968831,
      969151, 969503, 970271, 970287, 970431, 971231, 971647, 972239, 972495, 973423, 973439, 973567,
      973935, 973983, 974239, 974367, 974655, 974975, 975007, 975167, 975295, 975407, 975743, 975871,
      976639, 978159, 978463, 978623, 978671, 979247, 979391, 979695, 980127, 980191, 980479, 980639,
      981439, 981615, 981759, 982175, 983199, 983359, 984303, 984783, 985151, 985327, 986303, 986351,
      986367, 986415, 986607, 986863, 987295, 987439, 987583, 987887, 989039, 989503, 989807, 989935,
      989983, 990399, 990703, 991551, 991743, 991983, 992735, 992767, 993023, 993343, 993759, 993919,
      994047, 994495, 994559, 994623, 995631, 995743, 995823, 995951, 998719, 999487, 999919, 1000911,
      1000927, 1001535, 1001631, 1001951, 1001967, 1002111, 1002223, 1002703, 1003423, 1003935, 1003999, 1004191,
      1004223, 1005215, 1006047, 1006831, 1007103, 1007135, 1007519, 1008095, 1008319, 1008607, 1009903, 1011823,
      1012159, 1012959, 1013279, 1013295, 1013439, 1014143, 1014255, 1014463, 1014591, 1015711, 1016815, 1016831,
      1016863, 1017215, 1017279, 1017327, 1017983, 1019439, 1020015, 1020063, 1020607, 1020927, 1020975, 1021151,
      1021167, 1021471, 1021487, 1021567, 1021631, 1021695, 1021999, 1022015, 1022207, 1022399, 1022671, 1022751,
      1022783, 1022847, 1023103, 1023519, 1023807, 1024751, 1025007, 1025023, 1025055, 1025407, 1025583, 1025919,
      1026207, 1026303, 1026751, 1026847, 1027519, 1028655, 1029119, 1029343, 1029663, 1029823, 1030191, 1030255,
      1030303, 1030351, 1030895, 1030911, 1031231, 1031279, 1031551, 1031583, 1031999, 1032063, 1032223, 1032319,
      1032863, 1032895, 1032943, 1033375, 1033663, 1034943, 1035295, 1035567, 1035583, 1035679, 1035711, 1035967,
      1036063, 1036799, 1036847, 1037055, 1037951, 1038031, 1038191, 1038815, 1038847, 1039103, 1039471, 1039903,
      1040287, 1040319, 1041135, 1041727, 1041823, 1042751, 1043071, 1043759, 1043967, 1044159, 1044223, 1044255,
      1044959, 1044991, 1045023, 1045119, 1045663, 1045727, 1045807, 1046143, 1046223, 1046271, 1047007, 1047279,
      1047423, 1047711, 1051967, 1052399, 1052831, 1053215, 1053311, 1053727, 1054367, 1055039, 1055199, 1055615,
      1056303, 1056415, 1056463, 1056703, 1057087, 1057407, 1057519, 1057535, 1058031, 1058111, 1058543, 1059055,
      1059455, 1059567, 1060335, 1060511, 1061103, 1061343, 1061503, 1063711, 1064239, 1064255, 1064895, 1064943,
      1065455, 1065727, 1065855, 1066239, 1066463, 1066911, 1067647, 1067759, 1068159, 1068527, 1069695, 1069855,
      1070111, 1071583, 1071615, 1072063, 1072127, 1072255, 1072431, 1072447, 1073183, 1073199, 1073631, 1074303,
      1074431, 1074559, 1074847, 1075055, 1075407, 1075455, 1076159, 1076735, 1077295, 1077791, 1077871, 1077951,
      1078975, 1079327, 1079535, 1079791, 1079919, 1080095, 1080255, 1081023, 1081391, 1081823, 1082607, 1082879,
      1083039, 1083295, 1083391, 1084015, 1084575, 1084607, 1084831, 1084863, 1085647, 1085663, 1086111, 1086143,
      1086239, 1086511, 1087167, 1087535, 1087695, 1087727, 1087743, 1087983, 1088447, 1088479, 1088575, 1089215,
      1089231, 1090239, 1090799, 1090975, 1092255, 1092287, 1092383, 1093071, 1093375, 1093743, 1093839, 1093951,
      1094399, 1094783, 1095359, 1095423, 1095727, 1095887, 1095935, 1096703, 1096943, 1097119, 1098623, 1100191,
      1100287, 1100575, 1100927, 1101055, 1101599, 1102047, 1102543, 1102575, 1102719, 1103231, 1103743, 1104879,
      1105055, 1105311, 1105599, 1106815, 1108383, 1109551, 1109791, 1111007, 1111167, 1111199, 1111423, 1111487,
      1112191, 1112687, 1113071, 1113119, 1113391, 1113839, 1114095, 1114143, 1114159, 1114431, 1114559, 1115007,
      1115903, 1116031, 1116287, 1116575, 1116639, 1117295, 1117343, 1117375, 1117679, 1117695, 1118847, 1119791,
      1120127, 1120383, 1120575, 1120879, 1121247, 1121263, 1121471, 1121839, 1121999, 1122031, 1122111, 1122287,
      1122335, 1122943, 1123071, 1123647, 1123807, 1123839, 1123967, 1124079, 1124095, 1125071, 1125407, 1125487,
      1125535, 1125567, 1126703, 1126719, 1127023, 1127071, 1127103, 1127455, 1127887, 1127903, 1127935, 1128303,
      1128479, 1129071, 1129439, 1129503, 1129775, 1130559, 1131391, 1131455, 1131775, 1131903, 1131983, 1133423,
      1133759, 1134079, 1134111, 1134447, 1134911, 1135263, 1135295, 1135311, 1135647, 1136079, 1136095, 1137151,
      1137407, 1137599, 1137967, 1138143, 1138175, 1138799, 1138911, 1139743, 1140591, 1140847, 1141183, 1141199,
      1141359, 1141615, 1141695, 1142223, 1142383, 1142687, 1142831, 1143455, 1143503, 1144831, 1145455, 1145535,
      1145791, 1145967, 1145983, 1146095, 1147039, 1147375, 1147903, 1148463, 1148575, 1148831, 1149055, 1149807,
      1150143, 1150415, 1150511, 1150575, 1150975, 1151471, 1151487, 1151727, 1151743, 1151775, 1152239, 1152303,
      1152559, 1153231, 1153263, 1154543, 1154879, 1155199, 1155231, 1155775, 1156511, 1157279, 1157567, 1158703,
      1158767, 1158815, 1159279, 1159407, 1159583, 1160751, 1160863, 1162367, 1162735, 1162783, 1163071, 1163391,
      1163487, 1163503, 1163711, 1163935, 1163967, 1164671, 1164703, 1164847, 1165311, 1165439, 1165551, 1165727,
      1165759, 1165791, 1165823, 1166335, 1166591, 1166895, 1167007, 1167103, 1167471, 1167583, 1168127, 1168511,
      1169263, 1169279, 1169375, 1170175, 1170415, 1170559, 1170975, 1171263, 1171583, 1171679, 1171695, 1172159,
      1172799, 1173119, 1173615, 1173919, 1174143, 1174223, 1174511, 1174783, 1175663, 1175999, 1176703, 1176799,
      1176959, 1177215, 1177455, 1177823, 1177983, 1178367, 1178607, 1178655, 1178735, 1179071, 1180287, 1180991,
      1181567, 1181823, 1182463, 1182831, 1182927, 1183423, 1183439, 1183599, 1183903, 1184159, 1184191, 1184799,
      1185327, 1185647, 1185759, 1186015, 1186175, 1186975, 1187375, 1187647, 1188335, 1188607, 1189631, 1190943,
      1191071, 1191119, 1191583, 1191631, 1191839, 1192431, 1192895, 1193119, 1194015, 1195967, 1196271, 1196351,
      1196799, 1197551, 1197567, 1198575, 1198703, 1200447, 1200927, 1201391, 1201823, 1201919, 1202111, 1202175,
      1202207, 1202239, 1202383, 1202495, 1202687, 1202943, 1203327, 1203711, 1204127, 1204719, 1205279, 1205631,
      1205743, 1205759, 1205919, 1206127, 1206479, 1206511, 1206895, 1207919, 1209119, 1210431, 1210863, 1211455,
      1211519, 1211631, 1212287, 1212319, 1213119, 1213855, 1213935, 1214367, 1215103, 1215167, 1215343, 1216111,
      1217007, 1217023, 1217151, 1217471, 1217775, 1218559, 1218623, 1219055, 1219647, 1219695, 1219711, 1219823,
      1219967, 1220031, 1220079, 1221023, 1222015, 1224399, 1224431, 1224447, 1225215, 1225599, 1225663, 1225727,
      1225839, 1226431, 1226863, 1227583, 1227647, 1227839, 1227903, 1227935, 1228031, 1228271, 1229503, 1230271,
      1230383, 1231551, 1231999, 1232319, 1232575, 1232639, 1233055, 1233103, 1233119, 1233151, 1233791, 1234079,
      1234175, 1234303, 1234911, 1234991, 1235903, 1236079, 1236127, 1236511, 1236671, 1237311, 1237439, 1237695,
      1238495, 1238575, 1239151, 1239743, 1240319, 1240511, 1240767, 1240815, 1241199, 1241343, 1241631, 1241647,
      1242111, 1242143, 1242223, 1242335, 1242495, 1242559, 1242655, 1242879, 1243455, 1243519, 1243583, 1243967,
      1244319, 1244351, 1244463, 1244879, 1245215, 1245503, 1246847, 1247391, 1248367, 1248415, 1248463, 1249007,
      1249055, 1249439, 1249535, 1249695, 1249823, 1249919, 1250463, 1251023, 1251487, 1251711, 1252031, 1252543,
      1252863, 1253695, 1253791, 1254527, 1254879, 1254911, 1256063, 1256175, 1256191, 1256559, 1256607, 1256895,
      1257791, 1258031, 1259839, 1260271, 1260415, 1260863, 1261983, 1262063, 1262463, 1262719, 1263055, 1263071,
      1263087, 1264031, 1264255, 1264367, 1264575, 1265135, 1265567, 1265983, 1266303, 1267407, 1267775, 1268671,
      1268719, 1268975, 1269055, 1269215, 1269375, 1269807, 1270239, 1270255, 1271279, 1271679, 1272479, 1272511,
      1272559, 1272687, 1273327, 1273791, 1273855, 1274351, 1274911, 1275343, 1275519, 1275967, 1276031, 1276111,
      1276399, 1276415, 1276863, 1277247, 1277823, 1277999, 1278063, 1278431, 1278463, 1279471, 1279535, 1280063,
      1280703, 1280831, 1281055, 1281215, 1281663, 1282047, 1282687, 1283071, 1283119, 1283199, 1283327, 1283535,
      1284143, 1284159, 1284351, 1284607, 1285055, 1285423, 1286591, 1286623, 1287727, 1288895, 1288991, 1289711,
      1290175, 1290431, 1290943, 1291231, 1291567, 1291727, 1291775, 1292335, 1292447, 1292495, 1292543, 1292735,
      1293311, 1293695, 1293727, 1293759, 1293983, 1294271, 1294783, 1294895, 1295599, 1296799, 1296831, 1297087,
      1297183, 1297407, 1297663, 1297951, 1298207, 1298543, 1298671, 1299967, 1300687, 1300735, 1301439, 1301487,
      1301919, 1304191, 1304271, 1304687, 1304703, 1304783, 1304991, 1305295, 1305343, 1305375, 1305407, 1305583,
      1305727, 1305855, 1306143, 1306223, 1306399, 1307759, 1307807, 1308063, 1308191, 1308927, 1309679, 1310111,
      1310783, 1310831, 1310879, 1311215, 1311359, 1311711, 1312383, 1312895, 1312927, 1313183, 1313535, 1313599,
      1313919, 1313999, 1314671, 1314719, 1315071, 1315231, 1315567, 1315871, 1315967, 1315999, 1316399, 1316735,
      1317183, 1317871, 1318015, 1318303, 1318335, 1318719, 1318975, 1319023, 1319407, 1319471, 1319743, 1320063,
      1320607, 1320831, 1321711, 1321855, 1322191, 1322431, 1322911, 1323455, 1323567, 1324591, 1325295, 1325375,
      1325775, 1325807, 1326111, 1326383, 1326399, 1326527, 1326799, 1327663, 1327935, 1327999, 1328095, 1328575,
      1328847, 1329567, 1329631, 1329647, 1329903, 1330207, 1330495, 1332255, 1332863, 1332943, 1333455, 1333807,
      1334015, 1334143, 1334255, 1334575, 1334591, 1334943, 1335455, 1335775, 1335935, 1336351, 1336991, 1337039,
      1338991, 1339327, 1339583, 1339871, 1339887, 1340287, 1340719, 1341647, 1341663, 1341679, 1341999, 1342159,
      1342207, 1342847, 1342975, 1343359, 1343519, 1343711, 1343967, 1344159, 1345183, 1346751, 1347183, 1347199,
      1347615, 1347823, 1348079, 1348095, 1349023, 1349839, 1349871, 1350783, 1351039, 1351167, 1351327, 1351583,
      1351615, 1351727, 1352351, 1354527, 1354751, 1355375, 1355423, 1355807, 1355935, 1356271, 1356287, 1356911,
      1356927, 1356959, 1356991, 1357263, 1357311, 1358031, 1358079, 1358623, 1358975, 1359039, 1360111, 1360543,
      1361311, 1361343, 1361663, 1361983, 1362719, 1363183, 1363199, 1363615, 1364127, 1364175, 1365103, 1365151,
      1365183, 1365439, 1365503, 1365551, 1366335, 1366463, 1367167, 1367455, 1367535, 1367599, 1368303, 1369503,
      1370175, 1371759, 1372415, 1373311, 1374527, 1375039, 1375791, 1376319, 1376479, 1377007, 1378047, 1378431,
      1380047, 1380079, 1380383, 1380463, 1381935, 1382335, 1382367, 1383167, 1383551, 1383935, 1383983, 1384063,
      1384255, 1384559, 1385087, 1385215, 1385439, 1385471, 1385599, 1385887, 1386223, 1386239, 1386351, 1386367,
      1386607, 1387135, 1387199, 1387967, 1388239, 1389087, 1389103, 1389759, 1390127, 1390975, 1391071, 1391231,
      1391295, 1391487, 1393407, 1393631, 1393791, 1393823, 1394111, 1394143, 1394543, 1394559, 1395135, 1395567,
      1395647, 1395743, 1397231, 1397503, 1397695, 1398479, 1399279, 1399295, 1399503, 1399551, 1399775, 1400287,
      1400319, 1401583, 1401599, 1401887, 1402015, 1402367, 1402735, 1403199, 1403759, 1403839, 1403935, 1404143,
      1404975, 1405567, 1405823, 1406255, 1406415, 1407007, 1407695, 1407743, 1408255, 1408543, 1408639, 1409695,
      1409775, 1409791, 1409951, 1410207, 1410543, 1410559, 1410975, 1411391, 1411583, 1411695, 1411951, 1412095,
      1412351, 1412607, 1413615, 1413631, 1413759, 1414015, 1414383, 1414399, 1414447, 1415231, 1415647, 1415663,
      1416431, 1416687, 1416831, 1416863, 1417263, 1417887, 1417919, 1419583, 1419967, 1420015, 1420783, 1421423,
      1421471, 1421551, 1421807, 1421983, 1422751, 1422975, 1423007, 1423391, 1423807, 1423839, 1423855, 1424575,
      1424623, 1424703, 1424879, 1424927, 1425087, 1425455, 1426079, 1426111, 1426335, 1426431, 1426671, 1426943,
      1427567, 1427695, 1428079, 1428159, 1428463, 1428479, 1428607, 1429615, 1429727, 1430463, 1430911, 1431999,
      1432511, 1432767, 1433119, 1433135, 1433279, 1433647, 1434079, 1434303, 1434879, 1435007, 1435775, 1435807,
      1436143, 1436351, 1436655, 1436831, 1437807, 1438943, 1439103, 1439871, 1440127, 1440447, 1441007, 1441023,
      1441327, 1441727, 1441855, 1441903, 1442015, 1442783, 1442815, 1443279, 1443711, 1443951, 1444975, 1445023,
      1445423, 1446047, 1446095, 1446207, 1447295, 1447327, 1448063, 1448143, 1448319, 1448447, 1448687, 1449519,
      1450047, 1450095, 1450111, 1451263, 1451423, 1451887, 1452191, 1452239, 1452287, 1452479, 1452703, 1452735,
      1452783, 1452831, 1453087, 1453167, 1453215, 1454399, 1454527, 1455519, 1456383, 1456623, 1457455, 1457471,
      1457903, 1458687, 1458943, 1459759, 1460079, 1460479, 1460639, 1460895, 1460975, 1461359, 1461567, 1461663,
      1461967, 1462271, 1462591, 1463039, 1463935, 1464063, 1464175, 1464479, 1464815, 1464943, 1465327, 1465663,
      1465759, 1466015, 1466527, 1466815, 1466847, 1468271, 1469167, 1469855, 1470655, 1470703, 1470767, 1470943,
      1471455, 1471967, 1473007, 1473407, 1473855, 1474207, 1474287, 1474543, 1475007, 1475039, 1475055, 1475743,
      1476255, 1476847, 1477119, 1477503, 1477759, 1477871, 1478271, 1478383, 1478895, 1479295, 1479551, 1479647,
      1480575, 1480911, 1480943, 1481199, 1482655, 1482687, 1482783, 1483231, 1483583, 1484255, 1485119, 1485519,
      1485551, 1485599, 1485631, 1486079, 1486783, 1488319, 1488351, 1488767, 1488927, 1489103, 1489151, 1489519,
      1489535, 1489695, 1489951, 1490239, 1490623, 1491455, 1491583, 1491871, 1491903, 1493711, 1493791, 1494895,
      1494943, 1495247, 1495295, 1495455, 1495999, 1496447, 1496511, 1496527, 1496623, 1497295, 1497647, 1497711,
      1497727, 1498047, 1498143, 1498303, 1498527, 1498623, 1499183, 1499615, 1499695, 1500127, 1500543, 1501295,
      1501647, 1501983, 1502447, 1502463, 1502671, 1502831, 1502879, 1503087, 1503135, 1503487, 1503535, 1503647,
      1503855, 1503903, 1504639, 1504767, 1505503, 1505535, 1505983, 1506367, 1506543, 1507023, 1507551, 1507567,
      1508351, 1508607, 1508815, 1509071, 1509487, 1509583, 1509839, 1510335, 1510511, 1510607, 1510639, 1510655,
      1511679, 1511727, 1511839, 1512047, 1512095, 1512687, 1513215, 1513407, 1513471, 1513679, 1513695, 1514175,
      1514191, 1514239, 1514607, 1514911, 1516799, 1516959, 1517311, 1517727, 1518031, 1518367, 1518399, 1518463,
      1518703, 1518751, 1518799, 1520031, 1520159, 1520383, 1520799, 1521919, 1522303, 1522847, 1523439, 1523583,
      1523695, 1524415, 1524607, 1524895, 1525295, 1525919, 1526175, 1526431, 1526991, 1527343, 1527423, 1527503,
      1528127, 1530175, 1530863, 1531295, 1531327, 1531391, 1531775, 1531935, 1532223, 1532463, 1532543, 1532895,
      1534015, 1534271, 1535535, 1535695, 1535727, 1536447, 1536511, 1536639, 1536895, 1537487, 1537503, 1537583,
      1537663, 1539583, 1539967, 1540543, 1541023, 1541103, 1541151, 1541839, 1542207, 1542591, 1543039, 1543151,
      1543359, 1543423, 1543679, 1543807, 1543887, 1544223, 1545087, 1545183, 1545247, 1545455, 1545679, 1545855,
      1545887, 1546095, 1546111, 1546207, 1546959, 1547775, 1549215, 1549295, 1549343, 1549551, 1549791, 1550447,
      1550463, 1550575, 1551055, 1551615, 1551823, 1552415, 1552895, 1553599, 1553871, 1553919, 1554287, 1554303,
      1554399, 1554463, 1555199, 1555487, 1555647, 1555759, 1556415, 1556527, 1556991, 1557151, 1557183, 1557247,
      1557503, 1558015, 1558639, 1559151, 1559807, 1559855, 1560431, 1561087, 1561535, 1561791, 1562111, 1563679,
      1563839, 1564159, 1564191, 1564575, 1564607, 1565695, 1566367, 1566447, 1566847, 1566879, 1566927, 1567999,
      1568047, 1568367, 1568671, 1569183, 1570015, 1570335, 1570495, 1570815, 1571311, 1571647, 1572079, 1572095,
      1573855, 1573871, 1574351, 1575039, 1575071, 1575119, 1575407, 1575871, 1576143, 1576383, 1577119, 1577375,
      1578223, 1578543, 1579247, 1579759, 1580511, 1580591, 1580863, 1581183, 1581807, 1582111, 1582207, 1582639,
      1583551, 1583567, 1583775, 1584063, 1584335, 1584447, 1584575, 1585199, 1585599, 1585711, 1586175, 1586735,
      1586943, 1587311, 1587919, 1587951, 1588095, 1588191, 1589119, 1589471, 1589951, 1590015, 1590239, 1590399,
      1590831, 1591167, 1591967, 1592127, 1592623, 1592639, 1593023, 1593823, 1593855, 1594063, 1594623, 1594751,
      1595007, 1595087, 1595503, 1595551, 1595871, 1596159, 1596287, 1597311, 1597887, 1597999, 1598495, 1598591,
      1599343, 1599359, 1600543, 1602015, 1602031, 1602047, 1602079, 1602431, 1602527, 1602815, 1603231, 1603263,
      1603695, 1604079, 1604303, 1604351, 1604767, 1605503, 1605663, 1606079, 1606399, 1607375, 1607919, 1608687,
      1608735, 1608815, 1609199, 1609423, 1609471, 1610223, 1610239, 1610447, 1610719, 1610783, 1611199, 1611423,
      1611455, 1611743, 1612271, 1612287, 1612575, 1612959, 1613727, 1613759, 1614143, 1614575, 1615615, 1615743,
      1616111, 1616127, 1616591, 1616623, 1616879, 1617055, 1617391, 1618415, 1618431, 1619247, 1619935, 1620463,
      1620767, 1621183, 1621311, 1621631, 1621759, 1622335, 1622527, 1622783, 1623295, 1623423, 1624559, 1624703,
      1624783, 1625119, 1625503, 1625839, 1625967, 1626015, 1626431, 1627519, 1628639, 1630319, 1630431, 1630687,
      1631903, 1634159, 1634207, 1635631, 1635711, 1636591, 1636847, 1637247, 1637439, 1638447, 1638463, 1638511,
      1638639, 1639903, 1640911, 1641583, 1641599, 1641919, 1642015, 1642175, 1643455, 1643567, 1643903, 1644287,
      1644543, 1644591, 1644799, 1645439, 1645679, 1645823, 1646047, 1646239, 1646287, 1646655, 1646703, 1646751,
      1646815, 1647423, 1647551, 1647743, 1649439, 1649471, 1649775, 1649823, 1650623, 1650879, 1650927, 1651231,
      1651327, 1651391, 1651455, 1651583, 1651759, 1651839, 1652479, 1652991, 1654015, 1654175, 1654431, 1654767,
      1654815, 1654847, 1654943, 1655615, 1655679, 1655935, 1655967, 1656063, 1657279, 1657855, 1657967, 1658111,
      1658399, 1658655, 1658815, 1659071, 1659119, 1659199, 1659583, 1659951, 1660159, 1660287, 1660319, 1661487,
      1661919, 1662367, 1662399, 1662495, 1663007, 1663135, 1663535, 1664159, 1665343, 1665471, 1665663, 1665919,
      1666559, 1666767, 1666799, 1667231, 1667695, 1667711, 1669231, 1669679, 1669743, 1670335, 1670895, 1671327,
      1672351, 1672431, 1672911, 1672959, 1673535, 1674111, 1674351, 1674431, 1674447, 1674735, 1674751, 1675679,
      1675903, 1675935, 1675983, 1676015, 1676031, 1676511, 1676735, 1679055, 1679407] : List ℕ))
    (hc3 : n % 8388608 ∉ ([1680111, 1680623, 1681279, 1681727, 1682047, 1682159, 1682303, 1682415, 1682591, 1682895, 1684127, 1684415,
      1684959, 1686143, 1686847, 1687247, 1687295, 1687599, 1688511, 1689055, 1689215, 1690079, 1690095, 1690111,
      1690479, 1690655, 1690879, 1691679, 1691967, 1692351, 1693567, 1693631, 1694335, 1694447, 1694655, 1695023,
      1695791, 1696223, 1696255, 1696799, 1697023, 1697087, 1697519, 1697855, 1698287, 1699071, 1699135, 1699375,
      1700799, 1701055, 1701167, 1701823, 1701887, 1702367, 1702511, 1702943, 1703039, 1703999, 1704159, 1704447,
      1705279, 1705375, 1706111, 1706943, 1707215, 1707263, 1707551, 1707567, 1707807, 1708447, 1708511, 1708527,
      1708543, 1709615, 1710015, 1711071, 1711583, 1711775, 1711935, 1712191, 1712239, 1712255, 1712351, 1712543,
      1712575, 1712831, 1713087, 1713407, 1713567, 1714287, 1714623, 1714975, 1715135, 1715407, 1715439, 1715871,
      1716159, 1716271, 1716335, 1716415, 1716639, 1717247, 1718127, 1718383, 1718527, 1718975, 1719263, 1719839,
      1720479, 1720559, 1722015, 1722431, 1722783, 1723263, 1723391, 1723599, 1723647, 1724159, 1724351, 1724415,
      1724655, 1725135, 1725183, 1725215, 1725311, 1725487, 1725695, 1726319, 1726463, 1726703, 1727231, 1727263,
      1727471, 1727615, 1727903, 1728671, 1728927, 1729567, 1729855, 1731327, 1731391, 1732767, 1733327, 1733407,
      1733663, 1733887, 1735359, 1735807, 1736575, 1737711, 1737727, 1737759, 1739263, 1739647, 1739759, 1739983,
      1740415, 1740527, 1740703, 1741215, 1741295, 1741311, 1741695, 1742463, 1742719, 1744063, 1744175, 1745455,
      1745647, 1745663, 1745903, 1745919, 1745951, 1746047, 1746431, 1746815, 1747103, 1747583, 1747839, 1747951,
      1748687, 1748719, 1748735, 1749503, 1749887, 1750559, 1750655, 1750911, 1751071, 1752095, 1752703, 1752783,
      1753311, 1753727, 1753855, 1753983, 1754495, 1754575, 1754591, 1754607, 1754623, 1754831, 1755759, 1756191,
      1756463, 1756927, 1757695, 1757983, 1758143, 1759167, 1759199, 1759295, 1759711, 1759983, 1760287, 1760447,
      1760495, 1761215, 1761503, 1762335, 1762687, 1762751, 1762767, 1762783, 1763071, 1763791, 1764655, 1764671,
      1764975, 1765023, 1766335, 1766703, 1767039, 1767359, 1767663, 1768175, 1768511, 1768559, 1768639, 1768687,
      1768703, 1768831, 1769407, 1769711, 1770431, 1770911, 1770959, 1771167, 1771423, 1771983, 1772223, 1772479,
      1772735, 1772863, 1773247, 1773567, 1774047, 1774063, 1774079, 1774591, 1774639, 1775551, 1775615, 1775871,
      1776239, 1776751, 1776799, 1777135, 1777311, 1778815, 1779615, 1779919, 1779967, 1780175, 1780383, 1780735,
      1781247, 1781951, 1781999, 1782239, 1782655, 1782911, 1783935, 1784991, 1785247, 1785279, 1785503, 1785791,
      1786175, 1786415, 1787007, 1787375, 1787439, 1787807, 1788159, 1788575, 1789343, 1789647, 1790143, 1790175,
      1790191, 1790207, 1790847, 1791359, 1791391, 1792063, 1792799, 1793727, 1794367, 1794463, 1794495, 1794751,
      1795199, 1795311, 1795567, 1795791, 1796223, 1796303, 1796735, 1796767, 1796799, 1796991, 1797535, 1797839,
      1797871, 1798255, 1798367, 1799039, 1799135, 1800255, 1800319, 1800575, 1800895, 1800991, 1801087, 1801407,
      1802303, 1802687, 1802799, 1803231, 1803263, 1803823, 1803903, 1804031, 1804927, 1804991, 1805295, 1805423,
      1806031, 1806447, 1806559, 1806975, 1807231, 1807295, 1807327, 1807807, 1808351, 1808831, 1809599, 1809951,
      1810111, 1810127, 1810239, 1810543, 1810879, 1811583, 1811935, 1811967, 1812175, 1812639, 1813199, 1813663,
      1815487, 1815519, 1815775, 1816543, 1817791, 1817855, 1817903, 1818319, 1818367, 1819071, 1819135, 1819391,
      1819679, 1820111, 1821391, 1821551, 1822575, 1822623, 1822751, 1823039, 1824815, 1825727, 1825983, 1826031,
      1826287, 1826975, 1827567, 1828303, 1828479, 1829583, 1829631, 1830767, 1830815, 1831535, 1831663, 1831679,
      1831935, 1832127, 1832399, 1833167, 1833583, 1833599, 1834735, 1834991, 1835039, 1835071, 1835503, 1835967,
      1836495, 1836671, 1836703, 1837823, 1838399, 1838719, 1838879, 1838959, 1839007, 1839727, 1839775, 1841311,
      1841391, 1841631, 1842927, 1843183, 1843231, 1843263, 1843311, 1843615, 1843695, 1844159, 1844783, 1844895,
      1845727, 1845759, 1845919, 1846079, 1846511, 1846783, 1847199, 1847775, 1847999, 1848319, 1848799, 1849455,
      1849471, 1849567, 1849583, 1850911, 1851455, 1851807, 1852351, 1853343, 1853503, 1853855, 1854111, 1854271,
      1854447, 1854975, 1855007, 1855647, 1856191, 1856895, 1856991, 1857647, 1857743, 1858543, 1859743, 1860143,
      1860847, 1861759, 1862079, 1862399, 1862815, 1863119, 1863215, 1863615, 1864351, 1864671, 1864735, 1864927,
      1865839, 1865935, 1865951, 1866431, 1866527, 1867055, 1867135, 1867455, 1867519, 1867839, 1867935, 1868223,
      1868287, 1868335, 1868527, 1868767, 1868799, 1869183, 1869519, 1869823, 1869983, 1870271, 1870959, 1871055,
      1871311, 1871487, 1872031, 1872079, 1872095, 1872191, 1872287, 1872623, 1872639, 1872863, 1872927, 1873343,
      1875247, 1875327, 1875647, 1876079, 1876463, 1876607, 1876735, 1876991, 1877711, 1877743, 1877759, 1878175,
      1878735, 1878767, 1879199, 1880271, 1880479, 1881199, 1881247, 1881631, 1881967, 1882111, 1882831, 1883247,
      1883455, 1883903, 1884911, 1885167, 1885343, 1885935, 1885951, 1886655, 1886687, 1886927, 1887791, 1888111,
      1888575, 1889391, 1889439, 1890559, 1890623, 1891055, 1891807, 1892479, 1892511, 1892831, 1893311, 1893695,
      1894047, 1894127, 1894719, 1895231, 1895359, 1895743, 1896047, 1896303, 1896351, 1896495, 1896687, 1896943,
      1897087, 1897199, 1897343, 1898111, 1898735, 1898815, 1899247, 1899903, 1899935, 1899999, 1900271, 1900527,
      1901215, 1901439, 1901887, 1902495, 1903087, 1903423, 1903919, 1903935, 1904255, 1904639, 1904671, 1904687,
      1905119, 1905711, 1905791, 1906543, 1906623, 1906943, 1907839, 1908159, 1908191, 1908223, 1908463, 1908767,
      1909295, 1909695, 1911263, 1911295, 1911583, 1911743, 1911807, 1912767, 1912879, 1913311, 1913903, 1913967,
      1913983, 1914047, 1914271, 1914319, 1914335, 1914367, 1915103, 1915135, 1915503, 1916095, 1916319, 1916351,
      1916863, 1917151, 1917487, 1917887, 1918399, 1918671, 1919471, 1919935, 1920191, 1920511, 1920959, 1921247,
      1921279, 1921439, 1921823, 1922095, 1922207, 1922303, 1922511, 1922527, 1923071, 1923519, 1923871, 1924511,
      1924639, 1924655, 1926863, 1927375, 1928063, 1928175, 1928655, 1929887, 1929919, 1930015, 1930111, 1930463,
      1930495, 1931583, 1932063, 1932095, 1932223, 1932831, 1933951, 1933983, 1934719, 1935103, 1935231, 1936255,
      1936383, 1936591, 1937567, 1937823, 1938303, 1938655, 1938687, 1940287, 1940607, 1940639, 1942143, 1942175,
      1942255, 1942655, 1942911, 1943279, 1943407, 1943423, 1944223, 1944447, 1944559, 1944607, 1945023, 1945327,
      1945759, 1946015, 1946159, 1946495, 1946863, 1947183, 1948095, 1948479, 1948735, 1948783, 1948863, 1950015,
      1950447, 1950879, 1951167, 1951471, 1951871, 1952623, 1952703, 1952751, 1952799, 1953471, 1953519, 1953823,
      1954351, 1954543, 1955535, 1956287, 1956319, 1956335, 1956591, 1956847, 1956975, 1957055, 1957343, 1957359,
      1957423, 1957695, 1958015, 1958783, 1959391, 1959663, 1960255, 1960351, 1960895, 1961279, 1961407, 1961663,
      1961727, 1962031, 1962287, 1962431, 1962543, 1962623, 1962879, 1962975, 1963199, 1963311, 1963519, 1963727,
      1964511, 1964799, 1965215, 1965247, 1965535, 1965615, 1966063, 1966111, 1966527, 1967567, 1967583, 1969087,
      1969391, 1969903, 1970223, 1970287, 1970623, 1970655, 1971135, 1971919, 1972735, 1973727, 1973919, 1974255,
      1974303, 1974319, 1974591, 1974975, 1976175, 1976959, 1976991, 1977023, 1977039, 1977279, 1977535, 1977839,
      1977855, 1978415, 1978479, 1978559, 1978607, 1978671, 1978863, 1979423, 1980799, 1980911, 1981631, 1981695,
      1981983, 1982111, 1982143, 1983967, 1984367, 1985007, 1985151, 1985183, 1985519, 1985535, 1985695, 1986047,
      1986415, 1986719, 1986751, 1986799, 1987839, 1988143, 1988255, 1989103, 1989407, 1990303, 1990559, 1991407,
      1991423, 1991487, 1991647, 1991919, 1991935, 1992943, 1993375, 1993711, 1993887, 1994191, 1994223, 1994351,
      1994655, 1994911, 1994943, 1994991, 1995071, 1995423, 1995455, 1995743, 1996031, 1996927, 1998463, 1998495,
      1998543, 1998751, 1998911, 1999295, 1999599, 2000767, 2001023, 2001903, 2002047, 2002383, 2003183, 2003263,
      2003647, 2003935, 2004527, 2005039, 2005471, 2005551, 2005759, 2006655, 2006735, 2007151, 2007807, 2007871,
      2008191, 2009759, 2009791, 2009807, 2009839, 2010095, 2010143, 2010431, 2011839, 2012127, 2012607, 2013231,
      2013663, 2013903, 2014015, 2014271, 2014335, 2014527, 2014911, 2014927, 2015039, 2015679, 2015999, 2016127,
      2016239, 2016703, 2017727, 2017999, 2018751, 2018847, 2018863, 2019007, 2019103, 2019183, 2019807, 2020079,
      2020479, 2020799, 2021935, 2022143, 2022511, 2023551, 2023583, 2023903, 2024319, 2026191, 2026239, 2026943,
      2027039, 2027295, 2027375, 2027423, 2028063, 2028079, 2028271, 2028511, 2029215, 2029311, 2030191, 2030751,
      2031039, 2031775, 2032063, 2032111, 2032127, 2033567, 2033727, 2034143, 2034175, 2034431, 2034559, 2034879,
      2034991, 2035567, 2035919, 2036255, 2036463, 2037151, 2037455, 2037615, 2037967, 2038383, 2038559, 2040127,
      2040303, 2041151, 2041471, 2041503, 2041759, 2041919, 2042335, 2042495, 2042575, 2042655, 2043071, 2043135,
      2043391, 2043807, 2044095, 2044207, 2044959, 2045343, 2046191, 2046207, 2046591, 2047279, 2047647, 2047727,
      2049503, 2049695, 2049951, 2050111, 2050527, 2050543, 2051231, 2051567, 2051951, 2052287, 2052319, 2052335,
      2052351, 2052511, 2052735, 2053151, 2053503, 2053567, 2054383, 2055471, 2055583, 2055871, 2056239, 2056303,
      2057023, 2057455, 2058303, 2058703, 2059071, 2059759, 2060191, 2060511, 2060607, 2061791, 2061855, 2062015,
      2062559, 2063039, 2063743, 2064431, 2064447, 2065311, 2065407, 2065791, 2066079, 2066559, 2067327, 2067391,
      2067567, 2067711, 2068703, 2069279, 2069951, 2070047, 2070063, 2070591, 2070735, 2070767, 2071087, 2071359,
      2071423, 2071487, 2071679, 2071935, 2072255, 2072383, 2072687, 2072735, 2073135, 2073503, 2073599, 2073983,
      2074015, 2074735, 2074751, 2074783, 2075327, 2075807, 2075903, 2076095, 2077231, 2077375, 2077423, 2077695,
      2077807, 2077855, 2078239, 2078399, 2078767, 2078831, 2079343, 2079471, 2079743, 2079807, 2079855, 2080463,
      2080511, 2080575, 2080639, 2080799, 2081791, 2082239, 2082511, 2082559, 2082927, 2084159, 2084383, 2084543,
      2084559, 2084639, 2085183, 2085999, 2086015, 2086047, 2086143, 2086351, 2086527, 2086607, 2087231, 2087535,
      2087679, 2088047, 2088447, 2089119, 2089983, 2090399, 2090735, 2090751, 2091167, 2091487, 2092031, 2092271,
      2092543, 2092575, 2092735, 2092799, 2093359, 2093471, 2093535, 2093567, 2093807, 2093823, 2094207, 2094543,
      2094591, 2094719, 2095423, 2095743, 2095855, 2096287, 2096575, 2096879, 2097311, 2098079, 2098111, 2098159,
      2099615, 2100095, 2100159, 2100207, 2100463, 2100543, 2100975, 2101551, 2101887, 2101999, 2102511, 2102943,
      2103167, 2104047, 2104303, 2104799, 2105071, 2105279, 2105663, 2106303, 2106399, 2107135, 2107455, 2107631,
      2107871, 2108031, 2108351, 2108735, 2109487, 2109919, 2110943, 2111519, 2112287, 2112543, 2112831, 2113407,
      2113471, 2114031, 2114239, 2114495, 2115039, 2115071, 2115647, 2115695, 2116063, 2116207, 2116223, 2116335,
      2116543, 2116911, 2118111, 2118143, 2118911, 2119135, 2119215, 2119711, 2120639, 2120703, 2121007, 2121215,
      2121343, 2121599, 2122207, 2122719, 2123007, 2123903, 2123983, 2124031, 2124399, 2126271, 2126335, 2127103,
      2127391, 2127407, 2127519, 2127903, 2128383, 2128671, 2129135, 2129439, 2130911, 2131327, 2131455, 2131615,
      2132127, 2132207, 2132591, 2132847, 2132927, 2132975, 2132991, 2133199, 2133407, 2133439, 2134127, 2134431,
      2134719, 2135087, 2135279, 2135295, 2135583, 2135711, 2136111, 2136319, 2136783, 2136815, 2136831, 2136863,
      2137055, 2137583, 2137631, 2139135, 2140399, 2140415, 2140831, 2140863, 2140959, 2141167, 2141503, 2141807,
      2141855, 2142399, 2142623, 2143231, 2143455, 2143775, 2143935, 2143999, 2144255, 2144303, 2144367, 2144463,
      2144975, 2145007, 2145023, 2145391, 2145519, 2145695, 2145775, 2145951, 2146543, 2147007, 2147071, 2147311,
      2147743, 2147887, 2148767, 2149359, 2149695, 2149791, 2150047, 2150175, 2150639, 2150879, 2151679, 2152063,
      2153199, 2153599, 2154015, 2154399, 2154735, 2154943, 2155199, 2155247, 2155935, 2157695, 2157887, 2158367,
      2158703, 2159071, 2159087, 2159583, 2159743, 2159775, 2159839, 2160031, 2160767, 2161023, 2161087, 2161135,
      2161391, 2161535, 2161647, 2162671, 2162719, 2163135, 2165215, 2165743, 2166063, 2166079, 2166207, 2166255,
      2166271, 2166479, 2166943, 2167263, 2167423, 2168255, 2168575, 2168799, 2168959, 2169151, 2169215, 2169311,
      2169343, 2169631, 2169727, 2170815, 2170863, 2170911, 2172223, 2172543, 2173647, 2173695, 2174671, 2175167,
      2175455, 2175599, 2175615, 2175647, 2176031, 2176767, 2177823, 2178351, 2178719, 2178767, 2178815, 2179055,
      2179103, 2179183, 2179567, 2182655, 2183023, 2183071, 2183359, 2183407, 2183839, 2184223, 2184575, 2186015,
      2186175, 2186543, 2186879, 2187295, 2187375, 2187759, 2188799, 2189567, 2189775, 2190799, 2190847, 2191263,
      2191551, 2191903, 2191983, 2192031, 2193087, 2193407, 2193439, 2193903, 2193919, 2194207, 2194239, 2194367,
      2194543, 2195103, 2195951, 2196719, 2196991, 2197151, 2198127, 2198383, 2198639, 2198655, 2198943, 2198991,
      2199023, 2199087, 2199151, 2199759, 2199791, 2200223, 2200351, 2200575, 2200623, 2200815, 2201023, 2201279,
      2201807, 2201839, 2201855, 2202431, 2202495, 2202863, 2203119, 2203775, 2203807, 2204479, 2204607, 2204799,
      2204911, 2205087, 2206143, 2206367, 2206879, 2207167, 2207183, 2207279, 2207743, 2207935, 2207951, 2208303,
      2209215, 2209951, 2210623, 2211055, 2211199, 2211231, 2211487, 2211535, 2211583, 2211967, 2213023, 2213951,
      2214303, 2214335, 2215151, 2215471, 2216175, 2216255, 2216495, 2216639, 2216703, 2217087, 2217407, 2217679,
      2217839, 2218543, 2218991, 2220159, 2220735, 2222399, 2222495, 2222783, 2222975, 2223231, 2223551, 2223615,
      2223663, 2224239, 2224687, 2224767, 2225119, 2225263, 2225279, 2225311, 2225375, 2225567, 2225871, 2226031,
      2226303, 2226399, 2227183, 2227647, 2228207, 2228271, 2228671, 2229119, 2231807, 2231839, 2232479, 2232575,
      2233503, 2233791, 2234063, 2234223, 2234495, 2234591, 2234687, 2234751, 2235359, 2235951, 2236399, 2236447,
      2236463, 2237183, 2237375, 2237407, 2237439, 2237679, 2238207, 2239183, 2239983, 2239999, 2241135, 2241567,
      2241695, 2242415, 2242591, 2242879, 2243183, 2243551, 2244303, 2244351, 2244719, 2244767, 2245503, 2245887,
      2246127, 2246719, 2247151, 2247871, 2247935, 2248191, 2248559, 2249375, 2249423, 2250191, 2250687, 2251071,
      2251263, 2251471, 2251503, 2252287, 2254063, 2254079, 2254143, 2254207, 2254703, 2254911, 2255471, 2255599,
      2256191, 2256335, 2256367, 2256495, 2256799, 2257567, 2257599, 2257615, 2259007, 2259439, 2260031, 2260207,
      2260287, 2261055, 2261487, 2261919, 2262431, 2262511, 2262943, 2263743, 2263919, 2264255, 2264271, 2264527,
      2264687, 2265503, 2265567, 2265791, 2266351, 2267135, 2268127, 2268223, 2268271, 2268287, 2268655, 2269295,
      2269311, 2269663, 2270111, 2270143, 2270207, 2270591, 2271343, 2271359, 2271679, 2272815, 2272895, 2273215,
      2273983, 2274047, 2274767, 2274815, 2274847, 2276415, 2276479, 2276511, 2276847, 2277503, 2277599, 2278079,
      2278783, 2278847, 2278959, 2279487, 2279535, 2279551, 2280127, 2280687, 2280703, 2280991, 2281007, 2281151,
      2281695, 2282191, 2282223, 2282239, 2282271, 2282367, 2282623, 2282751, 2283007, 2283391, 2283455, 2283727,
      2284271, 2284319, 2284655, 2284703, 2285087, 2285375, 2285695, 2285727, 2285791, 2285887, 2286271, 2286591,
      2286623, 2288415, 2288959, 2289183, 2289343, 2289391, 2289775, 2289823, 2290111, 2290415, 2290911, 2291071,
      2291135, 2291567, 2291647, 2291935, 2291967, 2292095, 2292159, 2292463, 2292767, 2292847, 2292895, 2293039,
      2293183, 2293919, 2294079, 2295199, 2295935, 2296287, 2296319, 2296943, 2297151, 2297535, 2297583, 2298015,
      2298111, 2298303, 2298335, 2298351, 2298367, 2298607, 2299439, 2299759, 2300127, 2300287, 2300655, 2301087,
      2301119, 2301343, 2301759, 2302271, 2302719, 2302943, 2302975, 2303295, 2303455, 2303487, 2303871, 2304479,
      2304639, 2304751, 2304895, 2305183, 2305343, 2305695, 2306527, 2306943, 2307231, 2307631, 2310383, 2310463,
      2311135, 2311551, 2311631, 2311647, 2312671, 2312831, 2313247, 2314559, 2314719, 2315135, 2316607, 2316799,
      2317007, 2317039, 2317055, 2317087, 2317439, 2317551, 2317631, 2317951, 2318239, 2318559, 2318831, 2318975,
      2319391, 2319743, 2320255, 2320847, 2321023, 2321727, 2322367, 2323759, 2324479, 2324975, 2324991, 2325199,
      2325247, 2325279, 2325567, 2325615, 2325631, 2325695, 2326015, 2326431, 2326511, 2327007, 2327935, 2328047,
      2328479, 2329215, 2329407, 2329631, 2330655, 2331103, 2331119, 2331135, 2331423, 2331583, 2331647, 2331775,
      2331951, 2332671, 2332719, 2332735, 2333183, 2333471, 2333759, 2333807, 2333887, 2334207, 2334367, 2334751,
      2335871, 2336127, 2336159, 2336255, 2336303, 2337023, 2337471, 2338303, 2338511, 2338559, 2338847, 2339007,
      2339055, 2339311, 2339775, 2340031, 2340143, 2340351, 2340511, 2340911, 2341023, 2341119, 2341951, 2341999,
      2342143, 2342559, 2344399, 2345199, 2345663, 2345759, 2346111, 2346399, 2346687, 2346703, 2346751, 2346783,
      2347231, 2347247, 2348223, 2348287, 2349023, 2349103, 2349855, 2350191, 2350239, 2350319, 2350495, 2350783,
      2352367, 2352543, 2352591, 2353263, 2354175, 2354303, 2354431, 2354639, 2354879, 2354927, 2354975, 2355743,
      2355871, 2356223, 2356335, 2356639, 2358143, 2358431, 2359279, 2359615, 2359935, 2360575, 2361471, 2362495,
      2362527, 2362575, 2363167, 2363647, 2363807, 2363935, 2364447, 2364575, 2364975, 2365599, 2366335, 2367471,
      2367519, 2367807, 2367903, 2368319, 2368991, 2370287, 2371071, 2371903, 2372223, 2372543, 2373663, 2373759,
      2373951, 2374143, 2374959, 2374975, 2375375, 2375663, 2376095, 2376511, 2376575, 2377199, 2377215, 2377599,
      2378351, 2378367, 2378479, 2379263, 2379311, 2380415, 2380831, 2381567, 2381855, 2381887, 2382383, 2382591,
      2383151, 2383167, 2383487, 2383903, 2384351, 2384927, 2385135, 2385391, 2385567, 2385791, 2386543, 2386623,
      2386687, 2386975, 2387407, 2387455, 2388591, 2388639, 2388719, 2389023, 2390047, 2390079, 2390255, 2390527,
      2390575, 2390735, 2391279, 2391343, 2391935, 2392047, 2392111, 2392127, 2392543, 2392575, 2392735, 2392831,
      2393023, 2393247, 2393327, 2393599, 2393647, 2393759, 2394735, 2394815, 2395167, 2395327, 2395599, 2396671,
      2396799, 2396831, 2398063, 2398255, 2398415, 2398447, 2398719, 2399167, 2399535, 2400287, 2400367, 2400671,
      2400703, 2400751, 2401519, 2402623, 2402783, 2402975, 2403103, 2403455, 2403791, 2403839, 2404543, 2404847,
      2405375, 2405503, 2405679, 2405839, 2405887, 2406447, 2406511, 2406607, 2406655, 2406895, 2407663, 2408095,
      2409119, 2409375, 2410031, 2410559, 2411295, 2411759, 2411775, 2412079, 2412319, 2412783, 2414079, 2414847,
      2415551, 2416031, 2416687, 2416767, 2416799, 2417087, 2417903, 2418303, 2418751, 2418799, 2419519, 2419839,
      2420175, 2420271, 2420511, 2421407, 2421487, 2421727, 2421791, 2421887, 2422175, 2422911, 2423487, 2424191,
      2424223, 2424367, 2424527, 2425279, 2425855, 2426111, 2426239, 2426495, 2426623, 2426991, 2427007, 2427295,
      2427711, 2428031, 2428543, 2428831, 2428927, 2429983, 2430079, 2430335, 2430511, 2430831, 2431103, 2431679,
      2431967, 2431983, 2432447, 2432639, 2432831, 2433583, 2433663, 2433855, 2434015, 2434047, 2434175, 2434303,
      2434799, 2434815, 2434943, 2435183, 2435231, 2435551, 2435583, 2435791, 2435839, 2436543, 2437679, 2438175,
      2438255, 2438703, 2439023, 2439391, 2439647, 2439871, 2440159, 2440303, 2440639, 2440911, 2441711, 2441775,
      2441983, 2442047, 2442207, 2442959, 2443119, 2443679, 2444143, 2444319, 2444399, 2444847, 2444991, 2445167,
      2445215, 2446031, 2446367, 2446495, 2447055, 2447567, 2447855, 2447919, 2448079, 2448127, 2448367, 2448687,
      2448863, 2448895, 2449903, 2450463, 2451103, 2451151, 2452335, 2452415, 2453407, 2453439, 2453551, 2454223,
      2454255, 2454831, 2455167, 2455759, 2455791, 2455871, 2456111, 2456271, 2456319, 2456735, 2457327, 2458095,
      2458239, 2459007, 2459711, 2460479, 2460527, 2461311, 2461439, 2462191, 2462207, 2462335, 2462767, 2462847,
      2462959, 2463599, 2463615, 2463999, 2464239, 2465263, 2465439, 2466111, 2466431, 2466495, 2467199, 2467567,
      2468319, 2469487, 2469535, 2469887, 2469999, 2470383, 2471039, 2471391, 2471551, 2471583, 2471807, 2472575,
      2472991, 2473023, 2473071, 2473343, 2473375, 2473407, 2473455, 2473503, 2473919, 2474207, 2474223, 2474543,
      2474655, 2474687, 2474943, 2475247, 2475391, 2475759, 2476095, 2476271, 2476671, 2476991, 2477055, 2477183,
      2477295, 2477727, 2477759, 2478191, 2479231, 2479487, 2480767, 2481087, 2481183, 2481263, 2481279, 2481631,
      2481647, 2481695, 2481855, 2482223, 2482399, 2482415, 2482879, 2483919, 2484287, 2484431, 2485119, 2485183,
      2485231, 2485871, 2485951, 2486319, 2486383, 2487167, 2487407, 2487423, 2487455, 2487519, 2488543, 2488703,
      2489151, 2489455, 2489503, 2489791, 2489823, 2490303, 2490431, 2491775, 2492159, 2492287, 2492623, 2493599,
      2493695, 2494143, 2494495, 2494511, 2494575, 2494623, 2495647, 2496559, 2496735, 2496831, 2496895, 2497695,
      2497791, 2498047, 2498095, 2498671, 2498879, 2499551, 2499583, 2499839, 2500719] : List ℕ))
    (hc4 : n % 8388608 ∉ ([2500815, 2500863, 2501071, 2501663, 2501743, 2502079, 2502351, 2502975, 2503071, 2503215, 2503839, 2503871,
      2505023, 2505087, 2505407, 2505599, 2505839, 2505919, 2506479, 2507071, 2507519, 2509055, 2509215, 2509439,
      2509679, 2509807, 2510031, 2510239, 2510527, 2510623, 2511007, 2511871, 2512591, 2512639, 2513215, 2513519,
      2513615, 2513791, 2515695, 2515711, 2516847, 2517871, 2517999, 2518431, 2519935, 2521583, 2521983, 2522271,
      2522751, 2523119, 2523167, 2523807, 2523887, 2524143, 2524191, 2524319, 2525055, 2525823, 2526063, 2526927,
      2526975, 2527871, 2528191, 2528895, 2529247, 2529327, 2529759, 2529775, 2530799, 2530943, 2531359, 2531647,
      2531999, 2532335, 2532383, 2533695, 2534047, 2534399, 2534431, 2534895, 2536383, 2536479, 2537087, 2537343,
      2537439, 2537519, 2537919, 2537951, 2538687, 2538751, 2538991, 2539039, 2540447, 2541183, 2542207, 2542591,
      2542895, 2543391, 2543727, 2543823, 2543871, 2544127, 2544895, 2545023, 2545711, 2546111, 2546623, 2546719,
      2546991, 2547247, 2547407, 2547647, 2547711, 2547759, 2548223, 2548415, 2550463, 2551087, 2551247, 2551583,
      2551919, 2551967, 2552063, 2552223, 2552431, 2552479, 2552511, 2552799, 2552831, 2553215, 2554239, 2554559,
      2555439, 2555599, 2555839, 2556015, 2556127, 2556351, 2556655, 2556927, 2557183, 2558063, 2559087, 2559775,
      2560207, 2560255, 2560623, 2560671, 2561439, 2562095, 2562207, 2562431, 2562767, 2563327, 2563711, 2564511,
      2564863, 2565375, 2565535, 2565999, 2566015, 2566303, 2566351, 2566399, 2566607, 2566863, 2567279, 2567327,
      2567375, 2569247, 2569631, 2570719, 2570735, 2572703, 2573183, 2574191, 2574591, 2574751, 2574783, 2575391,
      2575519, 2575775, 2575919, 2576159, 2576239, 2576703, 2577135, 2577439, 2577535, 2577855, 2578927, 2578943,
      2579423, 2579439, 2579759, 2580095, 2580127, 2580351, 2581311, 2581631, 2582399, 2583279, 2583967, 2584111,
      2584479, 2584815, 2584895, 2585087, 2585631, 2585903, 2586063, 2586735, 2587135, 2587519, 2587967, 2588095,
      2588655, 2589183, 2590623, 2590783, 2591167, 2591199, 2591775, 2591935, 2592383, 2592463, 2593487, 2593663,
      2594095, 2594255, 2594463, 2594671, 2594687, 2595327, 2595375, 2596143, 2596511, 2596895, 2597343, 2599663,
      2601151, 2601199, 2601471, 2601631, 2602015, 2602287, 2602399, 2602447, 2602495, 2602863, 2602879, 2602975,
      2603039, 2603631, 2604063, 2604351, 2604703, 2604735, 2606719, 2607599, 2608255, 2608383, 2609359, 2609375,
      2609391, 2609407, 2610111, 2610303, 2610639, 2610687, 2611407, 2611455, 2611823, 2612255, 2612415, 2612527,
      2612927, 2612943, 2612991, 2613727, 2613759, 2615423, 2615791, 2616095, 2616127, 2616447, 2616479, 2616559,
      2616575, 2616783, 2616943, 2617599, 2617647, 2617967, 2618015, 2618495, 2618783, 2618879, 2618911, 2619647,
      2620223, 2620655, 2620831, 2620863, 2621663, 2622367, 2622431, 2622719, 2622927, 2623615, 2623647, 2623695,
      2623983, 2624319, 2624383, 2624639, 2624671, 2624719, 2624751, 2624959, 2625071, 2625791, 2625839, 2625855,
      2625951, 2626159, 2626207, 2626687, 2627119, 2629023, 2629055, 2629103, 2629439, 2629855, 2630191, 2630463,
      2631071, 2631743, 2632143, 2632479, 2632911, 2633663, 2634047, 2634175, 2634431, 2635311, 2636031, 2636415,
      2636495, 2636527, 2636671, 2637247, 2637519, 2637551, 2637887, 2638047, 2638383, 2638655, 2638815, 2638975,
      2639407, 2639567, 2639983, 2640543, 2641215, 2641439, 2641455, 2641599, 2641855, 2641919, 2642623, 2642991,
      2643071, 2643503, 2643583, 2643823, 2644527, 2644591, 2644735, 2645407, 2646719, 2647007, 2647071, 2647759,
      2648511, 2649647, 2650223, 2650415, 2650559, 2650591, 2650607, 2651007, 2651615, 2651679, 2651695, 2652543,
      2652719, 2652879, 2652927, 2653343, 2653631, 2654079, 2654367, 2654655, 2655167, 2656703, 2657135, 2657151,
      2657215, 2657519, 2657535, 2657999, 2658031, 2658047, 2658335, 2658799, 2658815, 2659055, 2659071, 2659295,
      2659791, 2659871, 2660207, 2660319, 2660799, 2661071, 2661103, 2661119, 2661535, 2661871, 2661887, 2662303,
      2662335, 2662719, 2665087, 2665167, 2665199, 2665343, 2665727, 2665791, 2665967, 2666527, 2666991, 2667007,
      2667711, 2667983, 2668031, 2668399, 2668511, 2668575, 2669295, 2669311, 2669343, 2669759, 2670063, 2670911,
      2671103, 2671231, 2671519, 2671615, 2671871, 2672095, 2672127, 2672703, 2673119, 2673263, 2673279, 2673903,
      2673983, 2674415, 2674543, 2675103, 2675167, 2675647, 2675903, 2675967, 2676223, 2676351, 2678255, 2678399,
      2678687, 2679487, 2679775, 2680127, 2680895, 2680943, 2680959, 2680991, 2682783, 2682991, 2683295, 2683359,
      2683839, 2685311, 2685439, 2685631, 2686191, 2686207, 2687087, 2687967, 2687983, 2687999, 2688319, 2688479,
      2689135, 2689519, 2689983, 2690031, 2690591, 2691183, 2692031, 2693167, 2693503, 2693823, 2693839, 2693919,
      2694399, 2694639, 2695103, 2695231, 2695327, 2696159, 2696191, 2696223, 2696319, 2697327, 2697375, 2699199,
      2699711, 2699807, 2700031, 2700847, 2701567, 2701695, 2702015, 2702031, 2702111, 2702495, 2702591, 2703231,
      2703583, 2704351, 2704511, 2704543, 2704943, 2706735, 2707135, 2707231, 2707967, 2708255, 2709503, 2710223,
      2710943, 2710975, 2711167, 2711423, 2711711, 2711871, 2711967, 2711999, 2712111, 2712255, 2712303, 2712319,
      2712735, 2713855, 2713919, 2714751, 2715759, 2716159, 2716191, 2716287, 2716447, 2717087, 2717311, 2717343,
      2717375, 2717807, 2718079, 2718207, 2718415, 2718463, 2718879, 2719359, 2719423, 2720495, 2720511, 2720927,
      2721487, 2721791, 2722031, 2722111, 2722687, 2722799, 2723231, 2723327, 2723583, 2724479, 2724559, 2725535,
      2725567, 2726335, 2726367, 2726783, 2727071, 2727551, 2727839, 2727983, 2728255, 2730223, 2730303, 2730735,
      2731759, 2732223, 2732527, 2732703, 2732927, 2733695, 2734559, 2734575, 2735407, 2735423, 2735775, 2736063,
      2736175, 2736447, 2736623, 2736639, 2736895, 2737791, 2738671, 2738815, 2739951, 2740127, 2740463, 2742207,
      2743231, 2743551, 2743599, 2743935, 2744367, 2744799, 2744831, 2745599, 2745823, 2746575, 2747519, 2747903,
      2749855, 2750143, 2750975, 2751295, 2751615, 2751679, 2752447, 2752559, 2752575, 2753023, 2753951, 2754015,
      2754207, 2754767, 2755519, 2756031, 2756095, 2756143, 2756815, 2756863, 2757567, 2758015, 2758047, 2758079,
      2758399, 2758591, 2758703, 2758895, 2759935, 2760159, 2760767, 2760815, 2760831, 2760927, 2761967, 2761983,
      2762287, 2762959, 2763007, 2763199, 2763551, 2763583, 2764223, 2764735, 2765343, 2765359, 2765423, 2766239,
      2766287, 2766335, 2766591, 2767103, 2767743, 2768127, 2768591, 2768639, 2768927, 2769007, 2770079, 2770175,
      2770591, 2770847, 2771199, 2771359, 2771775, 2772079, 2772207, 2772383, 2772735, 2772767, 2772927, 2772991,
      2773663, 2773759, 2774015, 2774063, 2774271, 2774399, 2774735, 2774895, 2775279, 2775935, 2776047, 2776479,
      2777247, 2777647, 2778271, 2779455, 2779807, 2779967, 2780287, 2780575, 2781823, 2782367, 2782623, 2783359,
      2784127, 2784959, 2785263, 2785311, 2785839, 2786463, 2787023, 2787327, 2787647, 2787839, 2788223, 2788463,
      2788847, 2788991, 2789599, 2790847, 2791295, 2791743, 2792415, 2793151, 2793503, 2793599, 2793983, 2794031,
      2794223, 2794431, 2794463, 2795215, 2795263, 2795391, 2795839, 2795967, 2796159, 2796415, 2796527, 2796703,
      2797039, 2797103, 2798335, 2798559, 2799055, 2799103, 2799151, 2799487, 2800239, 2800255, 2800671, 2801407,
      2801711, 2801791, 2802111, 2802303, 2802431, 2802943, 2803167, 2803199, 2803327, 2803407, 2803775, 2804335,
      2804767, 2804975, 2806079, 2806463, 2806479, 2806527, 2807247, 2807295, 2807679, 2807871, 2808431, 2808447,
      2808527, 2808863, 2809071, 2809135, 2809903, 2809967, 2810367, 2811135, 2811263, 2811343, 2811647, 2812367,
      2812623, 2812671, 2813167, 2813391, 2813551, 2813599, 2814255, 2814575, 2814623, 2814655, 2814911, 2815279,
      2815487, 2815855, 2816767, 2817055, 2817087, 2817279, 2817775, 2818159, 2818287, 2818543, 2818559, 2819327,
      2819519, 2820559, 2820863, 2821055, 2821359, 2821375, 2821663, 2821999, 2822447, 2822767, 2822815, 2824127,
      2824191, 2825327, 2825711, 2825887, 2825967, 2826399, 2826735, 2827199, 2827231, 2827263, 2827519, 2827935,
      2828751, 2828959, 2829983, 2830239, 2830527, 2830831, 2831823, 2831839, 2831871, 2831919, 2832623, 2833567,
      2834591, 2834671, 2835391, 2835423, 2835839, 2836127, 2836927, 2837711, 2837743, 2838063, 2838223, 2838767,
      2839279, 2839935, 2839967, 2840031, 2840223, 2840815, 2841295, 2841327, 2841567, 2841727, 2842143, 2842847,
      2842943, 2843039, 2843071, 2843327, 2843615, 2843967, 2844031, 2844911, 2845503, 2846015, 2846255, 2846415,
      2846447, 2846831, 2847167, 2847615, 2847711, 2847967, 2848303, 2848767, 2848991, 2849151, 2849487, 2849535,
      2849855, 2849903, 2849919, 2850175, 2851823, 2852479, 2853311, 2853343, 2853871, 2854095, 2854607, 2855023,
      2855071, 2855327, 2855391, 2855631, 2855807, 2856159, 2856383, 2856815, 2856831, 2856927, 2856959, 2857407,
      2857679, 2858047, 2858095, 2858367, 2858527, 2858687, 2859567, 2859759, 2859999, 2860015, 2860063, 2860511,
      2860927, 2862799, 2862847, 2863519, 2863599, 2864239, 2864287, 2864351, 2864687, 2865007, 2865023, 2865119,
      2865919, 2866207, 2866367, 2866895, 2867951, 2867967, 2868943, 2868991, 2869743, 2869967, 2870303, 2870575,
      2870719, 2871039, 2871199, 2871807, 2872095, 2872431, 2872479, 2873279, 2873311, 2873663, 2873823, 2873855,
      2874063, 2874095, 2874143, 2874399, 2874527, 2874559, 2875295, 2876143, 2877183, 2877903, 2877935, 2878767,
      2878783, 2879135, 2879215, 2879343, 2880815, 2881279, 2881471, 2881743, 2881855, 2882015, 2882303, 2882687,
      2883311, 2883807, 2883823, 2883903, 2885023, 2885055, 2885071, 2885279, 2886095, 2886127, 2888159, 2890207,
      2891247, 2891423, 2891999, 2892479, 2893215, 2893279, 2893359, 2894287, 2894495, 2894655, 2895087, 2895983,
      2896111, 2896367, 2896767, 2896831, 2896895, 2898031, 2900191, 2900927, 2901487, 2901919, 2902687, 2902975,
      2903167, 2903535, 2903743, 2903807, 2904959, 2905471, 2905567, 2905759, 2906175, 2906223, 2906911, 2908207,
      2908863, 2909311, 2909679, 2910447, 2910847, 2910911, 2911951, 2912367, 2912799, 2913247, 2913983, 2914367,
      2914415, 2914687, 2915007, 2915487, 2915519, 2915871, 2916031, 2916335, 2916799, 2916911, 2917375, 2917535,
      2917631, 2917935, 2918399, 2919103, 2919423, 2919535, 2919583, 2920143, 2920175, 2920191, 2920559, 2920655,
      2920671, 2921439, 2921503, 2921727, 2921919, 2922175, 2922463, 2922943, 2923679, 2923711, 2924063, 2924223,
      2924239, 2924575, 2924863, 2924959, 2924991, 2925183, 2925695, 2926079, 2926287, 2926319, 2926751, 2926911,
      2927231, 2927311, 2927343, 2927775, 2928127, 2928847, 2928959, 2929055, 2929887, 2930655, 2930719, 2931519,
      2931711, 2932031, 2932479, 2933055, 2933631, 2934223, 2934239, 2934255, 2934271, 2935407, 2935423, 2935503,
      2935791, 2936255, 2936559, 2936687, 2937151, 2937791, 2938943, 2939631, 2940143, 2940975, 2941407, 2941679,
      2941823, 2942191, 2942415, 2942591, 2942623, 2942703, 2943935, 2944447, 2944463, 2944879, 2944927, 2945071,
      2945583, 2945695, 2945983, 2946079, 2946815, 2947311, 2947695, 2948335, 2948351, 2948575, 2948847, 2949167,
      2950015, 2950399, 2950623, 2950783, 2951871, 2952383, 2952511, 2953119, 2954175, 2954239, 2954271, 2954287,
      2954959, 2955135, 2955311, 2955519, 2955743, 2955775, 2955887, 2956543, 2957039, 2958271, 2958591, 2960159,
      2960319, 2960383, 2960575, 2960895, 2961343, 2961455, 2961711, 2961887, 2962431, 2962479, 2962559, 2962895,
      2962911, 2962943, 2963567, 2963583, 2963711, 2964079, 2964511, 2964735, 2964895, 2965567, 2966463, 2966783,
      2967087, 2967551, 2968767, 2969071, 2969135, 2969375, 2969535, 2970303, 2970671, 2971087, 2971103, 2971759,
      2971855, 2972095, 2973087, 2973231, 2973743, 2974111, 2974143, 2974959, 2975391, 2975855, 2976511, 2976639,
      2977263, 2977727, 2977983, 2978543, 2979039, 2979071, 2979951, 2980047, 2980079, 2980543, 2980639, 2981167,
      2981535, 2981567, 2981951, 2982911, 2983167, 2983551, 2983679, 2983807, 2983935, 2984063, 2984767, 2984831,
      2985087, 2985167, 2986143, 2986191, 2986223, 2986399, 2987135, 2987567, 2987887, 2987903, 2989887, 2990191,
      2990575, 2990911, 2991983, 2992287, 2992607, 2993023, 2993183, 2994383, 2994591, 2994879, 2995327, 2995647,
      2995759, 2996095, 2997055, 2997247, 2997279, 2997551, 2997695, 2998079, 2998767, 2998783, 2998831, 2999023,
      2999711, 2999935, 3000447, 3001199, 3001887, 3002271, 3002399, 3003631, 3003839, 3004287, 3004895, 3004975,
      3005167, 3005183, 3005471, 3005743, 3006271, 3006623, 3006975, 3007807, 3008207, 3008239, 3009855, 3010079,
      3011007, 3011311, 3011327, 3011775, 3012047, 3012223, 3012815, 3013375, 3013663, 3014015, 3014639, 3014815,
      3015167, 3015359, 3015551, 3015999, 3016063, 3016351, 3016447, 3017663, 3018447, 3018495, 3018751, 3018783,
      3019199, 3019231, 3019503, 3019823, 3020671, 3020767, 3021039, 3021055, 3022303, 3022335, 3022879, 3023551,
      3025359, 3025375, 3025727, 3025855, 3026591, 3026879, 3026991, 3027055, 3027183, 3027439, 3028015, 3028079,
      3028159, 3028431, 3028479, 3029215, 3029615, 3030047, 3030127, 3030431, 3030559, 3030687, 3030719, 3030975,
      3031279, 3032735, 3033567, 3033919, 3033967, 3034111, 3034303, 3034623, 3034815, 3035071, 3035327, 3035935,
      3036207, 3036319, 3036415, 3036623, 3036831, 3037423, 3037983, 3038335, 3039135, 3039791, 3040063, 3040495,
      3040767, 3041343, 3041487, 3041519, 3042111, 3042159, 3042463, 3042767, 3042799, 3043487, 3043999, 3044127,
      3044511, 3044607, 3045695, 3046527, 3046559, 3047327, 3047983, 3048063, 3048095, 3048351, 3048831, 3049167,
      3049631, 3050479, 3051215, 3051263, 3051839, 3053535, 3053887, 3054831, 3054847, 3055311, 3055935, 3056175,
      3056255, 3056287, 3056383, 3056543, 3056767, 3057359, 3057391, 3057407, 3057775, 3057791, 3058559, 3058671,
      3058687, 3059407, 3059455, 3060415, 3060607, 3061295, 3061439, 3061727, 3061759, 3062207, 3062591, 3062655,
      3062895, 3063327, 3064575, 3065247, 3065551, 3065583, 3065967, 3065983, 3066495, 3066815, 3066879, 3067327,
      3067423, 3067647, 3067935, 3068015, 3069167, 3069919, 3070399, 3071455, 3071535, 3071807, 3072127, 3072159,
      3072895, 3073023, 3073439, 3073583, 3073791, 3075007, 3075519, 3076143, 3076543, 3076591, 3076639, 3076655,
      3077311, 3077887, 3078767, 3078911, 3079359, 3079647, 3079727, 3080223, 3080863, 3080895, 3080943, 3082143,
      3082303, 3083983, 3084031, 3084335, 3084735, 3084831, 3084927, 3085039, 3086031, 3086303, 3086383, 3087087,
      3087615, 3087855, 3087999, 3090287, 3090335, 3090911, 3091647, 3091711, 3091775, 3091967, 3092671, 3092783,
      3092975, 3095007, 3095023, 3096223, 3098095, 3098239, 3098479, 3098527, 3098687, 3099119, 3099631, 3100143,
      3100447, 3100831, 3100863, 3100895, 3100911, 3100927, 3101087, 3101151, 3101311, 3102079, 3102367, 3102783,
      3103167, 3103215, 3103679, 3104287, 3104303, 3104415, 3104447, 3104671, 3104815, 3105279, 3105471, 3106031,
      3106287, 3106303, 3107055, 3107487, 3107519, 3107823, 3108335, 3108975, 3109087, 3109103, 3110111, 3110431,
      3110943, 3110975, 3111023, 3111295, 3111871, 3112863, 3113007, 3113023, 3113071, 3114367, 3114495, 3114543,
      3114879, 3115135, 3115631, 3115711, 3116143, 3117167, 3117215, 3117279, 3118303, 3118527, 3118639, 3119551,
      3119903, 3120063, 3120367, 3120383, 3120671, 3120831, 3121263, 3121599, 3121903, 3121919, 3122175, 3123055,
      3123071, 3123455, 3123871, 3124255, 3124383, 3125183, 3125951, 3126239, 3126303, 3126495, 3126687, 3126815,
      3128047, 3128319, 3128383, 3128559, 3129023, 3129039, 3129087, 3129151, 3129215, 3129791, 3130095, 3130815,
      3131007, 3131807, 3131839, 3132447, 3132831, 3132863, 3132959, 3133119, 3133647, 3133695, 3133759, 3135967,
      3135983, 3135999, 3136255, 3136495, 3136623, 3136815, 3137231, 3137695, 3138047, 3138287, 3139199, 3139999,
      3140303, 3140351, 3140767, 3141151, 3141887, 3142175, 3142383, 3142399, 3142623, 3142959, 3143119, 3143295,
      3143423, 3143807, 3144159, 3144319, 3144431, 3144575, 3144687, 3144863, 3145455, 3145887, 3146175, 3146687,
      3147391, 3147679, 3148191, 3148543, 3149679, 3149727, 3150143, 3150367, 3150575, 3151743, 3151999, 3152351,
      3152767, 3152879, 3153567, 3153647, 3153967, 3154239, 3154415, 3154879, 3155871, 3156207, 3156447, 3156607,
      3156687, 3156863, 3157919, 3157951, 3158255, 3158655, 3159071, 3159519, 3160703, 3161119, 3161791, 3161839,
      3162047, 3162095, 3163071, 3163615, 3163775, 3164063, 3164223, 3164639, 3164655, 3165311, 3165679, 3166063,
      3166143, 3166431, 3166847, 3167279, 3167359, 3167679, 3167711, 3168463, 3168879, 3169983, 3170335, 3170351,
      3170815, 3170943, 3171135, 3172479, 3172559, 3173887, 3173999, 3174303, 3174335, 3174623, 3174703, 3175023,
      3175903, 3176655, 3177471, 3177855, 3177919, 3177983, 3178175, 3178191, 3178543, 3178719, 3178991, 3179487,
      3179759, 3179903, 3180031, 3180543, 3180703, 3181167, 3181727, 3181775, 3181807, 3181823, 3182191, 3182799,
      3182815, 3183007, 3183263, 3184079, 3185199, 3185599, 3185791, 3186047, 3186367, 3186383, 3187711, 3187951,
      3189407, 3189439, 3189631, 3190015, 3190223, 3190383, 3190431, 3190719, 3190991, 3191103, 3191199, 3191919,
      3192351, 3192511, 3192575, 3192831, 3192879, 3193551, 3193855, 3193967, 3193983, 3195119, 3195775, 3195887,
      3195903, 3196319, 3196351, 3198623, 3198751, 3199391, 3199471, 3200111, 3200127, 3200159, 3201775, 3202175,
      3203311, 3203967, 3204063, 3204511, 3205247, 3205279, 3206463, 3206703, 3207583, 3207663, 3208159, 3209439,
      3209535, 3209839, 3209855, 3209967, 3210687, 3210991, 3211295, 3212159, 3212191, 3212255, 3212271, 3213375,
      3213727, 3213823, 3214527, 3214639, 3214655, 3214831, 3215055, 3215087, 3215391, 3215839, 3215999, 3217279,
      3217375, 3217535, 3217631, 3217855, 3218031, 3218127, 3218399, 3218415, 3218927, 3218943, 3219183, 3219439,
      3220511, 3221567, 3222143, 3222399, 3222719, 3222783, 3223247, 3223855, 3223999, 3224031, 3224175, 3224607,
      3224735, 3224767, 3225039, 3225055, 3225087, 3225455, 3226223, 3226319, 3226591, 3226655, 3227519, 3228607,
      3229151, 3229567, 3229807, 3230655, 3230911, 3231023, 3232255, 3232415, 3232463, 3232703, 3233231, 3233247,
      3233327, 3234111, 3234591, 3234751, 3235119, 3235711, 3235951, 3236479, 3236543, 3237375, 3237999, 3238943,
      3240047, 3240447, 3240655, 3241503, 3241631, 3242015, 3242367, 3242687, 3242783, 3242815, 3243263, 3243519,
      3244527, 3244703, 3245055, 3245551, 3245567, 3245727, 3246207, 3246319, 3246703, 3247567, 3247663, 3249407,
      3249695, 3249711, 3249823, 3250239, 3250623, 3250927, 3250943, 3251007, 3251439, 3252031, 3252127, 3252895,
      3253375, 3254431, 3254511, 3254943, 3254975, 3255615, 3255743, 3255919, 3255967, 3256735, 3256879, 3257903,
      3258815, 3259119, 3259199, 3259631, 3260223, 3260287, 3260543, 3260639, 3260655, 3261423, 3261599, 3261823,
      3261855, 3262591, 3262879, 3262911, 3263167, 3263471, 3263807, 3264047, 3264159, 3264207, 3264991, 3265007,
      3265071, 3265279, 3265791, 3266175, 3266255, 3266415, 3267007, 3267327, 3267711, 3268143, 3268223, 3268415,
      3268831, 3268847, 3270975, 3271359, 3271679, 3272127, 3273151, 3273183, 3273215, 3273263, 3273343, 3273695,
      3273855, 3274367, 3274431, 3274447, 3274879, 3275263, 3275519, 3275759, 3275887, 3276223, 3276335, 3276479,
      3276783, 3277247, 3278847, 3280175, 3280319, 3280575, 3280591, 3281343, 3282591, 3282639, 3282687, 3282799,
      3282911, 3283071, 3283167, 3283391, 3283743, 3284127, 3284927, 3284975, 3285023, 3285039, 3286895, 3287279,
      3287759, 3287791, 3288559, 3288575, 3288783, 3289583, 3289631, 3290143, 3290271, 3290879, 3291631, 3291935,
      3292463, 3292479, 3293119, 3293183, 3293215, 3293503, 3293695, 3294367, 3295087, 3295103, 3295135, 3295983,
      3296767, 3297135, 3298975, 3299647, 3299823, 3300671, 3300991, 3301023, 3301279, 3301855, 3302559, 3302639,
      3302655, 3302783, 3302911, 3303295, 3303631, 3303663, 3303679, 3303743, 3304175, 3304479, 3304575, 3304911,
      3304943, 3305375, 3305663, 3305711, 3306111, 3306143, 3306175, 3306911, 3308031, 3308351, 3308863, 3309215,
      3309247, 3309295, 3309471, 3309631, 3310047, 3310063, 3311263, 3311615, 3311935, 3312255, 3312495, 3312671,
      3313055, 3313087, 3313103, 3313135, 3313263, 3313887, 3313903, 3314367, 3314623, 3314927, 3315919, 3315951,
      3316223, 3316543, 3316607, 3316799, 3316863, 3316975, 3317231, 3317439, 3317871, 3318239, 3319167, 3320607,
      3320639, 3321279, 3321791, 3322047, 3322415, 3322559, 3322815, 3323183, 3323359, 3323583, 3323647, 3324111,
      3324159, 3324735, 3324799, 3325183, 3325599, 3325631, 3325999, 3326911, 3327231, 3328799, 3329471, 3329567,
      3329583, 3329663, 3330287, 3330607, 3330751, 3330799, 3330943, 3331199, 3331519, 3331791, 3332143, 3332303,
      3333279, 3333535, 3334255, 3334271, 3334303, 3334703, 3334847, 3335423, 3335727, 3336703, 3336895, 3336991,
      3337343, 3337663, 3337727, 3337759, 3337919, 3338351, 3338783, 3338799, 3338991, 3339263, 3339487, 3339679,
      3339983, 3340031, 3340511, 3340543, 3341759, 3342015, 3342063, 3342367, 3342495, 3342655, 3344079, 3344383,
      3344863, 3344895, 3345535, 3345903, 3345919, 3345951, 3346159, 3346207, 3346591, 3346975, 3347071, 3347183,
      3348175, 3348335, 3348639, 3348703, 3348863, 3349695, 3349919, 3350255, 3350687, 3350943, 3351359, 3351791,
      3351871, 3352031, 3352063, 3352319, 3353055, 3353471, 3354095, 3355039, 3355247, 3355295, 3355807, 3356111,
      3356127, 3356159, 3357311, 3358415, 3358447, 3358879, 3359135, 3359551, 3359679] : List ℕ))
    (hc5 : n % 8388608 ∉ ([3360207, 3360927, 3361247, 3361407, 3362031, 3362287, 3363455, 3363487, 3364319, 3365183, 3365423, 3365823,
      3366399, 3366959, 3367551, 3368255, 3369423, 3369711, 3370479, 3372063, 3372511, 3373551, 3373615, 3374015,
      3374399, 3374591, 3374831, 3375151, 3375215, 3375615, 3376031, 3376159, 3376511, 3376623, 3378431, 3378735,
      3379231, 3379903, 3379999, 3380223, 3380463, 3380863, 3381295, 3381759, 3382207, 3382239, 3382575, 3382783,
      3383423, 3383775, 3384223, 3384287, 3384703, 3384735, 3385791, 3386623, 3386927, 3387327, 3387391, 3387423,
      3387807, 3388095, 3388159, 3388607, 3388895, 3388975, 3389599, 3390463, 3390527, 3390575, 3391135, 3391615,
      3392159, 3392191, 3392447, 3392511, 3393599, 3393647, 3393951, 3393983, 3394239, 3394799, 3395103, 3395199,
      3395263, 3395279, 3396303, 3396351, 3396383, 3396799, 3396863, 3397279, 3397487, 3397567, 3397839, 3397887,
      3398351, 3398639, 3398767, 3399199, 3399615, 3400703, 3401119, 3401791, 3401887, 3401967, 3402143, 3402191,
      3402527, 3402559, 3402623, 3402751, 3402879, 3403295, 3403423, 3403455, 3403551, 3404191, 3405023, 3405215,
      3405679, 3405759, 3406079, 3406591, 3406831, 3406975, 3407007, 3407263, 3408031, 3408111, 3408879, 3409311,
      3409343, 3410335, 3410383, 3410751, 3412127, 3412223, 3412719, 3413023, 3413119, 3413887, 3414767, 3415023,
      3415455, 3415487, 3415599, 3416383, 3416623, 3416815, 3416895, 3417055, 3417087, 3417119, 3417407, 3418223,
      3418863, 3419007, 3419455, 3420575, 3420655, 3421055, 3422239, 3422911, 3423263, 3423535, 3423679, 3423743,
      3424127, 3424815, 3425023, 3425663, 3425791, 3425999, 3426175, 3426783, 3426799, 3426927, 3426943, 3427631,
      3427775, 3428095, 3428831, 3428863, 3429247, 3429407, 3430047, 3430335, 3430431, 3430879, 3431119, 3431743,
      3432063, 3432319, 3432671, 3433087, 3433855, 3434143, 3434191, 3434351, 3434367, 3434735, 3435119, 3435135,
      3435551, 3436143, 3436239, 3437055, 3438239, 3438335, 3438591, 3438623, 3439087, 3439103, 3439151, 3439679,
      3439727, 3439807, 3439855, 3440127, 3440863, 3441119, 3441407, 3441695, 3442079, 3442175, 3442927, 3443311,
      3443743, 3444335, 3444767, 3445535, 3446399, 3446431, 3446783, 3446831, 3446991, 3447023, 3447279, 3447295,
      3447583, 3447871, 3447919, 3447935, 3447999, 3448319, 3450271, 3450367, 3451119, 3451551, 3452527, 3452575,
      3452959, 3453119, 3453951, 3454143, 3454255, 3454463, 3454591, 3455023, 3455087, 3455231, 3455471, 3455807,
      3456127, 3456159, 3456239, 3456671, 3457263, 3458463, 3458495, 3458511, 3458543, 3458607, 3459135, 3459871,
      3460335, 3460543, 3460591, 3460767, 3460895, 3461359, 3462015, 3462335, 3462527, 3462815, 3463231, 3464319,
      3464351, 3464431, 3464607, 3464687, 3465151, 3465455, 3465535, 3465663, 3466655, 3466703, 3467503, 3468415,
      3468735, 3469039, 3469087, 3469471, 3469871, 3470303, 3470719, 3470751, 3471103, 3471487, 3473343, 3473727,
      3473855, 3475583, 3476159, 3476591, 3476607, 3476927, 3477199, 3477231, 3477615, 3478527, 3478911, 3479087,
      3479247, 3479295, 3479519, 3479679, 3480447, 3480767, 3481295, 3482431, 3482591, 3482623, 3483103, 3483135,
      3483391, 3483759, 3483855, 3483903, 3484287, 3484367, 3484415, 3484783, 3484831, 3485391, 3486399, 3486655,
      3486719, 3486751, 3487487, 3487775, 3487855, 3487871, 3488127, 3488767, 3489487, 3489775, 3489823, 3490287,
      3490623, 3490687, 3491279, 3491295, 3491327, 3491711, 3492095, 3492463, 3492975, 3493279, 3493311, 3493359,
      3493407, 3493743, 3493791, 3494207, 3494847, 3494943, 3495967, 3496047, 3496495, 3496703, 3497199, 3497263,
      3497439, 3497471, 3498015, 3498031, 3498479, 3498735, 3498751, 3499039, 3499519, 3500479, 3500655, 3500799,
      3500911, 3501087, 3501471, 3501551, 3501567, 3501983, 3503871, 3504159, 3504687, 3504751, 3504847, 3505023,
      3505391, 3505407, 3505455, 3505791, 3505903, 3506159, 3506335, 3506671, 3506927, 3506943, 3507455, 3507695,
      3507711, 3507839, 3508847, 3509439, 3509743, 3510783, 3511023, 3511039, 3511343, 3512383, 3512575, 3512799,
      3513583, 3513983, 3514399, 3514783, 3514863, 3515631, 3515951, 3517119, 3517903, 3518463, 3518959, 3519167,
      3519967, 3520127, 3520159, 3520991, 3521007, 3521151, 3521535, 3521775, 3521919, 3521951, 3522031, 3523231,
      3523263, 3523519, 3524143, 3524671, 3525087, 3525119, 3525311, 3525503, 3525631, 3525871, 3525887, 3526127,
      3526175, 3526767, 3527359, 3527807, 3529343, 3530271, 3531199, 3532863, 3533503, 3533695, 3533807, 3534079,
      3534287, 3534367, 3535471, 3535519, 3535903, 3535983, 3535999, 3536031, 3537023, 3537103, 3537119, 3537279,
      3538303, 3538367, 3538879, 3539103, 3540223, 3541119, 3542223, 3542271, 3542559, 3543039, 3543247, 3543455,
      3543663, 3543711, 3543791, 3544095, 3544111, 3544223, 3544447, 3544479, 3544623, 3544959, 3545215, 3545311,
      3545343, 3545407, 3546079, 3546943, 3548127, 3548159, 3549295, 3549391, 3549935, 3549951, 3550415, 3551647,
      3551935, 3552303, 3552367, 3552415, 3552671, 3553503, 3553599, 3553983, 3554271, 3554303, 3554335, 3554607,
      3554623, 3554719, 3555487, 3555839, 3556095, 3556767, 3557631, 3557855, 3558127, 3558511, 3558607, 3558943,
      3558959, 3559327, 3560143, 3560607, 3561471, 3561791, 3562191, 3562239, 3562815, 3563999, 3564015, 3564575,
      3564863, 3564991, 3565215, 3566015, 3566319, 3567007, 3567151, 3568335, 3569903, 3569983, 3571007, 3571439,
      3571583, 3571871, 3572191, 3572207, 3572351, 3572671, 3572719, 3572767, 3573407, 3574207, 3574591, 3574639,
      3576303, 3576319, 3576447, 3576559, 3576575, 3576959, 3577471, 3577711, 3578063, 3578095, 3578351, 3579375,
      3580383, 3580543, 3580911, 3580959, 3581679, 3582751, 3582783, 3583727, 3583935, 3584511, 3585151, 3585503,
      3585663, 3585903, 3586255, 3586303, 3586671, 3586687, 3587455, 3587519, 3587567, 3588655, 3589055, 3589503,
      3589535, 3589871, 3590623, 3590943, 3591039, 3591103, 3591471, 3592223, 3592399, 3592703, 3592991, 3593455,
      3593471, 3593599, 3593679, 3594175, 3594447, 3594863, 3594879, 3595199, 3595679, 3595743, 3596223, 3596335,
      3596511, 3596847, 3596991, 3597727, 3597791, 3597823, 3598031, 3599135, 3599295, 3599599, 3599663, 3600431,
      3600495, 3600543, 3600639, 3600687, 3601007, 3601519, 3601599, 3601919, 3602367, 3602655, 3602687, 3602815,
      3603567, 3603935, 3604175, 3604415, 3605151, 3605183, 3605919, 3606223, 3606271, 3607023, 3607791, 3607807,
      3608255, 3608271, 3608319, 3608623, 3608879, 3609247, 3609759, 3610591, 3610847, 3611007, 3611887, 3612063,
      3613311, 3613439, 3613823, 3613951, 3614447, 3614463, 3614591, 3614927, 3614975, 3615615, 3615855, 3617183,
      3617663, 3617951, 3619135, 3621087, 3621759, 3621919, 3622015, 3622303, 3623071, 3623167, 3623327, 3623791,
      3623919, 3623967, 3624143, 3624351, 3624495, 3624639, 3625119, 3625855, 3627007, 3627327, 3627455, 3627519,
      3628511, 3628543, 3628591, 3628671, 3629695, 3630047, 3630207, 3630527, 3630591, 3630975, 3631743, 3631983,
      3632063, 3632111, 3632543, 3633199, 3633599, 3634479, 3634639, 3634735, 3635231, 3635327, 3635711, 3636095,
      3636383, 3636415, 3636735, 3637231, 3638255, 3638303, 3638783, 3639167, 3639199, 3639743, 3639919, 3639935,
      3640351, 3640511, 3641087, 3641375, 3641983, 3642607, 3642671, 3643007, 3643247, 3643903, 3644111, 3644575,
      3644607, 3644655, 3644671, 3644927, 3645087, 3645471, 3645759, 3646143, 3646207, 3646447, 3646495, 3646975,
      3647343, 3648511, 3648543, 3649263, 3649567, 3649647, 3649727, 3649775, 3650495, 3650751, 3650863, 3651023,
      3651455, 3652351, 3652847, 3653151, 3653279, 3653951, 3654303, 3654335, 3655119, 3656319, 3656703, 3656831,
      3656959, 3657007, 3657455, 3657839, 3657951, 3657967, 3658239, 3658943, 3659263, 3659823, 3660271, 3660735,
      3660831, 3661039, 3661343, 3661503, 3661727, 3661759, 3663311, 3663327, 3663359, 3663999, 3664879, 3665023,
      3665199, 3665359, 3666543, 3666591, 3667167, 3667359, 3668095, 3669759, 3670079, 3670511, 3670767, 3671007,
      3671295, 3671519, 3671935, 3671967, 3673215, 3673247, 3673887, 3674271, 3674367, 3674735, 3674783, 3675071,
      3676207, 3676287, 3677423, 3677439, 3677743, 3677823, 3678015, 3678271, 3678319, 3678623, 3678959, 3679039,
      3679903, 3680127, 3680159, 3680719, 3681311, 3681487, 3682623, 3682751, 3683007, 3683887, 3684479, 3684591,
      3684831, 3685631, 3686079, 3686095, 3686463, 3686623, 3686815, 3687167, 3687231, 3687391, 3688063, 3688319,
      3688863, 3689503, 3689791, 3690015, 3690031, 3690271, 3690719, 3691199, 3691519, 3691967, 3692159, 3693023,
      3693103, 3693551, 3694271, 3694751, 3695103, 3695423, 3695551, 3695743, 3696495, 3696511, 3697087, 3697407,
      3697695, 3698223, 3698911, 3699167, 3699231, 3699743, 3700015, 3700415, 3700863, 3700959, 3701231, 3701295,
      3701503, 3702063, 3702479, 3702943, 3703279, 3703551, 3703743, 3705279, 3705887, 3706495, 3706575, 3707375,
      3707631, 3707647, 3708207, 3708607, 3708783, 3709423, 3709439, 3709487, 3710111, 3710255, 3710623, 3710879,
      3710911, 3711471, 3713023, 3715007, 3715311, 3715583, 3716255, 3716399, 3716511, 3716559, 3716607, 3716975,
      3717087, 3717615, 3717919, 3719487, 3720095, 3720831, 3720959, 3721279, 3721695, 3721855, 3722479, 3722991,
      3723471, 3723519, 3724671, 3724799, 3725631, 3726639, 3727871, 3727999, 3728703, 3729471, 3729519, 3730591,
      3731055, 3731711, 3732159, 3732863, 3733727, 3734143, 3734207, 3734911, 3735039, 3735295, 3735599, 3736047,
      3736063, 3736479, 3736575, 3736895, 3737663, 3737711, 3738095, 3738431, 3738735, 3738751, 3739647, 3739967,
      3740607, 3740799, 3741055, 3741631, 3741743, 3741919, 3742399, 3742847, 3742975, 3743439, 3744575, 3744735,
      3744767, 3745439, 3745855, 3745903, 3745951, 3746687, 3746927, 3746975, 3747071, 3748383, 3748543, 3748975,
      3749023, 3749103, 3749423, 3750111, 3750127, 3750591, 3751359, 3751999, 3752159, 3752495, 3752767, 3752831,
      3752927, 3753087, 3753119, 3753215, 3753407, 3753631, 3754095, 3755119, 3755551, 3755711, 3756351, 3756735,
      3756783, 3756831, 3757215, 3757615, 3758079, 3758319, 3758399, 3758639, 3758703, 3758799, 3760767, 3761087,
      3761871, 3762495, 3762623, 3763007, 3764527, 3764863, 3765023, 3765119, 3765711, 3765791, 3765887, 3766495,
      3766591, 3766831, 3766895, 3766991, 3767039, 3767455, 3767807, 3767839, 3768047, 3768479, 3768959, 3769503,
      3770847, 3771391, 3771583, 3771631, 3771903, 3772159, 3773167, 3773183, 3773311, 3773903, 3773983, 3775215,
      3775231, 3775647, 3776831, 3777071, 3777151, 3778287, 3778879, 3779311, 3779903, 3780335, 3780767, 3781103,
      3781279, 3781503, 3781791, 3782111, 3782271, 3783295, 3783407, 3783871, 3784575, 3784639, 3784751, 3785023,
      3785631, 3785663, 3785711, 3786447, 3786479, 3786495, 3786623, 3787231, 3787263, 3787391, 3787711, 3788031,
      3788095, 3788527, 3789215, 3789279, 3789295, 3790463, 3790719, 3791167, 3791487, 3792063, 3792351, 3792367,
      3793535, 3793887, 3794239, 3794399, 3794687, 3795007, 3795071, 3795151, 3795903, 3795999, 3796223, 3797039,
      3797471, 3797503, 3798559, 3799743, 3799871, 3800095, 3800255, 3800543, 3800575, 3801023, 3801599, 3802079,
      3802111, 3802431, 3802575, 3802591, 3803247, 3803263, 3803295, 3803343, 3804367, 3804415, 3804463, 3805231,
      3805599, 3806143, 3806767, 3806879, 3807279, 3807679, 3807743, 3807935, 3807951, 3808031, 3808511, 3808751,
      3809087, 3809215, 3809343, 3809407, 3811439, 3811487, 3811535, 3811567, 3811583, 3811775, 3811999, 3812031,
      3812559, 3812799, 3813023, 3813311, 3813791, 3813823, 3813935, 3814639, 3815679, 3815807, 3816127, 3816143,
      3816175, 3816223, 3816319, 3816703, 3817711, 3819391, 3819775, 3820191, 3820527, 3820751, 3820863, 3820959,
      3821343, 3821727, 3822367, 3822591, 3823231, 3823311, 3823615, 3823855, 3824383, 3824511, 3824623, 3824767,
      3825055, 3825823, 3826367, 3826719, 3827583, 3827967, 3828383, 3828719, 3828767, 3829151, 3829871, 3830239,
      3830255, 3830559, 3830751, 3831423, 3831935, 3832191, 3832639, 3832703, 3832959, 3833375, 3833727, 3833839,
      3833887, 3834303, 3834607, 3834863, 3834911, 3835039, 3835775, 3836799, 3836927, 3836959, 3837055, 3837343,
      3837375, 3837567, 3838063, 3838447, 3838463, 3838943, 3839615, 3839871, 3840447, 3840511, 3840831, 3840895,
      3841567, 3841663, 3841951, 3841983, 3842079, 3842607, 3842879, 3843055, 3843103, 3844415, 3844815, 3844847,
      3845151, 3845567, 3845615, 3845839, 3845871, 3845887, 3846655, 3846703, 3847039, 3847135, 3847391, 3847471,
      3847615, 3847807, 3847935, 3848671, 3848991, 3849247, 3849535, 3850175, 3850687, 3850879, 3851903, 3851983,
      3852159, 3853007, 3853615, 3854079, 3854191, 3854847, 3854895, 3856079, 3856351, 3856943, 3857711, 3858367,
      3858479, 3858911, 3858943, 3859183, 3859935, 3860223, 3860687, 3861199, 3861247, 3861535, 3861807, 3861967,
      3862015, 3862127, 3862383, 3862431, 3863151, 3863199, 3863231, 3864255, 3864271, 3865663, 3865791, 3866303,
      3866559, 3866735, 3866863, 3867119, 3867135, 3867903, 3868671, 3868879, 3869135, 3869439, 3869631, 3869823,
      3870191, 3870207, 3870575, 3871343, 3871391, 3872703, 3872767, 3872975, 3873247, 3873279, 3873903, 3875311,
      3875647, 3875967, 3876079, 3876095, 3876511, 3877071, 3877119, 3877663, 3878383, 3878815, 3879455, 3879535,
      3879583, 3879663, 3880351, 3881199, 3881215, 3882143, 3883839, 3884159, 3884191, 3884527, 3884703, 3885311,
      3885503, 3886495, 3886639, 3887775, 3887855, 3888575, 3889215, 3889391, 3889711, 3890047, 3890143, 3890591,
      3891519, 3892031, 3892351, 3892383, 3892719, 3893311, 3893567, 3893727, 3893919, 3893951, 3894079, 3894687,
      3894831, 3894991, 3895023, 3895935, 3896191, 3897407, 3897471, 3897567, 3897727, 3897903, 3898239, 3898751,
      3899071, 3899119, 3899423, 3900975, 3901439, 3901759, 3901887, 3901919, 3902143, 3902335, 3902591, 3902975,
      3903023, 3903599, 3903695, 3904127, 3904191, 3904207, 3905391, 3905407, 3905503, 3906095, 3906527, 3906943,
      3907103, 3907631, 3907711, 3908031, 3908143, 3908415, 3909743, 3909759, 3910079, 3911215, 3911887, 3912447,
      3912671, 3912815, 3912863, 3913151, 3913183, 3913583, 3913599, 3914783, 3914943, 3915823, 3915903, 3916223,
      3916271, 3916543, 3916735, 3917055, 3917519, 3917567, 3918319, 3919487, 3920591, 3920639, 3921007, 3921055,
      3921775, 3922239, 3922479, 3922543, 3922879, 3922943, 3922975, 3923455, 3924079, 3924719, 3925247, 3925631,
      3925743, 3925759, 3926079, 3926511, 3926735, 3926783, 3928367, 3928687, 3929599, 3929967, 3930431, 3932223,
      3932383, 3932655, 3933055, 3933087, 3933215, 3933823, 3934703, 3934975, 3935167, 3935471, 3936111, 3936159,
      3936559, 3936879, 3936927, 3937519, 3937919, 3939807, 3939823, 3940415, 3940463, 3940479, 3940511, 3940575,
      3940847, 3941695, 3941791, 3941935, 3942047, 3942463, 3942511, 3942847, 3942863, 3943071, 3943359, 3944351,
      3944495, 3944863, 3945151, 3945199, 3945471, 3945935, 3945983, 3946607, 3946735, 3947119, 3947199, 3948607,
      3948767, 3949247, 3949951, 3950703, 3951007, 3951039, 3951551, 3951807, 3952159, 3952319, 3953343, 3953407,
      3953919, 3954047, 3954127, 3954223, 3954623, 3954895, 3955679, 3955695, 3956671, 3956895, 3956959, 3957439,
      3957727, 3958143, 3958847, 3959231, 3959263, 3960367, 3960767, 3960943, 3961823, 3962015, 3962111, 3962399,
      3962415, 3962879, 3962991, 3963087, 3963103, 3963263, 3963967, 3964015, 3964063, 3964287, 3964447, 3965087,
      3965983, 3966367, 3967423, 3967487, 3967983, 3967999, 3968639, 3968719, 3968751, 3968767, 3969135, 3969231,
      3969743, 3969775, 3969791, 3969823, 3970303, 3970495, 3970591, 3970687, 3971039, 3971071, 3971391, 3971519,
      3971791, 3971823, 3971839, 3972159, 3972207, 3972255, 3972479, 3972639, 3972799, 3973439, 3974559, 3975279,
      3975295, 3975423, 3975807, 3976175, 3976511, 3978351, 3978399, 3978463, 3978799, 3978879, 3979119, 3979231,
      3979295, 3980015, 3980031, 3980447, 3980607, 3981631, 3982079, 3982815, 3982847, 3983103, 3983487, 3983839,
      3983855, 3983983, 3983999, 3984079, 3984367, 3984703, 3984799, 3985135, 3985887, 3986303, 3986367, 3986543,
      3986591, 3987071, 3987103, 3987775, 3988639, 3989311, 3989439, 3989823, 3989983, 3990255, 3990847, 3990911,
      3991791, 3992015, 3992047, 3993199, 3993247, 3993327, 3993455, 3994047, 3994079, 3994559, 3995887, 3995967,
      3996143, 3996415, 3996543, 3996735, 3996799, 3996911, 3996927, 3997423, 3997631, 3997935, 3998015, 3998591,
      3998751, 3999039, 3999199, 4000207, 4000239, 4001823, 4002239, 4002751, 4002863, 4003455, 4003775, 4003839,
      4003887, 4004095, 4004319, 4004351, 4004639, 4004975, 4004991, 4005055, 4005119, 4005375, 4005823, 4006111,
      4007391, 4007423, 4008143, 4008191, 4008735, 4010175, 4010479, 4010623, 4010943, 4011135, 4011199, 4011471,
      4012063, 4012831, 4013311, 4013471, 4013727, 4014303, 4015039, 4015551, 4015567, 4015615, 4015663, 4016383,
      4016751, 4017087, 4017343, 4017567, 4017599, 4017871, 4017919, 4017951, 4018111, 4018367, 4018415, 4018975,
      4019247, 4019583, 4019679, 4019871, 4020223, 4020255, 4021487, 4022175, 4022207, 4022687, 4022719, 4024559,
      4024575, 4024943, 4025215, 4025759, 4026063, 4026095, 4026559, 4026991, 4027167, 4027263, 4028095, 4028159,
      4028527, 4029311, 4029679, 4029983, 4030111, 4030143, 4030367, 4031135, 4031727, 4032255, 4032511, 4033535,
      4033647, 4033663, 4033951, 4034287, 4034767, 4034799, 4035231, 4035455, 4035839, 4036031, 4036287, 4037503,
      4037791, 4039071, 4039327, 4039487, 4040159, 4040239, 4040959, 4041343, 4041599, 4041887, 4042479, 4042911,
      4042959, 4043167, 4043647, 4044223, 4044335, 4045247, 4046015, 4046127, 4046543, 4046591, 4047167, 4047343,
      4047359, 4048351, 4048367, 4048431, 4048511, 4049775, 4049903, 4050335, 4050367, 4050415, 4050671, 4050847,
      4050975, 4051263, 4052415, 4053055, 4053439, 4053503, 4053551, 4053743, 4054207, 4054319, 4054575, 4054847,
      4055487, 4055551, 4056543, 4056815, 4057535, 4058623, 4058671, 4059583, 4059679, 4059759, 4060095, 4060191,
      4060351, 4060927, 4061951, 4062079, 4062399, 4062767, 4063743, 4064127, 4064719, 4064735, 4064927, 4065983,
      4066815, 4067871, 4067951, 4067999, 4068095, 4068287, 4068351, 4068383, 4069615, 4069887, 4072127, 4072383,
      4072687, 4073327, 4074143, 4074175, 4074239, 4074303, 4074431, 4075135, 4075455, 4075567, 4075631, 4076143,
      4076159, 4076223, 4076543, 4077007, 4077055, 4077423, 4077679, 4078063, 4078191, 4078591, 4078847, 4079135,
      4080895, 4081311, 4081519, 4081727, 4082335, 4082495, 4082815, 4082879, 4082943, 4083183, 4083231, 4083615,
      4083647, 4084351, 4084383, 4084783, 4085199, 4085407, 4085871, 4085999, 4086255, 4087455, 4087711, 4087855,
      4088223, 4088303, 4088367, 4089503, 4089919, 4090303, 4090527, 4090687, 4091439, 4092095, 4092143, 4092527,
      4092895, 4093087, 4093183, 4093375, 4094079, 4094191, 4095647, 4096047, 4096159, 4096447, 4096559, 4096927,
      4097263, 4097663, 4097743, 4098495, 4098879, 4099055, 4099199, 4099231, 4099279, 4100335, 4100511, 4100767,
      4100847, 4100863, 4101087, 4101151, 4101247, 4102463, 4103103, 4103135, 4104319, 4104751, 4104959, 4105023,
      4105119, 4105215, 4105935, 4105983, 4106351, 4106367, 4106687, 4106959, 4106991, 4107135, 4107823, 4108607,
      4109055, 4109279, 4109439, 4109759, 4109855, 4109871, 4110191, 4111167, 4111359, 4111663, 4111679, 4111743,
      4111807, 4112063, 4112511, 4112607, 4112831, 4112943, 4114127, 4114543, 4114559, 4114911, 4115151, 4115327,
      4115903, 4116335, 4117199, 4117247, 4117951, 4118399, 4118527, 4119087, 4119279, 4120383, 4121055, 4121599,
      4121631, 4122271, 4122319, 4122367, 4123071, 4123343, 4123391, 4123967, 4124207, 4124527, 4124575, 4125119,
      4125215, 4125807, 4126575, 4126927, 4126959, 4127471, 4127487, 4127775, 4129263, 4129279, 4130463, 4130559,
      4130719, 4131231, 4131311, 4131583, 4132159, 4132719, 4133311, 4133343, 4133359, 4133375, 4133631, 4133935,
      4134047, 4134783, 4135119, 4135151, 4135167, 4135663, 4135919, 4136095, 4136431, 4137455, 4137599, 4138655,
      4138735, 4139807, 4140351, 4140671, 4140783, 4140959, 4141535, 4141551, 4142127, 4142207, 4142959, 4143343,
      4143359, 4143423, 4143743, 4144159, 4144543, 4144799, 4144879, 4145375, 4145471, 4146559, 4146591, 4146847,
      4147103, 4148031, 4148079, 4149439, 4149471, 4149503, 4149727, 4150943, 4151295, 4151535, 4152095, 4152735,
      4152799, 4152863, 4153247, 4153567, 4154047, 4154607, 4154751, 4154815, 4154847, 4155455, 4155503, 4155631,
      4156223, 4156271, 4156287, 4156351, 4156911, 4157487, 4157551, 4158687, 4158943, 4159487, 4159711, 4159871,
      4160287, 4160575, 4160623, 4160639, 4160895, 4161439, 4161583, 4162095, 4162463, 4163327, 4164479, 4164719,
      4164863, 4165743, 4165791, 4165855, 4166591, 4166879, 4167679, 4168127, 4168479, 4168767, 4168815, 4168863,
      4169087, 4169247, 4170287, 4170431, 4170479, 4170655, 4170879, 4171471, 4171519, 4171647, 4171887, 4171903,
      4172031, 4172799, 4172959, 4173055, 4173423, 4173471, 4173551, 4173935, 4174527, 4174959, 4175007, 4175071,
      4176383, 4176895, 4177151, 4177439, 4177663, 4178143, 4178159, 4178239, 4178671, 4178943, 4179359, 4179663,
      4179711, 4180079, 4180847, 4180991, 4181023, 4181407, 4181439, 4181535, 4181663, 4181743, 4181759, 4182047,
      4182127, 4182335, 4183151, 4183199, 4184031, 4184063, 4184383, 4184543, 4184575, 4185215, 4185247, 4185599,
      4186271, 4186351, 4186863, 4187135, 4187615, 4187647, 4187887, 4187903, 4188319, 4189167, 4189935, 4190623,
      4190751, 4190975, 4191231, 4191423, 4191535, 4191999, 4192575, 4192735, 4193151, 4194287, 4194623, 4194975,
      4195055, 4195807, 4196223, 4197311, 4198095, 4198943, 4199151, 4199359] : List ℕ))
    (hc6 : n % 8388608 ∉ ([4199663, 4200319, 4200415, 4200607, 4200927, 4201199, 4201343, 4201455, 4201631, 4201711, 4201951, 4202111,
      4202143, 4202223, 4202479, 4202527, 4203455, 4203551, 4203999, 4204415, 4205023, 4205503, 4205599, 4205695,
      4205887, 4206079, 4206287, 4206319, 4206639, 4206831, 4207231, 4207551, 4208095, 4209119, 4209695, 4209919,
      4210207, 4210559, 4210671, 4211007, 4211391, 4212207, 4212639, 4212799, 4213695, 4213759, 4213791, 4213887,
      4214063, 4214255, 4214271, 4215263, 4215295, 4215423, 4216063, 4216895, 4217279, 4218399, 4218415, 4218751,
      4218911, 4218927, 4220143, 4220383, 4220399, 4220415, 4222415, 4222463, 4223135, 4223487, 4223599, 4223647,
      4224223, 4224255, 4224303, 4224671, 4225087, 4225151, 4226591, 4226751, 4227119, 4227135, 4227583, 4228335,
      4228479, 4229119, 4229279, 4229359, 4229823, 4230127, 4230143, 4230303, 4230351, 4230607, 4231279, 4231327,
      4231375, 4231391, 4231583, 4231839, 4232127, 4232415, 4232447, 4232495, 4232863, 4234015, 4234175, 4234479,
      4234783, 4234911, 4234943, 4234959, 4235375, 4235679, 4236031, 4236287, 4236527, 4236959, 4237167, 4237551,
      4237567, 4238319, 4238799, 4238959, 4239567, 4239599, 4239679, 4240607, 4240799, 4240927, 4241647, 4241919,
      4242127, 4242303, 4242431, 4242687, 4243695, 4244207, 4244223, 4244351, 4244463, 4244895, 4246511, 4246943,
      4247087, 4247199, 4247759, 4247807, 4249855, 4250095, 4251775, 4251807, 4252399, 4252543, 4253231, 4254399,
      4254527, 4254879, 4255039, 4255279, 4255999, 4256239, 4256495, 4256767, 4256799, 4258271, 4258287, 4258415,
      4258543, 4258687, 4259231, 4259567, 4259583, 4260335, 4260351, 4260735, 4261503, 4261791, 4262303, 4263103,
      4263215, 4263359, 4263551, 4264255, 4264415, 4264991, 4265727, 4265839, 4265855, 4265951, 4266143, 4266463,
      4266495, 4266607, 4266879, 4266975, 4266991, 4267455, 4267759, 4268591, 4269727, 4269983, 4270559, 4270591,
      4271231, 4271295, 4271823, 4272319, 4272431, 4272767, 4273615, 4273631, 4273663, 4273919, 4274031, 4274415,
      4274799, 4275167, 4275231, 4275871, 4275903, 4276207, 4276255, 4277183, 4277487, 4277919, 4277967, 4278015,
      4279487, 4280511, 4280543, 4280559, 4280575, 4281039, 4281727, 4281807, 4281823, 4282607, 4282991, 4283167,
      4284095, 4284447, 4285375, 4286111, 4286575, 4287215, 4287295, 4287999, 4288447, 4288703, 4288735, 4288815,
      4289135, 4289231, 4289999, 4290767, 4290783, 4290799, 4291263, 4291903, 4292255, 4292303, 4292719, 4293119,
      4293631, 4293871, 4294015, 4294143, 4294783, 4295279, 4295487, 4295791, 4295807, 4295919, 4296175, 4296911,
      4296943, 4297375, 4297855, 4298175, 4298191, 4298287, 4299583, 4300015, 4300607, 4301279, 4301359, 4301631,
      4301951, 4302063, 4302207, 4302495, 4303007, 4303519, 4304031, 4304319, 4304335, 4304495, 4304543, 4304831,
      4305103, 4305311, 4305455, 4306047, 4306079, 4306367, 4306479, 4307183, 4308031, 4308079, 4308415, 4308687,
      4308735, 4308799, 4309215, 4309231, 4309551, 4309887, 4309919, 4310399, 4310431, 4310735, 4310783, 4311167,
      4312735, 4312767, 4313407, 4313503, 4313791, 4314559, 4314831, 4315343, 4315391, 4315455, 4315695, 4315903,
      4316271, 4316287, 4316991, 4317407, 4317423, 4317823, 4318079, 4318175, 4318927, 4318975, 4319359, 4319935,
      4320031, 4320063, 4320703, 4320815, 4320959, 4321727, 4321839, 4322175, 4322271, 4322847, 4322943, 4323583,
      4323967, 4324031, 4324095, 4324463, 4324511, 4324767, 4324863, 4324895, 4326271, 4326335, 4326367, 4326399,
      4327167, 4327487, 4327535, 4327583, 4328447, 4328639, 4328991, 4329151, 4329167, 4329583, 4329919, 4331215,
      4331487, 4331647, 4332143, 4332223, 4332239, 4332511, 4332703, 4332959, 4332991, 4333551, 4333615, 4333887,
      4334127, 4334527, 4335775, 4336511, 4336831, 4336895, 4337151, 4337359, 4337967, 4338111, 4338159, 4338719,
      4338927, 4339567, 4340335, 4340431, 4340463, 4340703, 4340927, 4341695, 4341919, 4342079, 4343503, 4343551,
      4343871, 4344447, 4344687, 4345023, 4345087, 4345151, 4346575, 4347343, 4347519, 4347551, 4349855, 4349951,
      4350591, 4350703, 4350719, 4351231, 4351295, 4351487, 4352063, 4352127, 4352207, 4352239, 4352879, 4354527,
      4354543, 4354767, 4355711, 4357439, 4357631, 4357663, 4357759, 4358047, 4358207, 4358367, 4358639, 4358815,
      4359071, 4359135, 4360319, 4360831, 4361215, 4361423, 4361679, 4362271, 4362351, 4362655, 4362943, 4363199,
      4363823, 4364335, 4364767, 4365551, 4365823, 4365855, 4366143, 4366239, 4366271, 4366447, 4366815, 4367007,
      4367263, 4367359, 4368495, 4368511, 4369055, 4369407, 4370463, 4371391, 4371647, 4371679, 4371999, 4372159,
      4372527, 4373199, 4373279, 4373311, 4373375, 4373759, 4374047, 4374335, 4374399, 4374463, 4374751, 4375535,
      4375935, 4376447, 4376687, 4376703, 4377599, 4378047, 4378159, 4378399, 4378735, 4379423, 4379839, 4380607,
      4380719, 4381119, 4381423, 4381439, 4382255, 4382527, 4382943, 4383471, 4383743, 4383775, 4384303, 4384975,
      4385471, 4385567, 4385823, 4386111, 4386239, 4386335, 4386591, 4387263, 4387327, 4387359, 4387375, 4387567,
      4387807, 4387839, 4388543, 4388607, 4388799, 4389615, 4389999, 4390335, 4390431, 4390447, 4390943, 4391071,
      4391359, 4391663, 4392351, 4393167, 4393439, 4393471, 4393983, 4394287, 4394303, 4394687, 4394783, 4395119,
      4395215, 4395455, 4395487, 4395503, 4395519, 4395551, 4395647, 4396447, 4396703, 4396751, 4396911, 4397215,
      4397279, 4397535, 4397567, 4397807, 4398239, 4398719, 4399519, 4400447, 4401007, 4401391, 4401871, 4402047,
      4402495, 4403679, 4403743, 4404095, 4404255, 4404383, 4404671, 4405727, 4407615, 4407711, 4408479, 4409199,
      4409215, 4409823, 4410527, 4410863, 4411247, 4411871, 4412031, 4412287, 4412351, 4412447, 4413759, 4413935,
      4414239, 4414335, 4414399, 4414767, 4415231, 4415391, 4415487, 4415535, 4416127, 4416239, 4416255, 4416671,
      4417855, 4417999, 4418175, 4418287, 4418591, 4419055, 4419487, 4419903, 4420223, 4420639, 4422431, 4422463,
      4422591, 4422847, 4422911, 4422975, 4423167, 4423295, 4423583, 4423711, 4423727, 4423791, 4424191, 4424447,
      4426047, 4426367, 4426879, 4427199, 4427263, 4427807, 4427983, 4428575, 4428735, 4430303, 4430623, 4430655,
      4430783, 4431039, 4431151, 4431919, 4432351, 4432703, 4433023, 4433279, 4433311, 4433407, 4434175, 4435391,
      4435903, 4436175, 4436527, 4436671, 4436927, 4437183, 4437407, 4437439, 4437695, 4437759, 4438511, 4438639,
      4439039, 4439151, 4439295, 4439743, 4440111, 4441247, 4441343, 4441551, 4442527, 4442559, 4443551, 4443679,
      4443855, 4444367, 4444415, 4444719, 4445311, 4445647, 4445903, 4446255, 4446367, 4446415, 4446463, 4446767,
      4447215, 4447471, 4448367, 4449535, 4449695, 4449743, 4450623, 4450719, 4451103, 4451135, 4451327, 4451487,
      4451567, 4451871, 4452031, 4452607, 4452895, 4452991, 4453375, 4453503, 4454095, 4454655, 4455295, 4455407,
      4455839, 4455871, 4456431, 4456607, 4457343, 4458911, 4459327, 4459391, 4460015, 4460319, 4460751, 4460863,
      4461087, 4461183, 4461295, 4461695, 4461951, 4461983, 4462463, 4462751, 4463487, 4463599, 4464031, 4464063,
      4464623, 4464671, 4464767, 4464799, 4465055, 4465199, 4466815, 4467135, 4467583, 4468207, 4468223, 4469375,
      4469407, 4469487, 4470207, 4470815, 4470911, 4471407, 4471839, 4472255, 4472559, 4472815, 4473247, 4473343,
      4473391, 4474575, 4474751, 4475327, 4475359, 4475375, 4475519, 4476015, 4476095, 4476415, 4477567, 4477695,
      4478415, 4479599, 4479935, 4479967, 4480767, 4481055, 4481663, 4482287, 4482303, 4482767, 4483135, 4483551,
      4483695, 4483839, 4484127, 4484559, 4484607, 4484719, 4485423, 4485567, 4485743, 4485791, 4485823, 4486175,
      4486623, 4487199, 4488127, 4488431, 4488495, 4488703, 4488943, 4489263, 4489279, 4489439, 4489727, 4490479,
      4491775, 4492143, 4492223, 4492527, 4492751, 4492847, 4492911, 4493343, 4493983, 4494015, 4494031, 4494799,
      4495407, 4495871, 4496319, 4496511, 4496687, 4496879, 4496895, 4497519, 4497903, 4498671, 4499567, 4499583,
      4500287, 4500735, 4500943, 4501103, 4501151, 4501535, 4502719, 4503007, 4504047, 4504175, 4504191, 4504703,
      4504815, 4505071, 4505247, 4505839, 4506559, 4507039, 4507071, 4507183, 4507775, 4508063, 4508143, 4509231,
      4509343, 4510111, 4510447, 4510911, 4510975, 4511183, 4511599, 4511999, 4512383, 4512751, 4512895, 4513215,
      4513263, 4513599, 4513695, 4513919, 4513951, 4514031, 4514351, 4514495, 4514783, 4515199, 4515231, 4515967,
      4516255, 4516303, 4516335, 4516671, 4516991, 4517103, 4517423, 4517535, 4517663, 4517999, 4518303, 4518335,
      4518639, 4519327, 4520063, 4520319, 4520943, 4521023, 4521087, 4521343, 4521375, 4522223, 4522431, 4522975,
      4523039, 4523727, 4524447, 4524495, 4524511, 4524863, 4525039, 4525311, 4525695, 4525775, 4525807, 4526079,
      4526191, 4526527, 4527231, 4527743, 4527983, 4528095, 4528127, 4528511, 4528847, 4529119, 4529135, 4529263,
      4529599, 4530399, 4530735, 4531007, 4531519, 4532351, 4532703, 4532735, 4532863, 4532943, 4533967, 4534687,
      4534719, 4535407, 4536175, 4536543, 4536703, 4537039, 4537311, 4537791, 4538239, 4538927, 4539871, 4540111,
      4540287, 4540575, 4541551, 4541647, 4542159, 4542207, 4542319, 4543183, 4543423, 4543519, 4543647, 4544447,
      4545791, 4546175, 4546431, 4546463, 4546495, 4547055, 4547311, 4547327, 4548095, 4548303, 4549071, 4549663,
      4550255, 4550351, 4550383, 4550559, 4551103, 4551167, 4551199, 4551375, 4552735, 4553023, 4553215, 4553263,
      4553983, 4554367, 4554655, 4555391, 4555503, 4555519, 4555759, 4555807, 4556159, 4556191, 4556271, 4556287,
      4557423, 4558447, 4558575, 4559647, 4560511, 4560543, 4560959, 4561375, 4562159, 4562559, 4562847, 4563583,
      4563951, 4563999, 4564351, 4564383, 4564447, 4564719, 4565231, 4565247, 4565631, 4565695, 4566639, 4566687,
      4567039, 4567231, 4567679, 4568543, 4569567, 4569583, 4570175, 4570223, 4570239, 4570271, 4570351, 4570783,
      4571359, 4571375, 4572543, 4572639, 4572655, 4572911, 4573247, 4573887, 4574143, 4574447, 4574511, 4574623,
      4574879, 4574911, 4575471, 4575743, 4576127, 4576383, 4577343, 4577919, 4578415, 4578431, 4578783, 4578799,
      4579231, 4579263, 4579551, 4579567, 4579647, 4582079, 4582335, 4582527, 4582703, 4583103, 4583471, 4583967,
      4584319, 4584383, 4584559, 4584863, 4585151, 4585599, 4585695, 4586367, 4586607, 4586655, 4586975, 4587567,
      4588783, 4590271, 4591039, 4591295, 4591663, 4591727, 4591823, 4591871, 4592159, 4592639, 4592799, 4593023,
      4593055, 4593087, 4593791, 4594847, 4594879, 4596031, 4596223, 4596463, 4596703, 4596735, 4597247, 4597871,
      4598511, 4599503, 4600351, 4600447, 4600831, 4601247, 4601599, 4601887, 4601967, 4602175, 4602239, 4603071,
      4603183, 4603199, 4603519, 4603599, 4603647, 4604015, 4604223, 4604415, 4605087, 4605391, 4605439, 4606575,
      4606591, 4606703, 4606959, 4607087, 4607183, 4608159, 4608639, 4610079, 4610159, 4610527, 4611311, 4611327,
      4611391, 4612511, 4612575, 4612847, 4612863, 4613247, 4613279, 4614463, 4614767, 4614895, 4615151, 4616735,
      4616815, 4616831, 4619503, 4619583, 4619903, 4620015, 4620335, 4620767, 4620783, 4621039, 4621295, 4621551,
      4621807, 4621951, 4621983, 4622207, 4622655, 4622975, 4623855, 4625055, 4625343, 4625439, 4626479, 4626495,
      4626639, 4626671, 4626911, 4627391, 4628095, 4628959, 4629439, 4629535, 4630063, 4631199, 4631327, 4631359,
      4631583, 4632511, 4633215, 4633535, 4633599, 4634063, 4634079, 4634111, 4634239, 4634671, 4634735, 4634831,
      4634879, 4635103, 4635247, 4635263, 4635903, 4635951, 4636143, 4636719, 4637631, 4637951, 4638255, 4638783,
      4639423, 4639519, 4639983, 4640047, 4640543, 4641279, 4642047, 4642207, 4642255, 4642303, 4642863, 4643023,
      4643439, 4643455, 4644255, 4644975, 4645311, 4645423, 4646143, 4646559, 4647359, 4647615, 4647711, 4648175,
      4648495, 4648735, 4649119, 4649263, 4649951, 4649983, 4650495, 4651215, 4651231, 4651247, 4651263, 4651391,
      4652991, 4653103, 4653503, 4654319, 4654751, 4654799, 4655519, 4656367, 4656383, 4656671, 4656927, 4657359,
      4657455, 4657919, 4658223, 4658591, 4659359, 4659423, 4659439, 4659455, 4660207, 4660639, 4660943, 4661407,
      4661663, 4661759, 4662239, 4662271, 4663039, 4663167, 4663503, 4664015, 4664047, 4664063, 4664191, 4664959,
      4664991, 4665759, 4666047, 4666399, 4666415, 4666495, 4666527, 4666783, 4666927, 4667247, 4668735, 4668831,
      4669503, 4669599, 4669679, 4669855, 4669935, 4670431, 4671647, 4671743, 4672239, 4672319, 4672543, 4672671,
      4672719, 4673055, 4673391, 4673439, 4674239, 4674591, 4675007, 4675903, 4676303, 4676335, 4676735, 4676911,
      4676927, 4677119, 4677247, 4678111, 4678127, 4678271, 4678463, 4678623, 4678783, 4679551, 4680127, 4680431,
      4680575, 4681023, 4681119, 4681631, 4682047, 4682175, 4682783, 4683055, 4683311, 4684287, 4684399, 4684495,
      4684543, 4685119, 4685311, 4685983, 4686303, 4686335, 4686383, 4686831, 4686879, 4687615, 4688927, 4689951,
      4690399, 4690671, 4690687, 4690991, 4691183, 4691583, 4692223, 4692527, 4692687, 4693295, 4693503, 4693663,
      4694495, 4695023, 4695071, 4695759, 4695807, 4696863, 4697327, 4697711, 4697759, 4697807, 4697855, 4698143,
      4698303, 4698607, 4699327, 4699439, 4700367, 4700415, 4700783, 4700927, 4701567, 4701599, 4702431, 4702447,
      4702879, 4702911, 4704735, 4704767, 4705055, 4705135, 4705407, 4705583, 4705951, 4706335, 4706543, 4706815,
      4707455, 4707519, 4707791, 4708287, 4708351, 4708559, 4708607, 4708975, 4709151, 4709503, 4709791, 4709919,
      4710079, 4710303, 4710335, 4710639, 4711743, 4712911, 4713247, 4713279, 4713711, 4713775, 4714143, 4714799,
      4715119, 4715631, 4715647, 4715679, 4715711, 4715743, 4716031, 4716479, 4716799, 4717695, 4717983, 4718015,
      4718831, 4719263, 4719519, 4719935, 4720031, 4721103, 4721471, 4721535, 4721791, 4721823, 4721903, 4722847,
      4722991, 4723359, 4723839, 4723871, 4725055, 4725919, 4726175, 4726207, 4726319, 4727343, 4727423, 4727535,
      4728559, 4728895, 4730527, 4730575, 4730607, 4731199, 4733247, 4734399, 4734495, 4734671, 4735039, 4735215,
      4735295, 4735535, 4735743, 4735807, 4736719, 4736895, 4737135, 4738047, 4738607, 4738815, 4739775, 4739871,
      4739967, 4740655, 4741119, 4741567, 4741599, 4741679, 4742271, 4742623, 4742687, 4742703, 4744159, 4744319,
      4744671, 4744911, 4745071, 4745087, 4745919, 4746175, 4746271, 4746959, 4747311, 4747423, 4747711, 4747807,
      4748063, 4748287, 4748511, 4748831, 4748847, 4748991, 4749807, 4751343, 4751519, 4752127, 4752319, 4752543,
      4752943, 4753855, 4754287, 4754367, 4754463, 4755487, 4755615, 4756223, 4756415, 4756703, 4757023, 4757183,
      4757359, 4757663, 4757999, 4758015, 4758223, 4758255, 4758271, 4758719, 4759023, 4759039, 4759583, 4759999,
      4760255, 4760319, 4761087, 4761455, 4761919, 4762943, 4763135, 4763343, 4763375, 4763391, 4763679, 4763759,
      4764543, 4764863, 4764975, 4765135, 4766191, 4766207, 4766447, 4766463, 4766975, 4767215, 4768415, 4768495,
      4768671, 4769231, 4769263, 4769791, 4770271, 4771135, 4772319, 4773055, 4773119, 4773247, 4773375, 4773503,
      4773951, 4774383, 4775151, 4775407, 4775839, 4775983, 4776639, 4777199, 4777279, 4777423, 4777439, 4777599,
      4778047, 4778687, 4778991, 4779471, 4780143, 4780511, 4780703, 4781055, 4781439, 4782463, 4782559, 4782783,
      4783295, 4784175, 4785151, 4785407, 4786047, 4786079, 4786287, 4786879, 4787183, 4787311, 4787327, 4788127,
      4788335, 4789247, 4789631, 4790431, 4790655, 4791071, 4791855, 4792015, 4792255, 4793087, 4793151, 4793599,
      4794239, 4794271, 4794527, 4795423, 4795503, 4795519, 4795551, 4797119, 4797439, 4797999, 4798575, 4798591,
      4798847, 4799167, 4799263, 4800191, 4800575, 4800735, 4801279, 4801343, 4801407, 4801503, 4801791, 4803615,
      4803695, 4804127, 4804143, 4804831, 4804863, 4804927, 4805311, 4805407, 4806767, 4806863, 4806911, 4807167,
      4807215, 4807375, 4808319, 4808383, 4809455, 4809471, 4810607, 4811007, 4811199, 4811423, 4811455, 4811503,
      4813023, 4813343, 4813551, 4813823, 4814127, 4814527, 4814975, 4815359, 4815407, 4815471, 4815615, 4816191,
      4816287, 4816511, 4816591, 4816623, 4817055, 4817407, 4817647, 4817663, 4818479, 4818559, 4818847, 4820159,
      4820383, 4821743, 4821759, 4822319, 4822719, 4822895, 4822911, 4823199, 4823519, 4823535, 4823935, 4824223,
      4824511, 4824703, 4824735, 4825535, 4825567, 4826783, 4827615, 4829375, 4829423, 4830175, 4830687, 4831103,
      4831471, 4831711, 4831727, 4831871, 4832287, 4832927, 4833599, 4833727, 4834175, 4834239, 4835327, 4835807,
      4835839, 4835967, 4836479, 4836607, 4837103, 4837599, 4837615, 4838783, 4839295, 4839631, 4839679, 4840063,
      4840479, 4841151, 4842367, 4842815, 4842975, 4843135, 4843583, 4844239, 4844287, 4844319, 4844351, 4844671,
      4844799, 4845055, 4846975, 4847007, 4847823, 4847871, 4848255, 4848447, 4848671, 4849055, 4849711, 4850159,
      4850623, 4851007, 4851071, 4851775, 4851839, 4851919, 4852479, 4852847, 4852895, 4852927, 4852943, 4852991,
      4853247, 4853615, 4853663, 4853791, 4853967, 4854015, 4854175, 4854719, 4854831, 4855167, 4855199, 4855231,
      4855343, 4855855, 4856063, 4856431, 4857087, 4857247, 4857279, 4857343, 4857663, 4858351, 4858415, 4859119,
      4859551, 4860015, 4860159, 4860367, 4861039, 4861087, 4861119, 4861135, 4861183, 4861599, 4861855, 4862255,
      4862271, 4862367, 4862575, 4863023, 4863167, 4863391, 4864223, 4864239, 4864703, 4864895, 4865135, 4865439,
      4865743, 4865791, 4866159, 4866287, 4867327, 4867791, 4867839, 4869231, 4869327, 4869535, 4869823, 4870463,
      4870815, 4870943, 4871167, 4872191, 4872399, 4872447, 4872959, 4873343, 4875295, 4876415, 4879135, 4879823,
      4880511, 4880607, 4881279, 4881535, 4881567, 4881791, 4881823, 4882303, 4882415, 4883423, 4883439, 4883487,
      4883615, 4884607, 4886223, 4886271, 4886559, 4887023, 4887039, 4888111, 4888191, 4888543, 4889567, 4889983,
      4890047, 4890111, 4890431, 4890655, 4890751, 4890943, 4891263, 4891583, 4891631, 4891679, 4892399, 4892991,
      4893119, 4894191, 4894255, 4894415, 4894447, 4894463, 4894751, 4895231, 4895487, 4895615, 4895855, 4895903,
      4895935, 4896207, 4896255, 4896383, 4896735, 4897215, 4897391, 4897407, 4897487, 4898623, 4898687, 4898943,
      4899263, 4899743, 4899823, 4900591, 4900607, 4900927, 4901503, 4902127, 4902191, 4902655, 4902943, 4903423,
      4903631, 4903679, 4904047, 4904095, 4904127, 4904399, 4904447, 4904831, 4904927, 4905279, 4905583, 4905599,
      4905727, 4906463, 4906943, 4907775, 4908511, 4909167, 4909775, 4910015, 4910319, 4910335, 4910383, 4910543,
      4911151, 4911407, 4911615, 4911775, 4911807, 4912319, 4912639, 4912671, 4913007, 4913471, 4913855, 4914207,
      4914367, 4914655, 4914719, 4914815, 4915135, 4915311, 4915711, 4915871, 4916223, 4916479, 4917359, 4917407,
      4918015, 4918271, 4918479, 4918511, 4918527, 4918575, 4919151, 4919327, 4919343, 4919407, 4919599, 4919711,
      4919919, 4920991, 4921391, 4922047, 4922495, 4922623, 4922879, 4923887, 4924383, 4924415, 4924543, 4925087,
      4925599, 4925647, 4925679, 4925695, 4926671, 4927135, 4927391, 4928703, 4929071, 4930031, 4930287, 4931823,
      4932575, 4932735, 4932991, 4933055, 4933103, 4933887, 4934591, 4934863, 4934975, 4935071, 4935455, 4936431,
      4937343, 4937791, 4937967, 4938175, 4938447, 4938479, 4938879, 4939311, 4939423, 4939775, 4939999, 4940527,
      4940543, 4940767, 4940927, 4941183, 4941295, 4942495, 4942527, 4942831, 4943167, 4943263, 4943407, 4943615,
      4944111, 4944319, 4944351, 4944367, 4945455, 4945535, 4945919, 4945983, 4946031, 4946047, 4946143, 4946639,
      4946687, 4946751, 4946815, 4947007, 4947055, 4947071, 4947487, 4947583, 4947839, 4948735, 4948975, 4949551,
      4949887, 4950719, 4951039, 4951487, 4952543, 4952703, 4952783, 4953343, 4953503, 4953983, 4954111, 4954591,
      4954831, 4954943, 4955199, 4955247, 4955519, 4956095, 4956607, 4956719, 4956927, 4957167, 4957215, 4958063,
      4959263, 4959679, 4959951, 4959999, 4960415, 4960751, 4960767, 4960815, 4961247, 4961311, 4961391, 4961983,
      4962047, 4962159, 4962751, 4962799, 4963071, 4963103, 4963359, 4964287, 4964799, 4965535, 4966015, 4966095,
      4966895, 4967407, 4967727, 4968191, 4968959, 4969007, 4969631, 4970191, 4970463, 4970991, 4971295, 4971455,
      4971679, 4971823, 4972239, 4972447, 4973055, 4973311, 4974207, 4974335, 4974799, 4974911, 4975311, 4975359,
      4975919, 4976367, 4977263, 4977279, 4978383, 4979007, 4979519, 4979711, 4980351, 4980799, 4981055, 4981231,
      4982399, 4982687, 4982991, 4983279, 4983551, 4984303, 4984687, 4984735, 4985039, 4985455, 4985471, 4985503,
      4986239, 4986271, 4987391, 4988991, 4989039, 4989151, 4989423, 4990079, 4990431, 4990623, 4990879, 4991679,
      4992447, 4992495, 4992927, 4992959, 4993583, 4993695, 4993727, 4993983, 4994495, 4995311, 4995567, 4995711,
      4995967, 4996799, 4997183, 4998271, 4998639, 4999583, 5000127, 5000303, 5000735, 5000895, 5001151, 5001439,
      5001919, 5002287, 5002367, 5002959, 5003327, 5003471, 5004159, 5004223, 5004271, 5004959, 5004991, 5005055,
      5005471, 5006143, 5006463, 5006591, 5006831, 5007807, 5008063, 5008623, 5008943, 5009343, 5009599, 5009631,
      5009647, 5009951, 5010111, 5011135, 5011519, 5011663, 5011679, 5011839, 5012415, 5012639, 5012863, 5012927,
      5013151, 5013199, 5013487, 5013535, 5013663, 5014687, 5015087, 5015999, 5016255, 5016575, 5016703, 5016831,
      5017087, 5017135, 5017215, 5017343, 5017711, 5017839, 5018303, 5018351, 5018367, 5018879, 5019039, 5019327,
      5019615, 5020207, 5021055, 5021215, 5021727, 5021743, 5022015, 5022111, 5022143, 5022527, 5023359, 5024063,
      5024383, 5024639, 5025263, 5025279, 5026927, 5026975, 5027263, 5027695] : List ℕ))
    (hc7 : n % 8388608 ∉ ([5028463, 5028479, 5030911, 5031391, 5031423, 5031679, 5032351, 5032415, 5032559, 5034735, 5035119, 5035167,
      5035455, 5035471, 5035887, 5036351, 5036591, 5036671, 5037039, 5038127, 5038831, 5039343, 5039423, 5039743,
      5040287, 5040543, 5041391, 5041615, 5041775, 5042847, 5043135, 5043231, 5044543, 5044863, 5045231, 5045247,
      5045503, 5046319, 5046335, 5046383, 5047279, 5047551, 5047615, 5047775, 5047935, 5048383, 5048799, 5048815,
      5049599, 5050271, 5050399, 5051423, 5052351, 5052623, 5053567, 5053935, 5053951, 5054527, 5054575, 5054591,
      5055519, 5055743, 5055807, 5055935, 5056575, 5056639, 5056959, 5057791, 5059775, 5061247, 5061887, 5062719,
      5062879, 5063935, 5064127, 5065151, 5065663, 5065935, 5066031, 5066287, 5066527, 5067263, 5067455, 5067519,
      5067551, 5068735, 5068799, 5069007, 5069791, 5071007, 5071263, 5071295, 5071551, 5072543, 5072959, 5073359,
      5074159, 5074543, 5074879, 5075055, 5075135, 5075391, 5075695, 5075743, 5075839, 5076511, 5076639, 5077103,
      5077199, 5077231, 5077375, 5078559, 5079711, 5079967, 5080047, 5080479, 5081327, 5081599, 5081919, 5082111,
      5082239, 5082367, 5082735, 5083343, 5083375, 5083855, 5083935, 5084031, 5084287, 5084415, 5084703, 5085039,
      5085055, 5085631, 5086367, 5087903, 5088159, 5088239, 5088287, 5088671, 5089391, 5089407, 5089759, 5091055,
      5091487, 5092223, 5092479, 5093247, 5093823, 5094127, 5094431, 5094527, 5094559, 5094591, 5094847, 5095295,
      5095743, 5095919, 5095983, 5096431, 5096447, 5097087, 5097583, 5097967, 5098479, 5098799, 5098815, 5099247,
      5099423, 5100031, 5100415, 5100991, 5101183, 5101439, 5102015, 5102127, 5102623, 5102783, 5102895, 5103103,
      5103151, 5103231, 5103519, 5103935, 5104127, 5104639, 5104959, 5105023, 5105119, 5105359, 5105823, 5106159,
      5106991, 5108191, 5108223, 5110271, 5110815, 5110847, 5110975, 5111343, 5112031, 5112703, 5112815, 5113151,
      5113215, 5113295, 5113311, 5113503, 5113599, 5115183, 5115935, 5116863, 5117167, 5117599, 5117695, 5117887,
      5117951, 5118463, 5118703, 5119087, 5119167, 5119487, 5119935, 5120223, 5121055, 5121439, 5121535, 5121903,
      5122287, 5122511, 5122719, 5122751, 5122879, 5123391, 5123743, 5125311, 5125583, 5126175, 5126639, 5126943,
      5127279, 5127423, 5128223, 5128431, 5128895, 5129679, 5129727, 5129887, 5130095, 5130143, 5130863, 5130911,
      5131119, 5131455, 5131567, 5131967, 5131983, 5132223, 5132767, 5132799, 5133087, 5133359, 5134367, 5134831,
      5135487, 5135599, 5135615, 5136031, 5137535, 5138495, 5138687, 5139055, 5139103, 5139263, 5139311, 5139583,
      5140207, 5140671, 5140719, 5141023, 5141279, 5141471, 5141663, 5141919, 5142175, 5142655, 5142975, 5143359,
      5143679, 5143711, 5143791, 5144223, 5144255, 5145023, 5145135, 5145247, 5145503, 5146095, 5146623, 5146863,
      5147775, 5148063, 5148095, 5148367, 5148399, 5148415, 5148895, 5148911, 5149567, 5149663, 5150687, 5150783,
      5151039, 5151519, 5151551, 5152447, 5153087, 5153439, 5153599, 5154271, 5154351, 5154511, 5154943, 5155071,
      5155455, 5155535, 5155567, 5155711, 5155839, 5156287, 5156559, 5156607, 5157423, 5157503, 5157759, 5157855,
      5157887, 5158335, 5158447, 5158655, 5158879, 5158943, 5159023, 5159359, 5160255, 5160479, 5160639, 5161407,
      5162463, 5162495, 5162543, 5163119, 5163631, 5163647, 5163711, 5163727, 5164031, 5164447, 5164799, 5164911,
      5165167, 5165615, 5165759, 5166015, 5166527, 5166799, 5167071, 5167551, 5167663, 5168319, 5168687, 5168959,
      5169599, 5169631, 5171919, 5171967, 5173103, 5173151, 5173695, 5174207, 5174991, 5175791, 5176063, 5176191,
      5176511, 5176559, 5176575, 5176879, 5177071, 5177391, 5177839, 5177855, 5178095, 5178607, 5178831, 5180159,
      5180911, 5180927, 5181295, 5183231, 5183535, 5183695, 5184239, 5184383, 5184767, 5185007, 5185151, 5185263,
      5186031, 5186047, 5187231, 5187439, 5188255, 5188335, 5188351, 5188383, 5189103, 5189535, 5190255, 5190271,
      5190303, 5191119, 5191135, 5191167, 5191839, 5191919, 5191935, 5192159, 5192175, 5192319, 5193023, 5193455,
      5193711, 5193759, 5193791, 5194223, 5194687, 5195247, 5195311, 5195423, 5195631, 5196447, 5196527, 5197039,
      5197599, 5197727, 5198495, 5198527, 5199327, 5199519, 5199935, 5200111, 5200367, 5201215, 5201311, 5201567,
      5201823, 5201951, 5202335, 5202367, 5202399, 5202415, 5202623, 5203263, 5203439, 5204031, 5204639, 5204671,
      5204799, 5205503, 5206127, 5206255, 5206639, 5207007, 5207263, 5207519, 5208127, 5208175, 5208287, 5209471,
      5210559, 5210591, 5211039, 5211375, 5211695, 5212863, 5213055, 5213439, 5213743, 5214367, 5214879, 5214911,
      5215199, 5215263, 5215279, 5216511, 5216703, 5217663, 5218431, 5218751, 5218863, 5219231, 5219295, 5219567,
      5220463, 5220479, 5220607, 5220799, 5221071, 5221151, 5221631, 5221839, 5221935, 5222815, 5223391, 5223455,
      5223535, 5223583, 5223647, 5223839, 5223983, 5224655, 5224703, 5225775, 5225855, 5225887, 5225983, 5226175,
      5226623, 5226943, 5227007, 5227247, 5227519, 5228159, 5228239, 5228287, 5228655, 5229263, 5229343, 5229983,
      5230015, 5230447, 5230495, 5230799, 5230847, 5231295, 5231359, 5231391, 5231727, 5231775, 5232495, 5232959,
      5233119, 5233151, 5233359, 5233967, 5234079, 5234175, 5234383, 5235199, 5235711, 5236031, 5236351, 5236383,
      5236463, 5236479, 5236895, 5237455, 5237503, 5237919, 5238319, 5238639, 5238687, 5239039, 5239199, 5239327,
      5239919, 5239967, 5240047, 5240687, 5241071, 5241151, 5241599, 5241727, 5243887, 5244223, 5244351, 5244543,
      5244575, 5245695, 5245887, 5246831, 5246879, 5247295, 5248159, 5248239, 5249263, 5249343, 5249503, 5249775,
      5250015, 5250527, 5251567, 5251711, 5252127, 5252415, 5252847, 5253951, 5254079, 5254463, 5254815, 5254911,
      5255071, 5255103, 5255215, 5255407, 5255663, 5255807, 5256063, 5256319, 5257071, 5257535, 5257855, 5258207,
      5258991, 5259135, 5259247, 5259503, 5259967, 5261215, 5262143, 5262271, 5262591, 5262639, 5263295, 5263839,
      5263871, 5264079, 5264159, 5264431, 5264511, 5264639, 5265055, 5265343, 5265615, 5266031, 5266559, 5266911,
      5267327, 5267487, 5268015, 5268799, 5268863, 5269743, 5270143, 5270399, 5270463, 5271487, 5271599, 5271855,
      5272063, 5272271, 5272351, 5272831, 5273055, 5273247, 5273807, 5274687, 5274815, 5275007, 5275071, 5275167,
      5275327, 5275695, 5276207, 5277087, 5277391, 5277439, 5277695, 5277935, 5278703, 5278719, 5278959, 5278975,
      5279855, 5279967, 5280543, 5281023, 5281231, 5281439, 5281791, 5282591, 5282879, 5282927, 5283199, 5283359,
      5283535, 5284543, 5285103, 5285279, 5285583, 5285631, 5286127, 5286143, 5286783, 5286895, 5287167, 5287375,
      5287631, 5287679, 5288047, 5288143, 5288831, 5289071, 5289183, 5290815, 5291007, 5291167, 5291519, 5292255,
      5292703, 5292799, 5293055, 5293439, 5294959, 5295087, 5295519, 5295551, 5296543, 5296927, 5297023, 5297263,
      5297311, 5299359, 5300447, 5300543, 5300975, 5301119, 5301215, 5301279, 5301999, 5302399, 5302431, 5303279,
      5303743, 5303855, 5304047, 5304735, 5304879, 5306111, 5306687, 5306863, 5306991, 5307263, 5307503, 5307583,
      5308735, 5309407, 5309423, 5309999, 5310335, 5311935, 5312191, 5312543, 5313007, 5313023, 5314255, 5314303,
      5314431, 5315039, 5315071, 5315279, 5315455, 5315567, 5315743, 5315775, 5316063, 5316079, 5316095, 5316143,
      5316335, 5317055, 5317375, 5317663, 5318111, 5318143, 5318527, 5319615, 5319711, 5319871, 5320447, 5320751,
      5320895, 5321007, 5321151, 5321343, 5321599, 5321919, 5322207, 5322239, 5322399, 5322495, 5322607, 5322783,
      5323375, 5323471, 5323743, 5323807, 5324319, 5324447, 5324671, 5324783, 5324831, 5325119, 5325567, 5326287,
      5326335, 5327087, 5327471, 5327807, 5327871, 5327903, 5328175, 5328367, 5329087, 5329135, 5329407, 5329615,
      5330175, 5330303, 5330383, 5330975, 5331455, 5332207, 5332511, 5332863, 5333023, 5333039, 5333695, 5334655,
      5334895, 5335151, 5335663, 5335679, 5335711, 5335743, 5335807, 5336559, 5336575, 5337199, 5337247, 5337279,
      5337599, 5337711, 5338111, 5338335, 5338367, 5338415, 5338783, 5339519, 5340351, 5340399, 5340463, 5340831,
      5341855, 5342447, 5342463, 5342767, 5343135, 5343359, 5343471, 5343871, 5344367, 5344383, 5344751, 5345183,
      5345439, 5345487, 5345519, 5345951, 5346239, 5346527, 5346559, 5346607, 5346751, 5346863, 5346975, 5347487,
      5347775, 5347823, 5349023, 5349279, 5349823, 5349871, 5350047, 5350127, 5350207, 5350639, 5350959, 5351295,
      5351663, 5352431, 5352607, 5352911, 5353071, 5353679, 5353711, 5354175, 5354431, 5354463, 5354943, 5355967,
      5356543, 5356799, 5357263, 5357311, 5357375, 5357807, 5358015, 5358319, 5358975, 5359007, 5359151, 5359615,
      5359743, 5360623, 5360671, 5360767, 5361183, 5361311, 5361887, 5361983, 5362367, 5363071, 5363135, 5363455,
      5363759, 5364159, 5364191, 5364271, 5364479, 5365295, 5365375, 5365439, 5365983, 5366207, 5367423, 5368527,
      5368575, 5369375, 5369391, 5370879, 5371183, 5371263, 5371519, 5371583, 5372383, 5372415, 5373311, 5373487,
      5374111, 5374847, 5375535, 5376767, 5377135, 5377183, 5377471, 5377567, 5377727, 5377823, 5377903, 5377951,
      5378047, 5378495, 5378799, 5379103, 5379839, 5379967, 5380063, 5380255, 5381087, 5381791, 5382559, 5382591,
      5382639, 5383103, 5384047, 5384959, 5385327, 5385375, 5385935, 5386143, 5386431, 5386479, 5386559, 5386735,
      5386783, 5387375, 5388031, 5388143, 5388783, 5388911, 5389279, 5389343, 5389983, 5390271, 5390367, 5390495,
      5390751, 5391519, 5392239, 5392287, 5392447, 5392863, 5393599, 5393663, 5394335, 5394623, 5394671, 5394687,
      5394751, 5395151, 5395615, 5395919, 5396687, 5396735, 5396975, 5398175, 5399023, 5399711, 5399871, 5400191,
      5400223, 5400639, 5400783, 5400815, 5400895, 5401343, 5401727, 5402815, 5402863, 5403263, 5403343, 5403679,
      5404063, 5404111, 5404911, 5404991, 5405999, 5406079, 5406111, 5406367, 5406399, 5406623, 5407231, 5407359,
      5407647, 5408767, 5409087, 5409999, 5410287, 5410719, 5411039, 5411055, 5411231, 5414127, 5414191, 5414271,
      5414335, 5414591, 5414607, 5415407, 5415839, 5415935, 5417071, 5417087, 5419967, 5420143, 5420159, 5420575,
      5420735, 5422335, 5422463, 5422783, 5422799, 5423151, 5423327, 5423999, 5424031, 5424159, 5424383, 5424511,
      5424543, 5425263, 5425279, 5426111, 5427903, 5427999, 5428335, 5428383, 5428463, 5428671, 5429183, 5429503,
      5429999, 5431103, 5431407, 5431519, 5432191, 5432319, 5432351, 5432575, 5432735, 5432879, 5433455, 5434047,
      5434175, 5434623, 5434687, 5434815, 5435839, 5435951, 5436415, 5436527, 5436959, 5437183, 5437375, 5437759,
      5438063, 5438143, 5438191, 5438575, 5438847, 5438879, 5439215, 5439519, 5440191, 5440447, 5440511, 5440927,
      5441279, 5441647, 5441695, 5442367, 5442751, 5442767, 5442879, 5443103, 5443199, 5443263, 5443279, 5443327,
      5443359, 5443583, 5443615, 5443999, 5444031, 5444063, 5444079, 5444095, 5444127, 5444223, 5444735, 5444767,
      5445327, 5445599, 5445791, 5446255, 5446335, 5446383, 5446815, 5447103, 5447167, 5447407, 5447839, 5448095,
      5448239, 5448319, 5449455, 5449887, 5450239, 5450943, 5450959, 5451071, 5452079, 5452255, 5452671, 5452911,
      5452991, 5453263, 5453279, 5453311, 5454143, 5454271, 5454463, 5454575, 5455295, 5455599, 5456031, 5456191,
      5456431, 5456831, 5457615, 5457983, 5458799, 5458879, 5458927, 5459183, 5459263, 5459439, 5460127, 5460447,
      5460607, 5460863, 5461151, 5461471, 5461631, 5462815, 5462975, 5463519, 5463967, 5464111, 5465407, 5465599,
      5465807, 5466239, 5466751, 5466991, 5467071, 5468207, 5468639, 5468655, 5469215, 5469663, 5469823, 5470239,
      5470527, 5470911, 5471007, 5471423, 5471551, 5472127, 5472159, 5472895, 5473183, 5473247, 5473279, 5473791,
      5474431, 5474927, 5474943, 5475583, 5477311, 5477631, 5477935, 5479199, 5479359, 5479615, 5479663, 5479679,
      5479727, 5480255, 5480383, 5480927, 5481151, 5481375, 5481439, 5481471, 5481599, 5481983, 5482655, 5482751,
      5483775, 5484655, 5484959, 5485055, 5485503, 5486111, 5486127, 5487039, 5487311, 5487391, 5487855, 5487871,
      5488159, 5488447, 5488575, 5489663, 5489695, 5490127, 5490799, 5491103, 5491135, 5491647, 5491695, 5491711,
      5492127, 5492847, 5493535, 5494719, 5494831, 5495039, 5495503, 5495551, 5496047, 5496303, 5496479, 5497599,
      5497855, 5498319, 5499039, 5499087, 5499343, 5499679, 5499711, 5499887, 5500447, 5500575, 5501167, 5501343,
      5501471, 5501823, 5501951, 5502591, 5502911, 5503103, 5503727, 5503743, 5503807, 5503871, 5503983, 5504127,
      5504415, 5504639, 5505007, 5505183, 5505263, 5506031, 5506463, 5506495, 5506943, 5507279, 5507487, 5507535,
      5508415, 5508895, 5509231, 5509663, 5511295, 5511327, 5511919, 5512063, 5513199, 5513247, 5513631, 5514271,
      5514367, 5515135, 5515263, 5516159, 5516319, 5516607, 5516735, 5516799, 5517791, 5517807, 5517871, 5517951,
      5518207, 5519487, 5519743, 5519807, 5519855, 5520255, 5520575, 5520831, 5521279, 5521343, 5521391, 5521823,
      5521967, 5522559, 5523071, 5523935, 5524463, 5524511, 5524783, 5524991, 5525247, 5525663, 5525983, 5526015,
      5526143, 5526399, 5526975, 5527199, 5527247, 5528447, 5529247, 5529471, 5529631, 5530111, 5530239, 5530351,
      5530367, 5530863, 5531343, 5531855, 5531887, 5532287, 5532415, 5533135, 5533183, 5533391, 5533887, 5533935,
      5534207, 5534319, 5534367, 5534751, 5535023, 5535391, 5536543, 5536959, 5537071, 5537279, 5537407, 5537439,
      5537823, 5537839, 5537855, 5538015, 5538287, 5538303, 5538543, 5539055, 5540079, 5541327, 5541375, 5541487,
      5541919, 5542127, 5542559, 5543215, 5543327, 5543583, 5544415, 5544735, 5544895, 5545087, 5545151, 5545263,
      5545599, 5545631, 5546031, 5546095, 5546479, 5547247, 5547519, 5548271, 5549519, 5549551, 5549727, 5550015,
      5550319, 5551295, 5551807, 5552607, 5552959, 5555359, 5555663, 5555695, 5557695, 5557807, 5558479, 5558527,
      5559743, 5560383, 5560575, 5561471, 5561583, 5561839, 5562015, 5562495, 5562527, 5562607, 5563807, 5563855,
      5564735, 5565247, 5565887, 5565999, 5566079, 5566703, 5566719, 5567023, 5567103, 5567215, 5568255, 5568735,
      5569535, 5569919, 5569951, 5570543, 5570591, 5570623, 5570671, 5571487, 5573023, 5573311, 5573439, 5574079,
      5574271, 5574351, 5574383, 5574655, 5574863, 5575295, 5575679, 5575807, 5576095, 5576399, 5576447, 5576559,
      5576927, 5577599, 5577695, 5577711, 5578175, 5578735, 5578783, 5578815, 5578863, 5578879, 5579311, 5580799,
      5581247, 5581279, 5581311, 5581695, 5583871, 5583983, 5584031, 5584287, 5584639, 5584751, 5585007, 5585023,
      5585119, 5585535, 5585887, 5586367, 5586927, 5586975, 5587503, 5587967, 5588687, 5588863, 5589103, 5589439,
      5590175, 5590511, 5590527, 5591759, 5591807, 5591999, 5592223, 5592511, 5592623, 5593199, 5593407, 5594047,
      5594079, 5595167, 5595183, 5595295, 5595775, 5595903, 5596415, 5596671, 5596879, 5597343, 5597951, 5598239,
      5598447, 5598671, 5598703, 5598719, 5599551, 5599903, 5599935, 5599951, 5600719, 5601311, 5601599, 5602239,
      5602607, 5602815, 5602943, 5603967, 5604079, 5604255, 5604607, 5604735, 5604847, 5604991, 5605887, 5606655,
      5606863, 5606895, 5608143, 5608911, 5609951, 5610223, 5610239, 5612015, 5612159, 5612447, 5612783, 5612927,
      5613295, 5614911, 5615055, 5615215, 5615263, 5616319, 5618159, 5618287, 5618687, 5618751, 5618799, 5618927,
      5619935, 5619951, 5620639, 5620735, 5621119, 5621487, 5621871, 5622175, 5622207, 5622255, 5622463, 5622719,
      5623327, 5623343, 5623455, 5623487, 5623807, 5624287, 5624303, 5624511, 5624559, 5625295, 5626479, 5626863,
      5626991, 5627007, 5627359, 5627375, 5628031, 5628127, 5628143, 5628927, 5629311, 5630079, 5630111, 5630367,
      5630447, 5630911, 5631215, 5631519, 5631679, 5632047, 5632303, 5632895, 5633535, 5633567, 5633695, 5634175,
      5634255, 5634751, 5635055, 5635135, 5635183, 5635231, 5635455, 5635551, 5636255, 5636319, 5637023, 5637087,
      5637103, 5637119, 5638255, 5638303, 5638383, 5638623, 5639039, 5639407, 5639711, 5639871, 5640191, 5640239,
      5640303, 5640495, 5640943, 5641263, 5642095, 5642111, 5642175, 5642239, 5642495, 5642687, 5642943, 5642991,
      5643039, 5643231, 5643375, 5643423, 5644511, 5644607, 5645343, 5645727, 5646495, 5647087, 5647679, 5648079,
      5648831, 5649455, 5649519, 5649823, 5650655, 5650815, 5651151, 5651183, 5651423, 5651487, 5651647, 5651759,
      5651871, 5652639, 5652799, 5652991, 5653119, 5653503, 5654399, 5654639, 5655007, 5655023, 5655167, 5655535,
      5655663, 5655855, 5655871, 5656271, 5656735, 5657055, 5657087, 5657295, 5657759, 5658159, 5658239, 5659967,
      5661423, 5661439, 5661663, 5662015, 5662591, 5662879, 5663183, 5663471, 5663727, 5663775, 5664367, 5664495,
      5665215, 5665247, 5665263, 5665487, 5666351, 5666431, 5666463, 5667135, 5668479, 5669343, 5669503, 5669615,
      5670783, 5671151, 5671551, 5671871, 5671967, 5672559, 5672687, 5673855, 5673919, 5674751, 5675055, 5675215,
      5675247, 5675487, 5675519, 5675727, 5675759, 5675775, 5675807, 5675903, 5676159, 5676671, 5676959, 5676991,
      5677695, 5678463, 5678559, 5678831, 5679743, 5679775, 5680159, 5680447, 5681087, 5682111, 5682479, 5682655,
      5683231, 5683247, 5683455, 5683679, 5683823, 5683967, 5683999, 5684287, 5684351, 5684479, 5685183, 5685279,
      5686655, 5686687, 5686719, 5686751, 5686783, 5687023, 5687919, 5688095, 5688255, 5689023, 5689119, 5689375,
      5689823, 5690143, 5690303, 5690607, 5690831, 5691327, 5691439, 5691599, 5692031, 5692527, 5692607, 5692831,
      5692895, 5693343, 5693663, 5693999, 5694879, 5695695, 5696191, 5696447, 5697023, 5697215, 5697311, 5697583,
      5697839, 5698495, 5698527, 5698559, 5698751, 5699071, 5699231, 5699519, 5699807, 5699839, 5700719, 5700767,
      5700847, 5700863, 5701087, 5701311, 5702079, 5702303, 5702335, 5703071, 5703119, 5703375, 5703679, 5703887,
      5703919, 5704687, 5704831, 5704943, 5705407, 5705423, 5705455, 5705471, 5705503, 5705775, 5705935, 5707167,
      5707519, 5707743, 5707935, 5708575, 5708671, 5709215, 5710143, 5710239, 5710655, 5711087, 5711615, 5712511,
      5712543, 5712591, 5714463, 5714815, 5714975, 5715359, 5717999, 5718047, 5718431, 5718847, 5719199, 5719519,
      5719599, 5720223, 5720703, 5720735, 5721071, 5721247, 5721295, 5721967, 5722271, 5723007, 5723167, 5723583,
      5724607, 5724719, 5725055, 5725183, 5725487, 5725695, 5725743, 5726239, 5726623, 5726655, 5727039, 5727199,
      5727391, 5727743, 5728575, 5728895, 5729007, 5729263, 5729791, 5730207, 5730623, 5730847, 5730943, 5731295,
      5731359, 5732031, 5732383, 5732911, 5733567, 5733695, 5734127, 5734431, 5734847, 5734911, 5735407, 5735919,
      5735935, 5736319, 5736767, 5737071, 5737087, 5737983, 5739487, 5739551, 5740223, 5740287, 5740591, 5740607,
      5741103, 5741439, 5741535, 5741759, 5741807, 5741823, 5741871, 5742079, 5742639, 5743071, 5743359, 5743647,
      5743855, 5744127, 5744495, 5745343, 5745359, 5745695, 5746127, 5746719, 5747455, 5747647, 5747711, 5748191,
      5748783, 5748847, 5749359, 5749999, 5750063, 5750815, 5750831, 5751295, 5751455, 5751487, 5751743, 5752271,
      5753535, 5753551, 5754159, 5754495, 5754655, 5754735, 5754783, 5755391, 5755583, 5755599, 5756031, 5756095,
      5756367, 5756975, 5757135, 5757183, 5757423, 5757551, 5758191, 5758495, 5760255, 5760463, 5760671, 5761087,
      5761823, 5761855, 5762287, 5762559, 5762847, 5762927, 5762975, 5763375, 5764223, 5764607, 5765247, 5765359,
      5765375, 5766559, 5766591, 5767215, 5768095, 5768863, 5769119, 5770047, 5770111, 5770479, 5771039, 5771567,
      5772415, 5772735, 5773439, 5773551, 5774303, 5774751, 5774783, 5775487, 5775775, 5775919, 5776111, 5776623,
      5777311, 5777471, 5777519, 5777855, 5778159, 5778239, 5779871, 5780607, 5781631, 5782207, 5782495, 5782831,
      5782847, 5782975, 5783231, 5783295, 5783663, 5783967, 5784047, 5784111, 5784319, 5784831, 5784959, 5785215,
      5785295, 5785711, 5786047, 5786351, 5786431, 5787871, 5788367, 5788415, 5788703, 5789119, 5789231, 5790687,
      5790719, 5791023, 5791039, 5791423, 5791967, 5792223, 5792255, 5792303, 5792575, 5792735, 5792895, 5793087,
      5793487, 5793663, 5794559, 5794687, 5796063, 5796287, 5796559, 5796895, 5797407, 5797423, 5797567, 5797887,
      5799023, 5799215, 5799631, 5800415, 5800431, 5800495, 5800703, 5800991, 5801631, 5801679, 5801727, 5802495,
      5802863, 5802943, 5803039, 5804063, 5804751, 5805103, 5805599, 5805695, 5806287, 5806319, 5806335, 5806575,
      5806639, 5806799, 5806831, 5806847, 5807071, 5807407, 5807599, 5807615, 5808623, 5809087, 5809871, 5809919,
      5810975, 5811519, 5812159, 5812255, 5812991, 5813439, 5813551, 5813887, 5814479, 5814527, 5815023, 5815039,
      5815711, 5815791, 5815807, 5817727, 5818863, 5819167, 5819247, 5819711, 5820895, 5821135, 5821215, 5821631,
      5821695, 5821823, 5822079, 5822111, 5822335, 5823903, 5823983, 5824415, 5824447, 5824735, 5825215, 5825919,
      5826287, 5826799, 5827023, 5827055, 5827199, 5828255, 5828719, 5829087, 5829759, 5829791, 5830879, 5831039,
      5831295, 5831711, 5831743, 5831791, 5832063, 5832639, 5832943, 5833631, 5834815, 5835215, 5835583, 5835759,
      5835903, 5836479, 5836799, 5836911, 5837951, 5838207, 5838847, 5839071, 5839167, 5839231, 5839647, 5839983,
      5840351, 5840831, 5840895, 5841119, 5842687, 5843007, 5843151, 5843199, 5843839, 5843903, 5844079, 5844223,
      5844639, 5844735, 5845039, 5845887, 5845951, 5846127, 5846175, 5847263, 5847423, 5847839, 5848511, 5848607,
      5849151, 5849327, 5849647, 5849919, 5849983, 5850495, 5851247, 5851391, 5852159, 5852575, 5852607, 5852879,
      5853887, 5854367, 5854463, 5854767, 5855551, 5855791, 5855983, 5856383, 5856767, 5856799, 5856895, 5857503,
      5857919, 5858031, 5858047, 5859023, 5859583, 5859967, 5860671, 5860767] : List ℕ))
    (hc8 : n % 8388608 ∉ ([5861071, 5861103, 5861535, 5861919, 5862623, 5862655, 5862943, 5863103, 5863167, 5863423, 5863743, 5863935,
      5864319, 5864559, 5864575, 5864639, 5864959, 5865087, 5865199, 5865631, 5866111, 5866223, 5866239, 5868159,
      5868399, 5868735, 5868959, 5869295, 5869727, 5870047, 5870335, 5870815, 5870831, 5871135, 5871295, 5872095,
      5872367, 5872383, 5872511, 5873135, 5873279, 5874079, 5874303, 5874415, 5875167, 5875439, 5875583, 5876351,
      5876719, 5877055, 5877455, 5877503, 5877951, 5878719, 5880287, 5880303, 5880447, 5880559, 5881327, 5881503,
      5881727, 5882527, 5882559, 5882607, 5882815, 5882863, 5883359, 5883631, 5884383, 5884415, 5884863, 5884959,
      5885183, 5885247, 5885423, 5885695, 5886191, 5886431, 5886447, 5887615, 5887967, 5888047, 5888479, 5888799,
      5889503, 5889519, 5889567, 5890751, 5891391, 5892159, 5892735, 5893055, 5893247, 5893631, 5894191, 5894255,
      5894623, 5894655, 5894767, 5895103, 5895199, 5895391, 5895471, 5895583, 5895615, 5896575, 5896671, 5897519,
      5897695, 5898287, 5899823, 5901567, 5901615, 5901823, 5902111, 5902383, 5902495, 5902543, 5902591, 5902959,
      5903007, 5903743, 5903775, 5903807, 5904031, 5904767, 5904831, 5905183, 5905967, 5906079, 5906175, 5906239,
      5906367, 5906847, 5906879, 5907199, 5907695, 5908719, 5909711, 5910175, 5910719, 5910767, 5910943, 5911151,
      5911231, 5911487, 5911551, 5911967, 5912687, 5912959, 5913279, 5913375, 5913599, 5914271, 5914319, 5914367,
      5914735, 5915039, 5915391, 5915903, 5916143, 5916543, 5917679, 5917807, 5918239, 5918879, 5918911, 5918959,
      5918975, 5919391, 5919519, 5920831, 5920879, 5921279, 5921919, 5923231, 5924335, 5924479, 5924719, 5924735,
      5925119, 5925311, 5925567, 5925631, 5925871, 5925919, 5926447, 5927967, 5929023, 5929455, 5929791, 5930287,
      5931167, 5931759, 5932063, 5932591, 5932927, 5932959, 5933503, 5933759, 5933887, 5934111, 5934495, 5934527,
      5935007, 5935103, 5935599, 5935855, 5935871, 5936159, 5936255, 5936767, 5937647, 5937663, 5937983, 5938047,
      5938143, 5938479, 5938815, 5938895, 5939327, 5939615, 5939647, 5939695, 5940159, 5940207, 5941695, 5942303,
      5942719, 5942783, 5942831, 5943039, 5943807, 5943855, 5944063, 5944623, 5944783, 5944831, 5945087, 5945199,
      5945823, 5945967, 5945983, 5946671, 5946815, 5947087, 5947519, 5947951, 5948287, 5949503, 5949919, 5950335,
      5950591, 5950703, 5951711, 5952047, 5952207, 5952255, 5952895, 5952975, 5953023, 5953231, 5953407, 5954159,
      5954175, 5955263, 5955519, 5956479, 5956847, 5957087, 5957247, 5957279, 5957327, 5958895, 5958959, 5959167,
      5959983, 5960735, 5961087, 5961151, 5961215, 5961423, 5961583, 5961967, 5962351, 5962783, 5963055, 5963135,
      5963455, 5964415, 5964735, 5965439, 5965471, 5965823, 5966319, 5966655, 5966959, 5966975, 5967007, 5967039,
      5967087, 5967103, 5967343, 5967359, 5967775, 5967871, 5968127, 5968175, 5968943, 5969023, 5970159, 5970175,
      5970543, 5972799, 5972959, 5972991, 5973231, 5974271, 5975151, 5975199, 5975231, 5975535, 5975711, 5976367,
      5976383, 5976687, 5976735, 5977135, 5977199, 5977215, 5977503, 5977647, 5979551, 5979583, 5980383, 5980399,
      5980719, 5980991, 5981055, 5981151, 5981311, 5981567, 5981599, 5981679, 5982271, 5983039, 5983439, 5983647,
      5984575, 5984927, 5985439, 5985727, 5986303, 5986511, 5986863, 5987023, 5987055, 5987455, 5988575, 5989183,
      5989343, 5989759, 5989823, 5990095, 5990527, 5991295, 5991743, 5992383, 5992895, 5993199, 5993215, 5994031,
      5994495, 5994559, 5994623, 5994703, 5994815, 5995055, 5995199, 5995215, 5995263, 5995391, 5995583, 5995631,
      5995647, 5996271, 5997103, 5997183, 5997535, 5997551, 5997567, 5998127, 5998335, 5998719, 5999295, 5999423,
      5999807, 6000175, 6000639, 6001119, 6001343, 6001791, 6002223, 6002687, 6003247, 6003407, 6003679, 6003775,
      6003823, 6003871, 6004543, 6004863, 6005743, 6005759, 6005791, 6006479, 6006527, 6006943, 6007231, 6007263,
      6007807, 6008367, 6008527, 6008559, 6008575, 6009327, 6009599, 6010319, 6010335, 6010367, 6010399, 6011599,
      6011647, 6012351, 6012735, 6013055, 6013247, 6013375, 6013487, 6013887, 6013983, 6015855, 6015935, 6016255,
      6016303, 6016639, 6016751, 6016767, 6017055, 6017183, 6017535, 6017743, 6017791, 6018559, 6018927, 6019039,
      6019695, 6019839, 6019871, 6020255, 6020591, 6021023, 6022623, 6022655, 6022783, 6022863, 6023231, 6023279,
      6023887, 6024447, 6024495, 6024943, 6025519, 6026431, 6026751, 6026879, 6027119, 6028015, 6029631, 6029951,
      6030063, 6030239, 6030719, 6030815, 6031487, 6032127, 6032591, 6032623, 6032703, 6033263, 6033439, 6033711,
      6033823, 6034031, 6034367, 6034991, 6036719, 6036991, 6037119, 6037311, 6037567, 6037999, 6038847, 6039007,
      6039199, 6039615, 6039663, 6040783, 6041503, 6042015, 6042079, 6042303, 6042559, 6042815, 6043183, 6043647,
      6044031, 6044095, 6044127, 6044351, 6044783, 6044927, 6045215, 6045631, 6046687, 6047103, 6047215, 6047855,
      6048751, 6048767, 6049311, 6049951, 6051375, 6051775, 6051903, 6052047, 6052607, 6052847, 6053407, 6054047,
      6054111, 6054879, 6054943, 6055039, 6055295, 6055407, 6056143, 6056383, 6056639, 6057519, 6057919, 6058143,
      6058527, 6059231, 6059551, 6059567, 6059711, 6060031, 6060095, 6060159, 6060255, 6060751, 6060799, 6060831,
      6061119, 6061167, 6061951, 6062063, 6062751, 6062831, 6063135, 6063263, 6063519, 6063663, 6064831, 6065791,
      6066335, 6066671, 6066687, 6066927, 6066975, 6067423, 6067743, 6067839, 6067903, 6068223, 6068943, 6068975,
      6068991, 6069311, 6069359, 6069631, 6069887, 6070303, 6070687, 6070719, 6070943, 6071039, 6071711, 6072639,
      6073343, 6073663, 6073855, 6074863, 6074879, 6075503, 6075807, 6076031, 6076095, 6076271, 6076863, 6076895,
      6077167, 6077183, 6077599, 6079215, 6079647, 6079727, 6081855, 6082719, 6083039, 6083455, 6083743, 6084223,
      6084255, 6085055, 6085791, 6086191, 6086303, 6086591, 6086703, 6086975, 6087919, 6088319, 6088943, 6089023,
      6089887, 6090191, 6090351, 6090479, 6090991, 6091231, 6091391, 6091423, 6091807, 6093119, 6093279, 6093631,
      6094383, 6094591, 6094783, 6094831, 6094879, 6094895, 6095167, 6095343, 6095359, 6095599, 6096127, 6096191,
      6096511, 6096799, 6097391, 6098847, 6099263, 6099583, 6099999, 6100927, 6101791, 6102207, 6102527, 6102655,
      6102975, 6103023, 6103071, 6104191, 6104319, 6104543, 6104575, 6104735, 6104943, 6104991, 6105087, 6105295,
      6105343, 6106559, 6107695, 6108095, 6108575, 6109215, 6109423, 6109663, 6109679, 6109983, 6110079, 6111295,
      6112383, 6112511, 6112703, 6112719, 6112767, 6112927, 6113135, 6113535, 6113903, 6114239, 6114719, 6114751,
      6114815, 6114863, 6115551, 6115583, 6116031, 6116799, 6117071, 6117375, 6117407, 6117583, 6117615, 6117871,
      6117999, 6118335, 6118639, 6119071, 6119103, 6120383, 6120703, 6121119, 6121727, 6122095, 6122303, 6122911,
      6122959, 6123455, 6123743, 6123759, 6123823, 6124191, 6124223, 6124271, 6124319, 6124415, 6125247, 6125311,
      6125775, 6125791, 6125807, 6126463, 6126527, 6126831, 6128287, 6128799, 6130495, 6130687, 6130927, 6131103,
      6131151, 6132351, 6132863, 6132991, 6133439, 6133615, 6133631, 6134655, 6136223, 6136367, 6137391, 6138175,
      6138335, 6139375, 6139631, 6140063, 6140799, 6140959, 6141055, 6141087, 6141343, 6141823, 6142399, 6143007,
      6143167, 6143423, 6143679, 6144559, 6144895, 6145263, 6145583, 6145743, 6145791, 6146463, 6146495, 6147567,
      6147631, 6148511, 6148847, 6149679, 6150015, 6150463, 6150767, 6151103, 6151151, 6151199, 6151887, 6152239,
      6152319, 6152639, 6152831, 6153087, 6153183, 6153535, 6153935, 6153983, 6154655, 6155423, 6155775, 6156591,
      6156911, 6157343, 6157823, 6158975, 6159343, 6159391, 6159551, 6159871, 6159919, 6160447, 6160495, 6161311,
      6161343, 6161727, 6161791, 6161887, 6162175, 6162911, 6163647, 6163695, 6163967, 6164511, 6164783, 6164799,
      6165103, 6165151, 6165535, 6166383, 6167151, 6167247, 6167295, 6168063, 6168639, 6168687, 6169839, 6169855,
      6171087, 6171295, 6171327, 6171391, 6171839, 6172319, 6172975, 6173295, 6173375, 6173887, 6173935, 6175359,
      6175743, 6175855, 6175999, 6176495, 6177007, 6177791, 6178047, 6178671, 6178927, 6179231, 6179311, 6179695,
      6180383, 6180543, 6180767, 6181535, 6181663, 6182015, 6182447, 6183407, 6183535, 6183919, 6184063, 6184607,
      6185119, 6185455, 6185951, 6186655, 6187135, 6187167, 6187455, 6187471, 6187679, 6187887, 6188591, 6188655,
      6189247, 6189359, 6189855, 6190047, 6190559, 6190639, 6191343, 6192255, 6192287, 6192575, 6192671, 6193311,
      6193823, 6194143, 6195327, 6195647, 6196031, 6196223, 6196351, 6196463, 6196479, 6196847, 6196863, 6196943,
      6196991, 6197359, 6197487, 6197999, 6198015, 6198399, 6198831, 6199167, 6199263, 6200015, 6200047, 6200063,
      6200287, 6200447, 6200863, 6201151, 6201471, 6201663, 6202015, 6202751, 6203839, 6204415, 6204671, 6204735,
      6204975, 6205135, 6205183, 6206207, 6206335, 6206431, 6206591, 6206687, 6207343, 6207359, 6207455, 6207935,
      6208207, 6208255, 6208543, 6208575, 6208639, 6208831, 6208895, 6208959, 6209055, 6209343, 6209663, 6210095,
      6210543, 6210559, 6211007, 6211455, 6212063, 6212223, 6212303, 6212479, 6212607, 6213311, 6213375, 6213743,
      6214047, 6214111, 6214351, 6214399, 6215103, 6215215, 6215551, 6215647, 6216127, 6216239, 6216447, 6216735,
      6216815, 6217263, 6218207, 6218479, 6218719, 6219471, 6219935, 6220543, 6220831, 6221423, 6221503, 6221679,
      6222239, 6222959, 6223519, 6223551, 6223727, 6224927, 6225055, 6225087, 6225455, 6226143, 6226415, 6226671,
      6226927, 6227711, 6228207, 6228463, 6229295, 6229743, 6231199, 6231999, 6232111, 6232543, 6232575, 6232783,
      6232831, 6232863, 6233343, 6233727, 6234431, 6234751, 6235167, 6235551, 6235887, 6236015, 6236623, 6236799,
      6236959, 6240495, 6240575, 6240735, 6240751, 6240895, 6242031, 6242175, 6242527, 6243711, 6243743, 6243807,
      6243823, 6243999, 6244207, 6244991, 6245231, 6245679, 6246175, 6246911, 6248447, 6248511, 6248607, 6248943,
      6249951, 6250143, 6250367, 6250719, 6251903, 6251967, 6252015, 6252607, 6253215, 6253247, 6253375, 6253423,
      6253503, 6253567, 6254639, 6254831, 6255103, 6255487, 6256287, 6256319, 6256639, 6256703, 6256751, 6257471,
      6257727, 6257775, 6257791, 6258047, 6259615, 6260207, 6260271, 6260975, 6261439, 6261887, 6262015, 6262479,
      6262991, 6263679, 6264479, 6264511, 6264575, 6264799, 6264831, 6264879, 6264895, 6265663, 6265727, 6265919,
      6265967, 6266015, 6267327, 6267583, 6267711, 6269055, 6269167, 6269631, 6269951, 6270399, 6270703, 6271087,
      6271183, 6271535, 6271967, 6271999, 6272031, 6272159, 6272415, 6272447, 6272703, 6272991, 6273055, 6273071,
      6273135, 6274239, 6274591, 6274751, 6275103, 6275391, 6275519, 6276095, 6276255, 6276351, 6276607, 6276735,
      6276863, 6277231, 6277743, 6277823, 6278143, 6278895, 6278911, 6278943, 6279279, 6279375, 6279423, 6279727,
      6280127, 6280303, 6280911, 6281183, 6281535, 6281775, 6282399, 6282431, 6282543, 6282879, 6282959, 6283375,
      6283775, 6284767, 6284799, 6284927, 6285039, 6285471, 6285631, 6286031, 6286079, 6286319, 6286495, 6286847,
      6287087, 6287135, 6287615, 6287775, 6287999, 6289087, 6289103, 6289919, 6290671, 6290687, 6291775, 6292207,
      6292351, 6292943, 6292959, 6293119, 6293375, 6294271, 6294975, 6295407, 6295455, 6295871, 6296191, 6296511,
      6296815, 6297343, 6298351, 6298863, 6299263, 6299807, 6300143, 6300911, 6301151, 6301567, 6302367, 6302447,
      6302655, 6302751, 6303215, 6303647, 6303679, 6303791, 6304495, 6304511, 6304703, 6305535, 6306271, 6306415,
      6306431, 6307071, 6307119, 6307135, 6307567, 6307871, 6308335, 6309119, 6309359, 6309423, 6310559, 6310639,
      6310943, 6311103, 6311871, 6312991, 6313007, 6313087, 6313423, 6314047, 6314143, 6314191, 6314607, 6314943,
      6315007, 6315311, 6315327, 6315455, 6315903, 6316479, 6316511, 6317311, 6317551, 6318143, 6318559, 6319231,
      6320063, 6320431, 6320639, 6320831, 6321119, 6321407, 6321455, 6321567, 6321631, 6322239, 6322287, 6322303,
      6322383, 6323135, 6323583, 6323647, 6323743, 6324671, 6324703, 6325919, 6326511, 6326975, 6327279, 6327535,
      6327551, 6327791, 6329023, 6329311, 6329391, 6329647, 6329807, 6330015, 6330575, 6330607, 6330623, 6331359,
      6331775, 6332063, 6332831, 6334575, 6334591, 6334719, 6335183, 6335215, 6335263, 6335359, 6335743, 6336751,
      6337279, 6337647, 6337759, 6337951, 6338767, 6338815, 6339903, 6339999, 6341119, 6341631, 6341887, 6342783,
      6343071, 6343375, 6343455, 6343663, 6344095, 6344559, 6344607, 6344911, 6344959, 6345119, 6345407, 6345423,
      6345455, 6345839, 6345887, 6346623, 6347759, 6348191, 6348607, 6348911, 6349279, 6349791, 6350975, 6351007,
      6351263, 6352031, 6352751, 6352799, 6353151, 6353311, 6353343, 6353951, 6354047, 6354079, 6354943, 6355263,
      6355439, 6355839, 6355951, 6355999, 6356095, 6356735, 6357487, 6357503, 6357983, 6357999, 6358047, 6358655,
      6359519, 6360511, 6360607, 6361119, 6361407, 6361535, 6362143, 6362751, 6362879, 6363455, 6363615, 6363647,
      6363855, 6364655, 6364671, 6365343, 6366239, 6366527, 6366879, 6366975, 6368031, 6368063, 6369215, 6369279,
      6369727, 6369919, 6370047, 6370495, 6371567, 6371583, 6372047, 6373023, 6373247, 6373359, 6373535, 6374783,
      6375071, 6376383, 6376687, 6376751, 6377215, 6377407, 6377663, 6377983, 6378543, 6379759, 6380143, 6380959,
      6380991, 6381055, 6381439, 6381471, 6381503, 6381599, 6381791, 6382127, 6382271, 6382527, 6382911, 6383263,
      6384079, 6384447, 6385263, 6385599, 6385775, 6385967, 6386175, 6387151, 6387359, 6387711, 6387919, 6387935,
      6387951, 6388095, 6388847, 6388863, 6389407, 6389663, 6390431, 6391503, 6392047, 6392639, 6392687, 6392703,
      6392943, 6393071, 6393455, 6394655, 6395007, 6395119, 6395135, 6395343, 6395551, 6396351, 6397423, 6397855,
      6398511, 6398623, 6398783, 6398943, 6399215, 6399391, 6400239, 6400255, 6400895, 6401183, 6401487, 6402255,
      6403199, 6403231, 6403519, 6404543, 6405247, 6405567, 6405615, 6405759, 6405887, 6406703, 6406815, 6406847,
      6407071, 6407663, 6407887, 6407935, 6409199, 6409631, 6409983, 6410559, 6410655, 6411039, 6412223, 6412255,
      6412351, 6412607, 6412735, 6413007, 6413855, 6413871, 6413951, 6414975, 6415039, 6415327, 6416079, 6416111,
      6416127, 6416511, 6417023, 6417967, 6418543, 6418975, 6419679, 6419999, 6420159, 6420415, 6420479, 6420863,
      6420991, 6421183, 6421375, 6421631, 6422015, 6422063, 6423519, 6423551, 6423967, 6423999, 6424319, 6424687,
      6424735, 6425279, 6425535, 6426047, 6426143, 6426783, 6427167, 6427647, 6428415, 6429055, 6429375, 6429391,
      6430175, 6430255, 6431487, 6431679, 6432623, 6432927, 6433727, 6434863, 6435263, 6435359, 6435455, 6435711,
      6435775, 6436079, 6436607, 6436719, 6436895, 6437359, 6437487, 6437583, 6437615, 6437855, 6438943, 6439679,
      6440095, 6440431, 6440447, 6440815, 6440863, 6441023, 6441583, 6441839, 6442303, 6442751, 6443647, 6443727,
      6443903, 6444287, 6444447, 6444495, 6444671, 6445087, 6445119, 6445551, 6445567, 6446751, 6448287, 6448623,
      6449007, 6449471, 6449775, 6449791, 6450031, 6450303, 6451391, 6451439, 6451679, 6451695, 6451823, 6451839,
      6452479, 6452639, 6452863, 6453311, 6453743, 6454463, 6454511, 6454815, 6454943, 6454975, 6455343, 6455967,
      6456559, 6456815, 6456959, 6457247, 6457343, 6457663, 6458047, 6458351, 6458367, 6458575, 6458863, 6459503,
      6459615, 6459631, 6459807, 6460063, 6461503, 6461935, 6462399, 6462655, 6463007, 6463167, 6463391, 6463423,
      6463903, 6464159, 6464239, 6464415, 6464511, 6465023, 6465407, 6465647, 6466543, 6466559, 6468607, 6468831,
      6469151, 6469743, 6470431, 6471199, 6471295, 6471359, 6471615, 6471727, 6472447, 6472959, 6473087, 6473167,
      6473199, 6473263, 6473599, 6473855, 6474431, 6474751, 6474783, 6474879, 6475887, 6475999, 6476479, 6477183,
      6477247, 6477759, 6477887, 6478271, 6478303, 6479087, 6479407, 6479551, 6479983, 6480095, 6480319, 6480623,
      6480895, 6480927, 6481151, 6481359, 6482127, 6482367, 6482975, 6483263, 6483503, 6485023, 6485295, 6485375,
      6485439, 6485695, 6486223, 6486767, 6487343, 6487599, 6487791, 6488815, 6489503, 6489727, 6490319, 6490527,
      6490815, 6491247, 6491295, 6491679, 6491839, 6492415, 6492607, 6492639, 6492671, 6492927, 6493183, 6494687,
      6494719, 6495215, 6495871, 6495903, 6495983, 6496415, 6498159, 6499055, 6499071, 6499439, 6499487, 6499567,
      6499647, 6499967, 6500543, 6500591, 6500671, 6500895, 6501247, 6501839, 6501855, 6501887, 6502255, 6502527,
      6502879, 6503039, 6503743, 6504095, 6504175, 6504607, 6504943, 6505343, 6505407, 6505631, 6506351, 6506399,
      6507247, 6507759, 6508447, 6508735, 6508783, 6508863, 6509023, 6509951, 6509983, 6510047, 6511087, 6511391,
      6511487, 6511935, 6513119, 6513135, 6513823, 6513983, 6515007, 6515327, 6515455, 6516671, 6517375, 6518239,
      6518991, 6519999, 6520111, 6520735, 6520863, 6521311, 6521759, 6522111, 6522495, 6523199, 6523711, 6524015,
      6524031, 6524095, 6524159, 6524415, 6524927, 6525135, 6525151, 6525999, 6526079, 6526399, 6527231, 6527775,
      6528703, 6528719, 6529071, 6529519, 6529855, 6529951, 6530015, 6530175, 6531871, 6532255, 6532351, 6532719,
      6532767, 6533327, 6533535, 6534079, 6534559, 6534591, 6534607, 6534655, 6534703, 6535375, 6535423, 6536447,
      6536575, 6536607, 6536639, 6536895, 6536911, 6536959, 6537263, 6537439, 6537455, 6537775, 6538239, 6538495,
      6539375, 6540063, 6540543, 6540959, 6541519, 6541567, 6541631, 6542111, 6542847, 6543295, 6543359, 6543919,
      6544079, 6544511, 6544623, 6544799, 6545519, 6545647, 6546431, 6546687, 6546895, 6547151, 6547567, 6547615,
      6547919, 6548639, 6548735, 6549151, 6549759, 6549919, 6550527, 6550639, 6550687, 6551487, 6551759, 6552175,
      6552319, 6552703, 6552959, 6553327, 6553839, 6554239, 6554271, 6554495, 6554607, 6555039, 6555071, 6555775,
      6556111, 6556879, 6557471, 6557695, 6558015, 6558111, 6558239, 6558879, 6559279, 6559903, 6560063, 6560495,
      6560639, 6560927, 6561519, 6561599, 6561775, 6561919, 6561951, 6562207, 6562751, 6562847, 6564287, 6564863,
      6565071, 6565103, 6565183, 6565375, 6565583, 6565615, 6566383, 6566639, 6566783, 6567023, 6567391, 6567471,
      6568159, 6568255, 6568559, 6569711, 6569855, 6570303, 6570943, 6570975, 6572095, 6572479, 6573247, 6573359,
      6573823, 6574559, 6574591, 6574719, 6574847, 6574975, 6575263, 6575567, 6575583, 6575775, 6576575, 6576751,
      6576895, 6577119, 6577711, 6578047, 6579231, 6579679, 6580287, 6580463, 6580703, 6580863, 6580991, 6581759,
      6581967, 6582575, 6582783, 6582895, 6583327, 6583775, 6583967, 6584639, 6585023, 6585039, 6585087, 6585535,
      6586239, 6586431, 6587007, 6587039, 6587391, 6587631, 6588655, 6588927, 6589647, 6589679, 6589903, 6590879,
      6590959, 6590975, 6591135, 6591183, 6591423, 6591951, 6592159, 6593311, 6593471, 6593727, 6593839, 6594671,
      6595199, 6595231, 6595583, 6596095, 6596335, 6596463, 6596719, 6596735, 6596767, 6596847, 6597631, 6597887,
      6599071, 6599151, 6599167, 6600223, 6601215, 6601535, 6601983, 6603423, 6604239, 6604271, 6604527, 6604927,
      6605295, 6605759, 6606271, 6606383, 6607007, 6607263, 6608111, 6608959, 6609151, 6609343, 6609391, 6609647,
      6610159, 6610399, 6610479, 6610751, 6611935, 6612351, 6612431, 6613119, 6613455, 6613487, 6613695, 6613823,
      6613951, 6614335, 6614463, 6614687, 6615087, 6615455, 6615487, 6615599, 6615791, 6616063, 6616703, 6616831,
      6617839, 6617919, 6618175, 6618239, 6618495, 6618527, 6618591, 6618671, 6619375, 6619807, 6619839, 6619887,
      6620127, 6620191, 6621599, 6621647, 6621887, 6622527, 6622655, 6622975, 6623231, 6623279, 6623679, 6623711,
      6624255, 6624895, 6624975, 6625023, 6625135, 6625279, 6625439, 6625999, 6626175, 6626271, 6626415, 6626863,
      6626943, 6627551, 6628095, 6628479, 6629231, 6629247, 6630399, 6630527, 6630847, 6631871, 6631903, 6631983,
      6632447, 6633215, 6633583, 6633599, 6633951, 6634191, 6634367, 6634943, 6635199, 6635391, 6635455, 6635503,
      6635551, 6636079, 6636287, 6636671, 6637423, 6638575, 6638623, 6639087, 6639311, 6639359, 6639775, 6641359,
      6641775, 6642111, 6642159, 6642175, 6642463, 6643247, 6643583, 6643615, 6643647, 6643743, 6643759, 6645455,
      6645615, 6645967, 6646511, 6646527, 6646767, 6646943, 6647279, 6647295, 6647503, 6647535, 6648319, 6648527,
      6649135, 6650655, 6651183, 6651199, 6651599, 6651807, 6652415, 6653087, 6653183, 6653567, 6653823, 6653855,
      6655471, 6655727, 6656319, 6656639, 6657327, 6657695, 6658543, 6659327, 6659743, 6659999, 6660575, 6660591,
      6660735, 6661247, 6661359, 6661503, 6661599, 6661791, 6661871, 6661999, 6662383, 6662399, 6662463, 6662783,
      6663199, 6663631, 6663663, 6663839, 6664431, 6664895, 6665631, 6666479, 6667071, 6667263, 6667375, 6667967,
      6668511, 6669551, 6669791, 6669807, 6671487, 6671775, 6671903, 6672607, 6673087, 6673407, 6673791, 6674495,
      6674639, 6674687, 6674927, 6675391, 6675583, 6675951, 6676159, 6676527, 6676719, 6679327, 6679359, 6679487,
      6679711, 6679999, 6680095, 6680255, 6680623, 6681119, 6681135, 6681535, 6681983, 6682303, 6682831, 6682879,
      6683519, 6683759, 6684031, 6684063, 6684127, 6684655, 6684703, 6684735, 6684783, 6684831, 6686783, 6687423,
      6687855, 6687903, 6688191, 6688287, 6688767, 6689087, 6689311, 6689519, 6689791, 6689839, 6690511, 6690687,
      6691071, 6691807, 6691999, 6692255, 6692287, 6692847, 6692895, 6692927, 6692975, 6693423, 6694143, 6696047,
      6696095, 6696191, 6696447, 6697279, 6697503, 6697599, 6697983, 6698031, 6698095, 6698751, 6699119, 6699231,
      6699999, 6700063, 6700447, 6700735, 6700783, 6701215, 6701375, 6702239] : List ℕ))
    (hc9 : n % 8388608 ∉ ([6702719, 6702799, 6702847, 6703519, 6703583, 6703743, 6704111, 6704639, 6705311, 6705471, 6705567, 6705791,
      6705871, 6706335, 6706623, 6707311, 6707823, 6708207, 6709407, 6709663, 6709759, 6710015, 6710079, 6710431,
      6710511, 6710591, 6711615, 6712479, 6712783, 6712815, 6713647, 6713967, 6713983, 6714015, 6714063, 6714847,
      6715711, 6717055, 6717135, 6717487, 6717503, 6718079, 6718191, 6718703, 6719103, 6719359, 6719807, 6720127,
      6720751, 6720975, 6721007, 6721151, 6721567, 6721855, 6722207, 6722495, 6722591, 6723455, 6723631, 6724063,
      6724143, 6724543, 6725119, 6725743, 6726271, 6727407, 6728735, 6728959, 6729759, 6730431, 6730943, 6731647,
      6732831, 6733103, 6733695, 6733871, 6734751, 6735103, 6735231, 6735263, 6735599, 6736319, 6736831, 6737439,
      6737455, 6737951, 6738335, 6738719, 6739135, 6739183, 6739503, 6739903, 6740015, 6741023, 6741471, 6742127,
      6742143, 6742175, 6742239, 6743007, 6743295, 6743455, 6743711, 6744175, 6744511, 6745023, 6745343, 6745631,
      6745647, 6745711, 6745855, 6745887, 6746159, 6746527, 6746623, 6746863, 6747327, 6748095, 6748367, 6748399,
      6748863, 6749295, 6749663, 6749727, 6750367, 6750431, 6750655, 6750879, 6750911, 6751135, 6751231, 6751647,
      6751903, 6752319, 6752367, 6752671, 6753279, 6753487, 6753823, 6753983, 6753999, 6754047, 6754351, 6754415,
      6754719, 6755055, 6755071, 6755375, 6755999, 6756207, 6756287, 6756319, 6756591, 6756607, 6757055, 6757071,
      6757119, 6757359, 6758559, 6759839, 6760511, 6760607, 6760687, 6760911, 6760927, 6761167, 6761679, 6761727,
      6762111, 6763391, 6763567, 6763647, 6763935, 6764399, 6765983, 6766463, 6766751, 6767007, 6768751, 6769119,
      6769135, 6769471, 6769647, 6770543, 6770847, 6771103, 6771583, 6771743, 6772271, 6773183, 6774319, 6774655,
      6774783, 6775535, 6775551, 6775615, 6776319, 6777471, 6777583, 6777727, 6777839, 6778783, 6779391, 6779775,
      6780447, 6780543, 6780959, 6782143, 6782591, 6782847, 6783487, 6783535, 6783743, 6784383, 6784511, 6784767,
      6784895, 6785647, 6785663, 6786495, 6786767, 6787967, 6788639, 6788767, 6789087, 6789599, 6789871, 6789887,
      6790271, 6790335, 6790383, 6790399, 6791935, 6792575, 6792703, 6792911, 6792959, 6793071, 6793455, 6794271,
      6794559, 6794863, 6794911, 6795775, 6796223, 6797055, 6797279, 6797343, 6797807, 6797935, 6798063, 6798399,
      6798447, 6798527, 6798575, 6799231, 6799295, 6799583, 6799599, 6800831, 6800847, 6800895, 6802031, 6802287,
      6802751, 6803103, 6803135, 6803487, 6803935, 6803951, 6804415, 6804607, 6804943, 6805119, 6805439, 6805503,
      6805551, 6805711, 6805999, 6806639, 6806655, 6806719, 6806767, 6807791, 6808991, 6809039, 6809807, 6810063,
      6811295, 6811327, 6811391, 6811951, 6812127, 6812159, 6812863, 6813183, 6813375, 6813631, 6813823, 6813951,
      6814527, 6814847, 6814879, 6814959, 6814975, 6815983, 6816415, 6817183, 6817231, 6817695, 6817999, 6818255,
      6818623, 6818687, 6819055, 6819263, 6819311, 6819567, 6819615, 6820047, 6820991, 6821247, 6821279, 6821535,
      6822015, 6822335, 6822687, 6823071, 6823327, 6823359, 6823871, 6824255, 6824351, 6824495, 6825087, 6825599,
      6825887, 6826223, 6826623, 6826655, 6827455, 6827727, 6827759, 6828591, 6828703, 6829503, 6829823, 6830207,
      6830879, 6830975, 6831647, 6831807, 6832447, 6832543, 6833279, 6833631, 6833711, 6833791, 6833871, 6834815,
      6834847, 6835199, 6835311, 6835967, 6836447, 6837119, 6837695, 6837807, 6837967, 6838431, 6838719, 6839167,
      6839839, 6839855, 6839999, 6840063, 6840431, 6840767, 6840831, 6841151, 6841311, 6841823, 6842623, 6843135,
      6844111, 6844575, 6844639, 6845407, 6845471, 6845663, 6845983, 6846495, 6846575, 6847791, 6848207, 6848543,
      6848959, 6849007, 6850047, 6851183, 6851519, 6851999, 6852031, 6852079, 6852143, 6852767, 6853567, 6853599,
      6853855, 6854703, 6855215, 6855423, 6855551, 6855871, 6855983, 6856191, 6856863, 6857199, 6857471, 6858239,
      6858607, 6859423, 6859455, 6859471, 6859503, 6860095, 6860271, 6860735, 6860831, 6862591, 6862895, 6863359,
      6863471, 6863487, 6863599, 6864111, 6864127, 6864191, 6864367, 6865407, 6865647, 6866175, 6866383, 6866415,
      6867663, 6868767, 6868847, 6868895, 6869471, 6870207, 6870271, 6870479, 6870895, 6871103, 6871535, 6871679,
      6872303, 6873199, 6873567, 6874575, 6875839, 6876399, 6876671, 6876959, 6877039, 6877087, 6878175, 6878207,
      6879359, 6879455, 6879615, 6879711, 6879871, 6880639, 6880959, 6881343, 6881391, 6881727, 6882207, 6883231,
      6883327, 6883391, 6884031, 6884159, 6884607, 6884847, 6884863, 6884895, 6885375, 6885487, 6886399, 6886527,
      6887551, 6887583, 6887647, 6888223, 6889535, 6889583, 6889631, 6890735, 6891135, 6891423, 6891583, 6891647,
      6892239, 6892319, 6892351, 6892415, 6892671, 6892799, 6893503, 6894191, 6894239, 6894335, 6894591, 6894623,
      6894703, 6894751, 6895727, 6895743, 6895839, 6895871, 6895999, 6896943, 6897087, 6897343, 6897823, 6898223,
      6899823, 6900159, 6900943, 6901615, 6901695, 6901983, 6902015, 6902431, 6902815, 6902831, 6902943, 6903343,
      6903743, 6903919, 6904127, 6904799, 6905135, 6905247, 6905279, 6905471, 6905535, 6905967, 6906015, 6906415,
      6906495, 6906607, 6907599, 6908655, 6909855, 6910175, 6910399, 6911519, 6911679, 6912319, 6912511, 6913343,
      6913535, 6913743, 6914543, 6914559, 6914687, 6914815, 6915055, 6915487, 6915711, 6915743, 6915791, 6916991,
      6917679, 6918863, 6919711, 6920399, 6920431, 6920943, 6920959, 6921087, 6921183, 6921855, 6922367, 6922399,
      6922719, 6922879, 6923247, 6923295, 6923935, 6924015, 6924735, 6925183, 6925631, 6925871, 6926527, 6927103,
      6928623, 6928863, 6929135, 6929567, 6930303, 6930559, 6931327, 6931439, 6932207, 6932975, 6933439, 6933807,
      6933823, 6934143, 6934767, 6935007, 6935023, 6935039, 6935247, 6935295, 6935423, 6935679, 6936191, 6936431,
      6936511, 6936783, 6936831, 6938079, 6938095, 6938527, 6938943, 6939519, 6940399, 6941167, 6941471, 6941503,
      6941631, 6941999, 6942207, 6942767, 6943199, 6943231, 6943871, 6944623, 6944703, 6944767, 6944975, 6944991,
      6945023, 6945215, 6945407, 6945919, 6946207, 6946239, 6946271, 6947039, 6947775, 6948255, 6948927, 6949823,
      6950079, 6950191, 6950959, 6951119, 6951983, 6952319, 6952351, 6952383, 6952607, 6952895, 6953183, 6953215,
      6953407, 6953583, 6953759, 6954175, 6954399, 6954431, 6954463, 6954943, 6955231, 6955567, 6956447, 6956543,
      6956799, 6957295, 6958015, 6958271, 6958335, 6959151, 6959407, 6959727, 6960175, 6960287, 6961375, 6961535,
      6961951, 6962591, 6962895, 6964607, 6964687, 6964943, 6964991, 6965119, 6966255, 6967039, 6967455, 6967967,
      6968191, 6968575, 6969279, 6969663, 6970607, 6970623, 6970879, 6971615, 6972543, 6972799, 6973311, 6973567,
      6973695, 6974447, 6974495, 6976031, 6976767, 6977535, 6978367, 6978623, 6978671, 6980335, 6980575, 6981023,
      6981503, 6981759, 6982511, 6982639, 6982687, 6983071, 6983103, 6983407, 6983711, 6984575, 6984703, 6984943,
      6985263, 6985727, 6986239, 6986559, 6986623, 6986719, 6986815, 6986863, 6986943, 6987247, 6987263, 6987391,
      6987583, 6988415, 6988527, 6989311, 6989359, 6989551, 6989695, 6990463, 6990831, 6990879, 6991295, 6991903,
      6992431, 6992511, 6993087, 6993199, 6993359, 6993663, 6993951, 6994079, 6994399, 6994559, 6994639, 6995103,
      6995439, 6995583, 6995775, 6995839, 6996095, 6996671, 6996735, 6996975, 6997455, 6997471, 6997487, 6997503,
      6997743, 6998639, 6999071, 7000095, 7000623, 7000831, 7000959, 7001023, 7001279, 7001343, 7001599, 7001759,
      7001807, 7002175, 7002591, 7002735, 7002879, 7003295, 7003327, 7003375, 7003615, 7003679, 7004479, 7004863,
      7005647, 7006207, 7006447, 7007167, 7007471, 7007743, 7007983, 7008303, 7008367, 7008767, 7009215, 7009471,
      7009503, 7009583, 7009999, 7010687, 7010751, 7011567, 7011583, 7011807, 7011871, 7012031, 7012399, 7012671,
      7013023, 7013615, 7013839, 7014399, 7015103, 7015423, 7015551, 7015679, 7015727, 7015919, 7015935, 7016495,
      7016559, 7016607, 7016751, 7017471, 7018143, 7018879, 7019711, 7020191, 7021055, 7021375, 7021807, 7022047,
      7022079, 7022831, 7023263, 7024111, 7024287, 7024831, 7024879, 7025263, 7025311, 7025599, 7026079, 7026223,
      7026815, 7028383, 7028799, 7029567, 7029727, 7030223, 7030319, 7030687, 7031455, 7032255, 7033023, 7033071,
      7033503, 7033535, 7034239, 7034271, 7034303, 7035327, 7035439, 7035599, 7035631, 7036031, 7036143, 7036463,
      7036543, 7036927, 7037343, 7037375, 7037679, 7037695, 7037759, 7038335, 7038847, 7039983, 7041471, 7042015,
      7042607, 7042815, 7043071, 7043567, 7043583, 7043631, 7043839, 7043903, 7044207, 7044735, 7044847, 7045567,
      7045887, 7046783, 7047039, 7048223, 7048303, 7048639, 7048751, 7049439, 7049919, 7050207, 7050239, 7050687,
      7051743, 7051775, 7051823, 7051983, 7052095, 7052255, 7052351, 7052991, 7053007, 7053439, 7053727, 7054079,
      7054319, 7054895, 7055215, 7055807, 7056079, 7056415, 7056543, 7056831, 7056943, 7057151, 7057599, 7057967,
      7058175, 7058735, 7058911, 7059135, 7059199, 7059615, 7059951, 7060223, 7060783, 7061151, 7061199, 7061247,
      7061631, 7062015, 7062463, 7062687, 7064271, 7065071, 7065215, 7065455, 7065503, 7065839, 7065919, 7066159,
      7066319, 7066367, 7067343, 7067503, 7068143, 7068271, 7068831, 7069599, 7071039, 7071807, 7072063, 7072895,
      7073071, 7073647, 7073695, 7074095, 7074431, 7074847, 7075231, 7075327, 7075535, 7075695, 7076047, 7076463,
      7077615, 7078207, 7078815, 7079231, 7079583, 7079839, 7081087, 7081199, 7081455, 7082191, 7082239, 7082287,
      7082623, 7083039, 7083391, 7083423, 7084271, 7085807, 7086719, 7086911, 7087039, 7087423, 7087583, 7087855,
      7088031, 7088191, 7088239, 7088959, 7089391, 7089647, 7089823, 7090591, 7090847, 7091647, 7091679, 7092447,
      7092927, 7093247, 7093951, 7093967, 7094511, 7095103, 7095167, 7095231, 7095679, 7095791, 7096383, 7096431,
      7097151, 7097455, 7098591, 7099167, 7099871, 7099951, 7100351, 7100975, 7101375, 7101567, 7101919, 7102143,
      7102207, 7102687, 7103023, 7103295, 7103455, 7103743, 7103871, 7104159, 7105471, 7106607, 7106783, 7107103,
      7107263, 7107359, 7108127, 7108143, 7108607, 7108671, 7108847, 7109167, 7109311, 7109567, 7109695, 7109743,
      7110351, 7110639, 7111215, 7111679, 7111711, 7111839, 7112095, 7112239, 7112399, 7113407, 7113535, 7113919,
      7113935, 7114287, 7115167, 7115455, 7115551, 7115903, 7116319, 7116415, 7116479, 7116799, 7117359, 7117519,
      7117551, 7117567, 7117887, 7117935, 7118879, 7119487, 7119551, 7119871, 7120287, 7120591, 7120623, 7120639,
      7121055, 7121215, 7122239, 7122639, 7122687, 7123055, 7123359, 7123839, 7124095, 7124431, 7124479, 7124511,
      7124607, 7124639, 7125615, 7125631, 7125743, 7125759, 7126175, 7126463, 7127599, 7128815, 7129151, 7129327,
      7129503, 7129983, 7130351, 7130367, 7130431, 7131615, 7131887, 7132031, 7132623, 7132671, 7132799, 7132831,
      7133039, 7133823, 7133935, 7134191, 7134367, 7134687, 7135167, 7135551, 7136495, 7136895, 7136975, 7137007,
      7137343, 7137519, 7137695, 7138239, 7138287, 7138543, 7138623, 7138767, 7139055, 7139375, 7139807, 7139999,
      7140991, 7142015, 7142127, 7142383, 7142591, 7142879, 7143359, 7143471, 7143743, 7144095, 7144703, 7145215,
      7145343, 7145535, 7145599, 7145951, 7146751, 7146815, 7147567, 7147999, 7148575, 7149103, 7150367, 7150783,
      7151071, 7151423, 7151551, 7152255, 7152607, 7152639, 7152959, 7153119, 7153151, 7153391, 7153727, 7153775,
      7153791, 7153871, 7153919, 7154623, 7154687, 7154719, 7154943, 7155759, 7156191, 7156671, 7157295, 7157791,
      7158463, 7158559, 7159743, 7160799, 7161087, 7161247, 7161295, 7161343, 7162111, 7162479, 7162735, 7163087,
      7163295, 7163327, 7165183, 7165695, 7165887, 7165983, 7166159, 7166399, 7166671, 7166719, 7166751, 7167215,
      7167455, 7167519, 7167535, 7169055, 7169471, 7169695, 7170255, 7170303, 7170511, 7170671, 7170719, 7170751,
      7170927, 7171007, 7171055, 7171487, 7171695, 7172031, 7172143, 7172543, 7173119, 7173343, 7173375, 7173663,
      7173823, 7173887, 7174863, 7174911, 7174943, 7175039, 7175407, 7177199, 7177631, 7177775, 7178111, 7179071,
      7179679, 7179887, 7180447, 7180783, 7180799, 7181087, 7181439, 7181535, 7181855, 7182015, 7182207, 7182495,
      7183231, 7184799, 7184831, 7185087, 7185135, 7185391, 7185439, 7185535, 7185823, 7185967, 7186287, 7186303,
      7186911, 7187439, 7187455, 7187487, 7188591, 7188975, 7189471, 7190143, 7190175, 7191279, 7191359, 7191583,
      7191679, 7191711, 7192095, 7192447, 7193023, 7193327, 7193583, 7194159, 7194623, 7194863, 7195647, 7195679,
      7195951, 7195967, 7196143, 7196783, 7197183, 7197567, 7198335, 7198591, 7199199, 7199215, 7200671, 7201087,
      7201215, 7202303, 7202431, 7203535, 7203583, 7203823, 7204143, 7204287, 7204351, 7205343, 7205375, 7205423,
      7205487, 7205919, 7206191, 7207391, 7207967, 7208655, 7208895, 7208943, 7208991, 7209711, 7210303, 7210367,
      7210879, 7211775, 7212335, 7212543, 7212911, 7212959, 7213679, 7213727, 7214111, 7214751, 7214799, 7216127,
      7216319, 7216367, 7216639, 7216767, 7216799, 7217087, 7217135, 7217183, 7217647, 7218415, 7218687, 7219407,
      7219439, 7219455, 7219967, 7220255, 7220735, 7221151, 7221439, 7221487, 7221871, 7221951, 7223327, 7223775,
      7224095, 7224319, 7224991, 7225023, 7225583, 7226623, 7226831, 7226879, 7227647, 7228015, 7228831, 7228927,
      7228959, 7229119, 7229343, 7229631, 7229679, 7230111, 7231231, 7231519, 7231695, 7231743, 7232751, 7232767,
      7234031, 7234367, 7234687, 7234799, 7235119, 7235231, 7235839, 7236031, 7236207, 7236463, 7236767, 7237023,
      7237071, 7237103, 7237167, 7238175, 7238303, 7238431, 7239119, 7239919, 7240511, 7240575, 7240831, 7240863,
      7240943, 7241087, 7241119, 7241423, 7241711, 7241791, 7241887, 7242399, 7242911, 7243247, 7243839, 7244223,
      7244607, 7245215, 7245247, 7245263, 7245567, 7246143, 7246463, 7246575, 7246591, 7246975, 7247839, 7247935,
      7248431, 7248703, 7248863, 7249279, 7249343, 7249615, 7249951, 7250031, 7250047, 7250239, 7251503, 7252287,
      7252415, 7253439, 7253551, 7253711, 7254575, 7254655, 7254719, 7254783, 7254911, 7255039, 7255151, 7255167,
      7255455, 7255807, 7255919, 7256175, 7256511, 7257471, 7257535, 7257807, 7258239, 7258671, 7259007, 7259695,
      7260607, 7260639, 7260863, 7261055, 7261183, 7261727, 7261743, 7261951, 7262319, 7262415, 7262463, 7262767,
      7262927, 7262975, 7263343, 7263391, 7263951, 7264127, 7264223, 7265215, 7266351, 7266431, 7266463, 7266751,
      7267199, 7268047, 7269535, 7269839, 7269919, 7270655, 7271023, 7271071, 7271151, 7271535, 7271967, 7272143,
      7272303, 7272767, 7273071, 7273503, 7273663, 7274031, 7274191, 7274239, 7274543, 7274655, 7275759, 7275775,
      7276287, 7276607, 7276703, 7277039, 7277759, 7278063, 7278079, 7278623, 7278911, 7279215, 7279263, 7279343,
      7279775, 7280495, 7281263, 7282175, 7282303, 7283199, 7283327, 7283967, 7284463, 7284799, 7285215, 7285487,
      7285503, 7285951, 7286015, 7286255, 7287087, 7287407, 7287455, 7287999, 7289151, 7289311, 7289583, 7290175,
      7290943, 7291103, 7291375, 7292287, 7292319, 7292783, 7292991, 7293343, 7293407, 7293423, 7293679, 7293807,
      7293887, 7294271, 7294511, 7294751, 7294879, 7295391, 7295647, 7295679, 7296639, 7297023, 7297087, 7297519,
      7297647, 7298031, 7298367, 7298527, 7298719, 7299295, 7299551, 7299567, 7300031, 7300479, 7300543, 7300591,
      7301791, 7301823, 7301999, 7302079, 7302703, 7303215, 7303471, 7303647, 7303663, 7304655, 7304735, 7305215,
      7305327, 7305919, 7306303, 7306351, 7306367, 7307743, 7308287, 7308671, 7309375, 7309439, 7309759, 7310575,
      7310895, 7310975, 7312063, 7312431, 7312639, 7312847, 7312927, 7312943, 7313263, 7313279, 7313407, 7313663,
      7314495, 7314543, 7314559, 7314591, 7315263, 7315391, 7315583, 7315903, 7316159, 7316479, 7316863, 7317663,
      7317951, 7318303, 7318527, 7319087, 7319279, 7319663, 7320543, 7320607, 7321119, 7321455, 7321471, 7321807,
      7321855, 7322047, 7322351, 7322399, 7322655, 7322687, 7322735, 7323007, 7323039, 7323167, 7323455, 7323519,
      7323775, 7323967, 7325119, 7325311, 7326495, 7326703, 7326719, 7327039, 7327423, 7327471, 7327487, 7327855,
      7327951, 7328159, 7328511, 7329407, 7329647, 7329759, 7330559, 7330847, 7330927, 7330975, 7331119, 7331231,
      7332351, 7332479, 7332607, 7332831, 7333183, 7333279, 7333343, 7333375, 7334015, 7334655, 7334895, 7335535,
      7335615, 7335663, 7335679, 7336191, 7336415, 7336447, 7337071, 7337119, 7337503, 7337599, 7337839, 7338735,
      7339167, 7339519, 7339647, 7340351, 7340783, 7341023, 7341375, 7341535, 7341695, 7341951, 7342239, 7342575,
      7343423, 7343855, 7344031, 7345087, 7345311, 7345823, 7346495, 7346895, 7347439, 7347839, 7348159, 7348543,
      7348863, 7349567, 7349727, 7349999, 7350143, 7350511, 7350735, 7350911, 7351327, 7351967, 7352767, 7352799,
      7353279, 7353583, 7354687, 7354847, 7354863, 7355007, 7355087, 7355119, 7355167, 7355647, 7356143, 7356351,
      7356639, 7356655, 7357919, 7357935, 7359103, 7359519, 7359807, 7360191, 7360447, 7361311, 7361583, 7362175,
      7362495, 7362623, 7363183, 7363711, 7364063, 7364255, 7366015, 7366127, 7366863, 7366911, 7367615, 7368751,
      7368895, 7368943, 7369183, 7369199, 7369503, 7369599, 7370031, 7370783, 7370815, 7370879, 7370959, 7371551,
      7371839, 7371935, 7372159, 7372223, 7372447, 7374239, 7374335, 7375471, 7375551, 7376127, 7376287, 7376319,
      7376383, 7376591, 7376639, 7377135, 7377695, 7378223, 7378335, 7378911, 7378943, 7378991, 7380031, 7380079,
      7380127, 7380639, 7380895, 7380927, 7381039, 7381311, 7381407, 7381695, 7382431, 7383711, 7383743, 7383935,
      7384783, 7384831, 7385199, 7385327, 7385759, 7385983, 7386527, 7386815, 7386879, 7387103, 7387183, 7387935,
      7388319, 7388351, 7388399, 7389503, 7389855, 7390207, 7391103, 7391871, 7393007, 7393055, 7393487, 7393535,
      7394175, 7394415, 7394751, 7396511, 7397695, 7399551, 7399583, 7400431, 7400479, 7400607, 7401199, 7401247,
      7401727, 7401887, 7402463, 7402527, 7403199, 7403647, 7404543, 7404735, 7405311, 7405551, 7405599, 7405887,
      7406015, 7406063, 7406079, 7406559, 7407071, 7407231, 7407487, 7409135, 7409151, 7409199, 7409695, 7409983,
      7410303, 7410623, 7410719, 7411759, 7411839, 7412431, 7412927, 7412991, 7413231, 7413295, 7413743, 7413791,
      7413887, 7414527, 7415263, 7415295, 7415423, 7415455, 7415679, 7416255, 7416527, 7416863, 7418303, 7418399,
      7418479, 7418527, 7418911, 7419071, 7419935, 7420143, 7420543, 7421183, 7421231, 7422719, 7423135, 7423439,
      7423487, 7423647, 7424623, 7425055, 7425535, 7425823, 7425903, 7426047, 7426719, 7426815, 7427103, 7427951,
      7428127, 7428335, 7428607, 7428719, 7429055, 7429359, 7429423, 7430015, 7430255, 7430847, 7431103, 7431327,
      7431839, 7432047, 7432511, 7432815, 7432863, 7432895, 7433023, 7433455, 7433679, 7434143, 7434175, 7434351,
      7434543, 7434751, 7434879, 7434911, 7435263, 7435567, 7435727, 7436399, 7436495, 7436511, 7436527, 7437247,
      7437551, 7438831, 7439263, 7439919, 7440031, 7440287, 7440623, 7440703, 7440895, 7441215, 7441647, 7441663,
      7441871, 7441919, 7441967, 7443583, 7443759, 7443919, 7444127, 7444639, 7444687, 7444719, 7444927, 7444975,
      7446175, 7446431, 7446575, 7446655, 7446687, 7446975, 7447087, 7447199, 7447455, 7448111, 7449023, 7449327,
      7450159, 7450863, 7451295, 7451615, 7451775, 7451807, 7454015, 7454143, 7454767, 7454847, 7455167, 7455279,
      7455359, 7455647, 7455743, 7455999, 7456303, 7456383, 7456463, 7456511, 7456767, 7456879, 7457183, 7457215,
      7457775, 7457919, 7458351, 7459039, 7459231, 7459583, 7459967, 7460223, 7460719, 7461183, 7461311, 7461871,
      7462191, 7462447, 7462591, 7463023, 7463039, 7463359, 7463391, 7463423, 7463551, 7463903, 7463935, 7464191,
      7464319, 7464575, 7464655, 7464703, 7465087, 7465119, 7465375, 7465679, 7465727, 7468159, 7468415, 7468575,
      7468911, 7469279, 7469759, 7470063, 7470143, 7470527, 7470591, 7471615, 7472095, 7472111, 7472127, 7472895,
      7473263, 7473311, 7473919, 7474287, 7474335, 7474623, 7474735, 7475055, 7475103, 7476255, 7476991, 7477103,
      7477247, 7477471, 7477951, 7477967, 7477999, 7478383, 7479423, 7479455, 7479791, 7480351, 7481087, 7481199,
      7481503, 7481791, 7482111, 7482143, 7482479, 7482527, 7482687, 7483295, 7483327, 7483711, 7483839, 7483935,
      7484143, 7484575, 7484655, 7485695, 7485935, 7486159, 7486191, 7486623, 7488671, 7489183, 7489439, 7490031,
      7490415, 7490863, 7490879, 7491279, 7491487, 7491519, 7491583, 7491903, 7492063, 7492095, 7492351, 7492655,
      7493247, 7493487, 7493567, 7493839, 7493871, 7493887, 7493951, 7495071, 7495167, 7495999, 7496175, 7497087,
      7497375, 7498047, 7498207, 7498559, 7498607, 7498879, 7499375, 7499503, 7500015, 7500255, 7500271, 7500415,
      7501215, 7501263, 7501439, 7501471, 7502063, 7502911, 7503231, 7503263, 7503391, 7503519, 7503551, 7504543,
      7505311, 7505919, 7506159, 7506431, 7506799, 7506815, 7506943, 7507567, 7508079, 7508191, 7509231, 7510015,
      7510815, 7511103, 7511151, 7511167, 7511423, 7511487, 7511535, 7511583, 7511967, 7511999, 7512623, 7512735,
      7513471, 7513567, 7515007, 7515135, 7517295, 7517311, 7517407, 7519007, 7519295, 7519359, 7519391, 7519615,
      7519727, 7519775, 7519935, 7520191, 7520303, 7520895, 7520959, 7521183, 7521535, 7521727, 7521999, 7522175,
      7522463, 7523327, 7524031, 7524463, 7525247, 7525487, 7525535, 7525631, 7526847, 7527535, 7527583, 7527967,
      7527983, 7528767, 7529151, 7529199, 7529855, 7530239, 7530607, 7530703, 7530959, 7531551, 7531775, 7532191,
      7532223, 7532271, 7532655, 7533679, 7533791, 7534111, 7534271, 7534911] : List ℕ))
    (hc10 : n % 8388608 ∉ ([7534975, 7535039, 7535295, 7535679, 7535743, 7535775, 7536175, 7536879, 7536959, 7537391, 7537663, 7537695,
      7538431, 7538799, 7538847, 7538895, 7539151, 7539647, 7539919, 7540255, 7540463, 7540767, 7540895, 7541151,
      7541919, 7542399, 7542527, 7542783, 7543167, 7543263, 7543295, 7543487, 7543679, 7543919, 7543999, 7544303,
      7544319, 7544447, 7544559, 7544991, 7545151, 7545471, 7546335, 7546367, 7546415, 7546607, 7546735, 7547039,
      7547519, 7548111, 7549471, 7550143, 7550431, 7550463, 7551295, 7551455, 7551727, 7552159, 7553007, 7553055,
      7554207, 7554511, 7554527, 7554927, 7555711, 7555951, 7556031, 7556335, 7556415, 7556815, 7556863, 7558783,
      7559663, 7560063, 7560431, 7560671, 7560831, 7561151, 7561247, 7561535, 7561919, 7562399, 7563135, 7563583,
      7564143, 7564223, 7564799, 7565007, 7565039, 7565359, 7565423, 7565791, 7565807, 7565951, 7566815, 7566975,
      7567743, 7567855, 7567871, 7569279, 7569439, 7570927, 7571775, 7572463, 7572511, 7572607, 7572991, 7573615,
      7573711, 7574527, 7574559, 7574783, 7575599, 7575615, 7575999, 7576063, 7577119, 7577535, 7577647, 7578303,
      7578431, 7578527, 7578591, 7578863, 7579103, 7579183, 7580351, 7580927, 7581135, 7581807, 7581887, 7581903,
      7582207, 7582943, 7583023, 7583135, 7583167, 7583791, 7583903, 7584191, 7584543, 7585311, 7585439, 7585471,
      7585727, 7585839, 7586559, 7587071, 7587311, 7588543, 7588847, 7588863, 7589663, 7589999, 7590095, 7590127,
      7590143, 7590591, 7591871, 7591999, 7592495, 7594095, 7594735, 7594751, 7595007, 7595263, 7595679, 7596239,
      7597039, 7597183, 7597215, 7597855, 7598335, 7599519, 7600367, 7600959, 7601279, 7601791, 7602415, 7603071,
      7603183, 7603615, 7603647, 7604095, 7604431, 7604687, 7604927, 7605375, 7606527, 7606591, 7607295, 7607327,
      7608799, 7609311, 7610495, 7610527, 7611199, 7611423, 7611519, 7611951, 7612287, 7612863, 7613167, 7613471,
      7613759, 7613887, 7614959, 7615023, 7615215, 7615359, 7615487, 7615615, 7616623, 7617007, 7617135, 7617407,
      7617503, 7617839, 7617855, 7618255, 7618287, 7618431, 7619391, 7619455, 7619711, 7620511, 7621055, 7621359,
      7621663, 7621823, 7621935, 7622399, 7623135, 7623167, 7623375, 7623423, 7623711, 7624063, 7624143, 7624399,
      7624815, 7625263, 7625327, 7625599, 7625695, 7626031, 7626047, 7626399, 7627231, 7628095, 7628447, 7628863,
      7629039, 7629279, 7629439, 7629695, 7630543, 7631039, 7631087, 7631151, 7631567, 7632175, 7632351, 7632543,
      7633135, 7633455, 7634111, 7634591, 7634623, 7634975, 7635423, 7636607, 7636639, 7636735, 7636991, 7637503,
      7638127, 7638207, 7638255, 7638527, 7639247, 7639263, 7639279, 7639759, 7640095, 7640367, 7640479, 7640511,
      7640527, 7641295, 7641327, 7641887, 7642783, 7642815, 7643183, 7645295, 7645311, 7645423, 7645983, 7646367,
      7646463, 7646703, 7647439, 7647471, 7648383, 7648719, 7648767, 7649487, 7649535, 7650815, 7651071, 7652735,
      7653439, 7653503, 7653871, 7654175, 7654255, 7654639, 7654655, 7655631, 7655679, 7655743, 7655839, 7656223,
      7656895, 7656959, 7657535, 7658735, 7658911, 7659327, 7659743, 7660511, 7660927, 7661007, 7661215, 7661631,
      7661695, 7662015, 7662031, 7662063, 7663039, 7663263, 7663871, 7664031, 7664063, 7664175, 7664767, 7665407,
      7665871, 7665903, 7666687, 7666751, 7666799, 7666815, 7667439, 7667775, 7667823, 7667951, 7668607, 7668703,
      7668767, 7669503, 7669887, 7670223, 7671487, 7672255, 7672575, 7672879, 7673391, 7673471, 7673551, 7673855,
      7674111, 7674575, 7674751, 7674991, 7675631, 7675711, 7675967, 7676015, 7676031, 7676127, 7676543, 7676607,
      7676863, 7676895, 7676927, 7677679, 7677695, 7678063, 7678399, 7679615, 7679743, 7680111, 7680447, 7680895,
      7681023, 7681071, 7681151, 7681487, 7681503, 7681535, 7681583, 7681791, 7682159, 7682671, 7682687, 7682751,
      7682767, 7683487, 7683615, 7683967, 7684127, 7685055, 7685087, 7686591, 7686655, 7687023, 7687167, 7687359,
      7687663, 7687887, 7687935, 7688959, 7689679, 7689695, 7690959, 7691007, 7691231, 7691743, 7691775, 7692159,
      7692191, 7692223, 7692335, 7692447, 7693343, 7694975, 7695103, 7695215, 7695231, 7695295, 7695599, 7695871,
      7696079, 7696111, 7696431, 7696543, 7696895, 7697871, 7699151, 7699199, 7699647, 7700383, 7701407, 7702143,
      7702271, 7703039, 7703167, 7703407, 7703759, 7703807, 7704047, 7704303, 7704991, 7705071, 7705087, 7705295,
      7705839, 7706063, 7706271, 7708143, 7708575, 7709375, 7709599, 7710175, 7710959, 7710975, 7711359, 7712879,
      7713183, 7713263, 7713727, 7714351, 7714431, 7714463, 7716335, 7716383, 7717535, 7717567, 7717791, 7717887,
      7718367, 7718383, 7719023, 7719039, 7719151, 7719407, 7719791, 7719935, 7720351, 7720991, 7721071, 7721663,
      7723007, 7723055, 7723071, 7723759, 7724575, 7724863, 7725759, 7726079, 7726463, 7727231, 7727263, 7727599,
      7728111, 7728447, 7728671, 7729263, 7729599, 7729695, 7730111, 7730367, 7730399, 7730719, 7730879, 7731407,
      7731583, 7731903, 7731967, 7732095, 7732287, 7732607, 7733183, 7733407, 7733471, 7733919, 7734239, 7734255,
      7734271, 7734831, 7735167, 7735407, 7735455, 7735999, 7736767, 7737119, 7737343, 7737503, 7737791, 7737823,
      7737887, 7738367, 7738415, 7739327, 7739391, 7739647, 7739775, 7740095, 7740143, 7740383, 7740527, 7740975,
      7741663, 7741855, 7741887, 7742143, 7742495, 7742879, 7743647, 7743695, 7743743, 7744543, 7744831, 7745263,
      7745647, 7745983, 7746031, 7746079, 7746175, 7746559, 7747327, 7747695, 7748303, 7748335, 7749023, 7749151,
      7749791, 7750047, 7750399, 7750815, 7751935, 7752159, 7752703, 7753007, 7753023, 7753119, 7753423, 7753983,
      7754207, 7754239, 7754367, 7755391, 7755423, 7755519, 7755887, 7756223, 7756575, 7757359, 7757727, 7758239,
      7759007, 7759167, 7759327, 7759487, 7759727, 7760111, 7760191, 7760639, 7761311, 7761647, 7762079, 7762399,
      7762415, 7762543, 7762559, 7762639, 7762975, 7763583, 7763615, 7764463, 7764863, 7765295, 7765919, 7765999,
      7766063, 7767199, 7767279, 7767679, 7768303, 7768383, 7769583, 7769839, 7770015, 7770751, 7770783, 7771007,
      7771167, 7772655, 7772959, 7773119, 7773487, 7774111, 7774143, 7774239, 7774703, 7774847, 7774975, 7775359,
      7775711, 7775983, 7776111, 7776575, 7776895, 7780383, 7780863, 7781151, 7781183, 7781679, 7782335, 7782447,
      7783679, 7783903, 7783935, 7785071, 7785919, 7786527, 7786703, 7786751, 7787295, 7787455, 7787759, 7787903,
      7789039, 7789503, 7789759, 7790639, 7790703, 7791871, 7792031, 7792287, 7792847, 7793087, 7793599, 7794111,
      7794127, 7794223, 7794735, 7794943, 7795231, 7795247, 7795311, 7795359, 7795455, 7795647, 7795903, 7796095,
      7796175, 7796479, 7796671, 7796943, 7796975, 7797871, 7797999, 7798015, 7798143, 7798239, 7798479, 7799743,
      7800063, 7800271, 7800479, 7800735, 7801039, 7801247, 7801663, 7801967, 7802399, 7802575, 7802879, 7803135,
      7803423, 7803503, 7803551, 7803647, 7803951, 7804031, 7804623, 7804671, 7805167, 7805183, 7805823, 7805935,
      7807135, 7808255, 7808927, 7809695, 7810159, 7810175, 7810207, 7810559, 7810687, 7811615, 7812143, 7812207,
      7812223, 7812975, 7814559, 7814591, 7814847, 7815151, 7815199, 7815327, 7815727, 7816063, 7816351, 7816751,
      7817631, 7817887, 7818047, 7818223, 7818735, 7818799, 7819423, 7819487, 7819519, 7819583, 7819903, 7820159,
      7820447, 7821759, 7822207, 7822319, 7822895, 7823039, 7823391, 7823407, 7823775, 7823807, 7824543, 7824623,
      7824895, 7825103, 7825535, 7825727, 7826303, 7826927, 7826943, 7826991, 7827679, 7828095, 7828447, 7828943,
      7829535, 7829823, 7831247, 7831583, 7831599, 7831615, 7831999, 7832111, 7832191, 7832543, 7833343, 7833471,
      7833663, 7833759, 7833919, 7834047, 7834239, 7834815, 7835135, 7835263, 7836639, 7836703, 7837135, 7837551,
      7837567, 7838655, 7838911, 7838975, 7839791, 7839855, 7840511, 7841007, 7841279, 7841439, 7841487, 7841535,
      7841647, 7842511, 7842847, 7843279, 7843439, 7843487, 7844543, 7845327, 7845375, 7845743, 7845759, 7845887,
      7846127, 7846607, 7846911, 7846943, 7847151, 7847215, 7847983, 7848159, 7848175, 7848447, 7848991, 7849423,
      7850703, 7850863, 7850943, 7851263, 7851551, 7851679, 7851887, 7851935, 7852063, 7852735, 7853567, 7854015,
      7854079, 7854127, 7855135, 7855231, 7855599, 7856287, 7856367, 7857407, 7857823, 7858303, 7858639, 7859455,
      7859743, 7859823, 7859871, 7860079, 7860127, 7860719, 7860975, 7860991, 7861439, 7861711, 7861791, 7862207,
      7862399, 7862511, 7862911, 7863423, 7864479, 7864559, 7864991, 7865279, 7865311, 7865759, 7866015, 7866271,
      7866431, 7866495, 7866527, 7866783, 7866831, 7866863, 7867599, 7868831, 7869167, 7869999, 7870335, 7870703,
      7871455, 7871471, 7871647, 7872319, 7872639, 7875007, 7875023, 7875039, 7875391, 7875791, 7875839, 7876303,
      7876335, 7877055, 7877759, 7878191, 7878783, 7879039, 7879103, 7879375, 7879407, 7879647, 7879711, 7880223,
      7880383, 7880927, 7881023, 7881119, 7881695, 7882495, 7883199, 7883231, 7883583, 7883759, 7883775, 7884095,
      7884479, 7884543, 7884959, 7885023, 7885519, 7885567, 7885695, 7886463, 7887295, 7887615, 7887839, 7888415,
      7888431, 7889455, 7889727, 7889951, 7890239, 7890399, 7891071, 7891839, 7892687, 7893151, 7893471, 7893487,
      7893711, 7893887, 7894239, 7895759, 7895807, 7896223, 7896367, 7896959, 7897647, 7897839, 7898079, 7898495,
      7898831, 7898879, 7899295, 7899647, 7900879, 7900927, 7901343, 7901679, 7901695, 7901903, 7902143, 7902431,
      7903199, 7904415, 7904447, 7904895, 7905183, 7905215, 7905599, 7905775, 7906047, 7906815, 7907023, 7907071,
      7907183, 7908975, 7909023, 7909311, 7909871, 7909887, 7911391, 7911423, 7911903, 7911935, 7912143, 7912223,
      7912559, 7912639, 7912703, 7912959, 7913343, 7913711, 7913791, 7914223, 7914479, 7914655, 7914879, 7914911,
      7914959, 7914991, 7916015, 7916159, 7916399, 7917215, 7917295, 7918367, 7919679, 7920111, 7920767, 7920879,
      7921311, 7921887, 7921903, 7923071, 7923103, 7923151, 7923439, 7924031, 7924175, 7924207, 7924415, 7925407,
      7925999, 7926255, 7926271, 7926399, 7926783, 7928031, 7928287, 7928895, 7928943, 7929375, 7930095, 7931359,
      7931807, 7931967, 7932367, 7932607, 7932735, 7932927, 7933231, 7933631, 7933647, 7934911, 7934975, 7935103,
      7935647, 7935967, 7935999, 7936047, 7936159, 7937135, 7937279, 7937503, 7938095, 7938271, 7939199, 7939999,
      7940095, 7940335, 7941055, 7941247, 7941375, 7941839, 7941887, 7942191, 7942303, 7942687, 7943039, 7943167,
      7943279, 7943583, 7944303, 7944319, 7944415, 7945471, 7945759, 7945919, 7947391, 7947423, 7949311, 7950031,
      7950111, 7950559, 7950591, 7951519, 7951615, 7951807, 7951919, 7952495, 7953951, 7954111, 7954431, 7955615,
      7955711, 7955967, 7956799, 7957119, 7957231, 7958223, 7958255, 7958687, 7958751, 7959167, 7959231, 7959775,
      7959807, 7960095, 7960607, 7960687, 7960895, 7961407, 7961791, 7961919, 7962319, 7963135, 7963263, 7963807,
      7964159, 7964287, 7964991, 7965295, 7965311, 7966143, 7966207, 7966447, 7966879, 7967359, 7967967, 7969535,
      7969599, 7970031, 7970863, 7971295, 7971567, 7972319, 7972511, 7972735, 7973183, 7973503, 7973535, 7973615,
      7973871, 7974207, 7974335, 7975471, 7975583, 7975871, 7976703, 7977199, 7977711, 7978223, 7978303, 7978879,
      7979055, 7979759, 7979903, 7980015, 7980191, 7980511, 7980671, 7980783, 7982015, 7982111, 7983583, 7983663,
      7983855, 7984847, 7985199, 7985359, 7985407, 7985631, 7985775, 7986111, 7986479, 7986655, 7987247, 7987679,
      7987711, 7988095, 7988479, 7989567, 7989951, 7990047, 7990079, 7991599, 7991935, 7992255, 7992287, 7992623,
      7992831, 7993039, 7993471, 7993551, 7993599, 7993823, 7993983, 7994783, 7995455, 7995839, 7995903, 7996319,
      7996351, 7996975, 7997503, 7997919, 7997951, 7998655, 7998703, 7998767, 7998959, 7999023, 7999263, 7999535,
      7999791, 8000559, 8001663, 8001791, 8002159, 8002335, 8002975, 8003007, 8003231, 8003631, 8003647, 8003695,
      8003711, 8003999, 8004031, 8004143, 8004863, 8005871, 8006079, 8006351, 8006431, 8006847, 8006911, 8007151,
      8007615, 8007871, 8007919, 8007983, 8008351, 8008703, 8008735, 8008751, 8009151, 8009839, 8009951, 8009983,
      8010111, 8011167, 8011423, 8012191, 8012799, 8013471, 8013519, 8013567, 8013935, 8014239, 8015727, 8015807,
      8015871, 8016063, 8016111, 8016127, 8016639, 8016943, 8017455, 8017775, 8018031, 8018159, 8018927, 8019359,
      8019711, 8020127, 8020383, 8020959, 8021247, 8021631, 8021887, 8022143, 8022175, 8022479, 8022767, 8022783,
      8022847, 8023023, 8023967, 8024767, 8025119, 8025647, 8027439, 8027455, 8028655, 8029151, 8030335, 8030719,
      8031103, 8031263, 8031791, 8031871, 8032159, 8032287, 8032959, 8033311, 8033839, 8034175, 8035023, 8035055,
      8035071, 8035135, 8035199, 8035631, 8035839, 8035967, 8036047, 8036159, 8036831, 8036847, 8036911, 8036991,
      8038127, 8039295, 8039743, 8039871, 8040383, 8040479, 8041007, 8041663, 8041775, 8042239, 8042367, 8042975,
      8043215, 8043263, 8043551, 8043823, 8044239, 8044351, 8044415, 8045183, 8045439, 8045551, 8046287, 8046319,
      8048335, 8048671, 8049119, 8049391, 8049791, 8049855, 8050383, 8050543, 8050895, 8051455, 8051743, 8052191,
      8053631, 8054143, 8054431, 8054527, 8055247, 8055583, 8055743, 8055807, 8056319, 8056431, 8056479, 8056879,
      8057343, 8058047, 8058527, 8059103, 8059119, 8059135, 8059503, 8059967, 8060287, 8060351, 8060383, 8060447,
      8061167, 8061599, 8061887, 8062623, 8063215, 8063439, 8063455, 8063487, 8063807, 8063935, 8063999, 8064127,
      8064191, 8064303, 8064495, 8065023, 8065071, 8065135, 8066095, 8066175, 8066719, 8067007, 8067071, 8067295,
      8067311, 8067327, 8067695, 8067871, 8068207, 8068511, 8068591, 8070463, 8071295, 8071407, 8071631, 8072063,
      8072383, 8073519, 8073839, 8074287, 8074351, 8074367, 8074399, 8076447, 8076703, 8076735, 8077871, 8078143,
      8079423, 8080191, 8081103, 8082079, 8082591, 8082879, 8083391, 8083775, 8083903, 8084015, 8085039, 8085503,
      8085823, 8086143, 8086207, 8086255, 8086271, 8087247, 8087679, 8088015, 8088447, 8088559, 8089295, 8089327,
      8089711, 8090495, 8091327, 8091967, 8092031, 8092351, 8092479, 8093183, 8093311, 8093423, 8094255, 8094335,
      8094463, 8094687, 8094719, 8095135, 8095487, 8095615, 8095871, 8096751, 8097215, 8097327, 8097487, 8097823,
      8097903, 8098495, 8098591, 8098687, 8099375, 8099519, 8099583, 8099807, 8100287, 8100319, 8100399, 8100671,
      8100735, 8100831, 8101375, 8101407, 8101695, 8102655, 8102911, 8103327, 8103391, 8103631, 8103679, 8103791,
      8104095, 8104991, 8105407, 8106015, 8106543, 8107007, 8107199, 8107231, 8107551, 8107711, 8107775, 8107999,
      8108143, 8108527, 8108751, 8109215, 8109247, 8109887, 8110111, 8110207, 8110847, 8111039, 8111135, 8111263,
      8113007, 8113087, 8113871, 8114207, 8114735, 8114943, 8115071, 8115391, 8115455, 8115919, 8116079, 8116719,
      8116847, 8116991, 8117439, 8117743, 8118591, 8119023, 8120383, 8120639, 8121343, 8121855, 8123007, 8123583,
      8124031, 8124111, 8125167, 8127391, 8127951, 8128415, 8129855, 8130031, 8130767, 8130863, 8131199, 8131967,
      8131999, 8133087, 8133823, 8135919, 8135999, 8136191, 8136239, 8136607, 8136767, 8137375, 8138223, 8139167,
      8139231, 8139423, 8139775, 8140223, 8140831, 8140911, 8141183, 8141247, 8141503, 8142367, 8142527, 8142783,
      8143343, 8144127, 8144335, 8144383, 8144767, 8144799, 8145007, 8145519, 8145567, 8145903, 8145919, 8146031,
      8147103, 8147167, 8148351, 8149023, 8149103, 8149951, 8150015, 8150255, 8150271, 8150559, 8150655, 8150719,
      8150783, 8151871, 8152319, 8152447, 8152959, 8153295, 8153711, 8154143, 8155295, 8155359, 8155839, 8156127,
      8156383, 8156719, 8157183, 8157295, 8157695, 8157983, 8158143, 8158319, 8158447, 8158911, 8158927, 8159679,
      8159983, 8159999, 8160287, 8161279, 8162335, 8162415, 8162863, 8163487, 8163535, 8163551, 8164031, 8164127,
      8164319, 8164383, 8164399, 8164575, 8164799, 8164895, 8164991, 8165631, 8165887, 8165935, 8166095, 8166127,
      8166367, 8166463, 8167039, 8167103, 8168191, 8168863, 8169007, 8170191, 8170223, 8170655, 8171519, 8171711,
      8171727, 8172159, 8172287, 8172543, 8172847, 8173247, 8173679, 8174047, 8174063, 8174191, 8174207, 8174335,
      8174911, 8175007, 8175263, 8175359, 8176367, 8176799, 8177199, 8178079, 8178383, 8179007, 8179567, 8179951,
      8180031, 8180431, 8180463, 8180607, 8181199, 8181375, 8181407, 8181615, 8181631, 8182399, 8182767, 8182943,
      8183455, 8183743, 8184255, 8184287, 8185503, 8186175, 8186271, 8186751, 8187007, 8187119, 8187759, 8187807,
      8188143, 8188383, 8188543, 8189087, 8189343, 8190191, 8190431, 8190591, 8190959, 8191007, 8191727, 8191983,
      8192031, 8192319, 8192895, 8193263, 8193951, 8194111, 8194527, 8195199, 8195327, 8196735, 8197167, 8197503,
      8198399, 8198463, 8199359, 8199919, 8200127, 8200175, 8200223, 8200703, 8201023, 8201151, 8201535, 8201695,
      8201727, 8202143, 8202239, 8202303, 8202367, 8202495, 8203007, 8203039, 8203519, 8204223, 8205359, 8205439,
      8205727, 8205775, 8205791, 8205823, 8206367, 8206591, 8206959, 8207135, 8207775, 8208079, 8208879, 8209215,
      8209343, 8209791, 8209871, 8211567, 8211647, 8211663, 8211871, 8211903, 8211967, 8212383, 8212415, 8212703,
      8212735, 8213551, 8213951, 8213967, 8213983, 8214463, 8215087, 8215487, 8215967, 8216255, 8216799, 8217071,
      8217855, 8218879, 8219087, 8219247, 8219519, 8220111, 8220271, 8220895, 8221119, 8221343, 8221375, 8222239,
      8222719, 8223279, 8223615, 8223679, 8223855, 8223871, 8223983, 8224495, 8225775, 8226207, 8226559, 8227711,
      8228047, 8228255, 8228303, 8228463, 8229279, 8229663, 8229935, 8230431, 8230591, 8231167, 8233967, 8234015,
      8234399, 8235903, 8237055, 8237471, 8238559, 8238639, 8239743, 8239855, 8240255, 8240287, 8240511, 8240543,
      8241023, 8242047, 8242111, 8242159, 8242735, 8243263, 8243327, 8243615, 8243647, 8244079, 8244463, 8244527,
      8244543, 8244783, 8244991, 8245279, 8245759, 8245999, 8246143, 8246911, 8247263, 8247919, 8247935, 8248047,
      8248303, 8249151, 8249247, 8249471, 8249663, 8250239, 8251119, 8251455, 8251807, 8252031, 8252287, 8252719,
      8252735, 8253599, 8253743, 8253887, 8253919, 8253951, 8254575, 8254623, 8254655, 8254975, 8256127, 8256255,
      8256495, 8258463, 8258495, 8260063, 8260543, 8260799, 8260847, 8260863, 8260911, 8261119, 8261935, 8262079,
      8262111, 8262255, 8262687, 8262815, 8263327, 8263535, 8263999, 8264303, 8264895, 8265183, 8265663, 8266367,
      8266431, 8266495, 8266719, 8266751, 8266991, 8267263, 8267503, 8267887, 8268015, 8268735, 8268991, 8269871,
      8269935, 8270127, 8270239, 8270319, 8270527, 8270783, 8271903, 8272191, 8272575, 8272671, 8272895, 8273439,
      8274943, 8275199, 8275407, 8275439, 8275455, 8276079, 8276463, 8276591, 8276991, 8277199, 8277535, 8279295,
      8279599, 8279711, 8280095, 8280127, 8280575, 8280783, 8280863, 8281327, 8281343, 8281567, 8282015, 8282607,
      8283103, 8283263, 8283631, 8283807, 8284287, 8284319, 8284399, 8284415, 8284607, 8284623, 8284783, 8285119,
      8285743, 8285807, 8286255, 8286367, 8286751, 8287487, 8287791, 8288319, 8289087, 8289519, 8290207, 8291295,
      8291311, 8291359, 8291823, 8292255, 8292479, 8293055, 8293183, 8293359, 8293791, 8293823, 8293999, 8295151,
      8295551, 8295983, 8296063, 8296511, 8297167, 8297199, 8297215, 8297279, 8297599, 8298303, 8298623, 8298911,
      8299199, 8299263, 8299503, 8299551, 8299647, 8299903, 8300079, 8300991, 8301551, 8301887, 8302015, 8302127,
      8302703, 8303151, 8303231, 8303359, 8303615, 8304255, 8304383, 8304495, 8304751, 8305359, 8305407, 8305471,
      8305727, 8305791, 8306495, 8307455, 8307695, 8308159, 8308271, 8309439, 8309631, 8309887, 8310063, 8310207,
      8310463, 8311007, 8311263, 8311295, 8311343, 8311503, 8312527, 8312703, 8313599, 8313967, 8314559, 8314815,
      8315327, 8317935, 8318255, 8318399, 8318655, 8319135, 8319519, 8319535, 8320031, 8320111, 8320447, 8320671,
      8320719, 8320767, 8320879, 8322079, 8322207, 8322351, 8323007, 8323119, 8324335, 8324735, 8324991, 8325023,
      8325359, 8325615, 8326303, 8326447, 8326639, 8326655, 8326895, 8327711, 8328351, 8328911, 8330015, 8331583,
      8331775, 8332031, 8333183, 8333215, 8333519, 8333567, 8333951, 8334063, 8334079, 8334367, 8334831, 8334847,
      8335551, 8335679, 8335983, 8336031, 8337727, 8338751, 8339103, 8339519, 8339951, 8340863, 8340895, 8340959,
      8341407, 8341759, 8342143, 8342255, 8342559, 8342943, 8343023, 8343455, 8343743, 8343775, 8343791, 8343807,
      8344191, 8344223, 8344255, 8344959, 8345599, 8346111, 8346943, 8347103, 8347327, 8347695, 8347871, 8348127,
      8348143, 8348799, 8348911, 8350575, 8351135, 8351215, 8351679, 8351967, 8352767, 8353071, 8353471, 8353999,
      8354623, 8354687, 8354879, 8354943, 8355823, 8355887, 8355903, 8356319, 8356799, 8357359, 8357791, 8358719,
      8359023, 8359471, 8359935, 8360159, 8360639, 8361007, 8361087, 8361263, 8361407, 8361663, 8361727, 8361983,
      8362031, 8362047, 8362143, 8362239, 8362815, 8362879, 8362943, 8363119, 8363679, 8363711, 8364063, 8364143,
      8364159, 8366527, 8366783, 8366879, 8367263, 8367551, 8367663, 8367855, 8368367, 8368687, 8368831, 8369151,
      8369855, 8370223, 8370287, 8370383, 8370431, 8371199, 8371583, 8371615, 8371647, 8371919, 8371967, 8372255,
      8372351, 8372783, 8373407, 8374271, 8374975, 8375071, 8375295, 8375423, 8375839, 8376063, 8376095, 8376431,
      8376543, 8376639, 8376879, 8377087, 8378063, 8378223, 8378335, 8379807, 8380095, 8380575, 8381759, 8382159,
      8382575, 8382783, 8383471, 8383951, 8383999, 8384031, 8384239, 8384287, 8385135, 8385151, 8385183, 8385263,
      8385279, 8385647, 8385695, 8385999, 8386255, 8386415, 8387199, 8388335] : List ℕ))
    (ne1 : n % 16777216 ∉ syrFifteenStep15Chunk1)
    (ne2 : n % 16777216 ∉ syrFifteenStep15Chunk2)
    (ne3 : n % 16777216 ∉ syrFifteenStep15Chunk3)
    (ne4 : n % 16777216 ∉ syrFifteenStep15Chunk4)
    (ne5 : n % 16777216 ∉ syrFifteenStep15Chunk5)
    (ne6 : n % 16777216 ∉ syrFifteenStep15Chunk6)
    (ne7 : n % 16777216 ∉ syrFifteenStep15Chunk7)
    (ne8 : n % 16777216 ∉ syrFifteenStep15Chunk8)
    (ne9 : n % 16777216 ∉ syrFifteenStep15Chunk9)
    (ne10 : n % 16777216 ∉ syrFifteenStep15Chunk10)
    (ne11 : n % 16777216 ∉ syrFifteenStep15Chunk11)
    (ne12 : n % 16777216 ∉ syrFifteenStep15Chunk12)
    (ne13 : n % 16777216 ∉ syrFifteenStep15Chunk13)
    (ne14 : n % 16777216 ∉ syrFifteenStep15Chunk14)
    (ne15 : n % 16777216 ∉ syrFifteenStep15Chunk15)
    (ne16 : n % 16777216 ∉ syrFifteenStep15Chunk16)
    (nf1 : n % 67108864 ∉ syrFifteenStep16Chunk1)
    (nf2 : n % 67108864 ∉ syrFifteenStep16Chunk2)
    (nf3 : n % 67108864 ∉ syrFifteenStep16Chunk3)
    (nf4 : n % 67108864 ∉ syrFifteenStep16Chunk4)
    (nf5 : n % 67108864 ∉ syrFifteenStep16Chunk5)
    (nf6 : n % 67108864 ∉ syrFifteenStep16Chunk6)
    (nf7 : n % 67108864 ∉ syrFifteenStep16Chunk7)
    (nf8 : n % 67108864 ∉ syrFifteenStep16Chunk8)
    (nf9 : n % 67108864 ∉ syrFifteenStep16Chunk9)
    (nf10 : n % 67108864 ∉ syrFifteenStep16Chunk10)
    (nf11 : n % 67108864 ∉ syrFifteenStep16Chunk11)
    (nf12 : n % 67108864 ∉ syrFifteenStep16Chunk12)
    (nf13 : n % 67108864 ∉ syrFifteenStep16Chunk13)
    (nf14 : n % 67108864 ∉ syrFifteenStep16Chunk14)
    (nf15 : n % 67108864 ∉ syrFifteenStep16Chunk15)
    (nf16 : n % 67108864 ∉ syrFifteenStep16Chunk16)
    (nf17 : n % 67108864 ∉ syrFifteenStep16Chunk17)
    (nf18 : n % 67108864 ∉ syrFifteenStep16Chunk18)
    (nf19 : n % 67108864 ∉ syrFifteenStep16Chunk19)
    (nf20 : n % 67108864 ∉ syrFifteenStep16Chunk20)
    (nf21 : n % 67108864 ∉ syrFifteenStep16Chunk21)
    (nf22 : n % 67108864 ∉ syrFifteenStep16Chunk22)
    (nf23 : n % 67108864 ∉ syrFifteenStep16Chunk23)
    (nf24 : n % 67108864 ∉ syrFifteenStep16Chunk24)
    (nf25 : n % 67108864 ∉ syrFifteenStep16Chunk25)
    (nf26 : n % 67108864 ∉ syrFifteenStep16Chunk26)
    (nf27 : n % 67108864 ∉ syrFifteenStep16Chunk27)
    (nf28 : n % 67108864 ∉ syrFifteenStep16Chunk28)
    (nf29 : n % 67108864 ∉ syrFifteenStep16Chunk29)
    (nf30 : n % 67108864 ∉ syrFifteenStep16Chunk30)
    (nf31 : n % 67108864 ∉ syrFifteenStep16Chunk31)
    (nf32 : n % 67108864 ∉ syrFifteenStep16Chunk32)
    (hbudget : syracuseBudgetDescent 32 (n % 4294967296) = false)
    (hbudget128 : syracuseBudgetDescent 128 (n % 2 ^ 128) = false)
    (ng1 : n % 134217728 ∉ syrFifteenStep17Chunk1)
    (ng2 : n % 134217728 ∉ syrFifteenStep17Chunk2)
    (ng3 : n % 134217728 ∉ syrFifteenStep17Chunk3)
    (ng4 : n % 134217728 ∉ syrFifteenStep17Chunk4)
    (ng5 : n % 134217728 ∉ syrFifteenStep17Chunk5)
    (ng6 : n % 134217728 ∉ syrFifteenStep17Chunk6)
    (ng7 : n % 134217728 ∉ syrFifteenStep17Chunk7)
    (ng8 : n % 134217728 ∉ syrFifteenStep17Chunk8)
    (ng9 : n % 134217728 ∉ syrFifteenStep17Chunk9)
    (ng10 : n % 134217728 ∉ syrFifteenStep17Chunk10)
    (hRunExit : let L := (n+1).factorization 2
      let w := 3^L*((n+1)/2^L)-1
      n ≤ w/2^(w.factorization 2))
    (hGrowingBlock :
      let exit : ℕ → ℕ := fun x =>
        let L := (x+1).factorization 2
        let w := 3^L*((x+1)/2^L)-1
        w/2^(w.factorization 2)
      let z := exit n+5
      let m := (z.factorization 2-1)/3
      let x := 2*(9^m*(z/2^(3*m+1)))-5
      n ≤ exit x)
    (hRepeatedGrowth :
      let exit : ℕ → ℕ := fun x =>
        let l := (x+1).factorization 2
        let w := 3^l*((x+1)/2^l)-1
        w/2^(w.factorization 2)
      let x := exit n
      let l := (x+1).factorization 2
      let s := (3^l*((x+1)/2^l)-1).factorization 2
      let P := 3^l
      let k := l+s
      let D := 2^k
      let y := if 0<l ∧ 0<s ∧ D<P then
        let A := P-D
        let B := P-2^l
        let z := A*x+B
        let m := (z.factorization 2-1)/k
        (P^m*(z/2^(k*m))-B)/A
      else x
      n ≤ exit y) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by
  let endpoint := syracuseAffineWordGrowthEnd 2 (syracuseRunExit n)
  by_cases hstay : n≤syracuseRunExit endpoint
  · apply syracuse_descent_residual_fifteen_after_affine_two_run_words
      n h h128 h256 h1024 h4096 h8192 h32768 h65536 h262144 h1048576 hlarge hclass hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 hc10 ne1 ne2 ne3 ne4 ne5 ne6 ne7 ne8 ne9 ne10 ne11 ne12 ne13 ne14 ne15 ne16 nf1 nf2 nf3 nf4 nf5 nf6 nf7 nf8 nf9 nf10 nf11 nf12 nf13 nf14 nf15 nf16 nf17 nf18 nf19 nf20 nf21 nf22 nf23 nf24 nf25 nf26 nf27 nf28 nf29 nf30 nf31 nf32 hbudget hbudget128 ng1 ng2 ng3 ng4 ng5 ng6 ng7 ng8 ng9 ng10 hRunExit hGrowingBlock hRepeatedGrowth
    change n≤syracuseRunExit (syracuseAffineWordGrowthEnd 2 (syracuseRunExit n)) at hstay
    simpa only [syracuseAffineWordGrowthEnd,syracuseRunAffineWord,syracuseRunExit,
      Nat.zero_add,Nat.add_zero,Nat.one_mul,Nat.mul_zero] using hstay
  · have ho : n%2=1 := by rw [←Nat.mod_mod_of_dvd n (by decide : 2∣16),h]
    exact syracuse_after_affine_word_growth_descent 2 n ho (Nat.lt_of_not_ge hstay)
