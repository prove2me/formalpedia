-- Prove2me | solution 1 for syracuse_affine_rejects_forced_27_growing_prefix
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T19:28:41.198994+00:00
-- url     : https://prove2.me/submissions/b24e8e1f-9f63-48d9-9dc5-35bbc93cdeab

import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

private theorem gcd_two_pow_exact (A K e : ℕ) (hK : e≤K)
    (hd : 2^e∣A) (hnd : ¬ 2^(e+1)∣A) : A.gcd (2^K)=2^e := by
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right A (2^K))
  have hjD : 2^j∣A := by rw [←hj]; exact Nat.gcd_dvd_left A (2^K)
  have hjle : j≤e := by
    by_contra! hb
    exact hnd ((pow_dvd_pow 2 (by omega : e+1≤j)).trans hjD)
  exact Nat.dvd_antisymm (hj.symm ▸ pow_dvd_pow 2 hjle) (Nat.dvd_gcd hd (pow_dvd_pow 2 hK))

private theorem two_pow_affine_slope_div (u b e : ℕ) (he : e≤b) :
    3*(u*2^b)/2^e=(3*u)*2^(b-e) := by
  have hmul : 3*(u*2^b)=((3*u)*2^(b-e))*2^e := by
    calc
      3*(u*2^b) = (3*u)*2^b := by ring
      _ = (3*u)*(2^(b-e)*2^e) := by rw [←pow_add,Nat.sub_add_cancel he]
      _ = _ := by ring
  rw [hmul,Nat.mul_div_cancel _ (Nat.two_pow_pos e)]

private theorem two_pow_affine_slope_dvd (u b e : ℕ) (he : e≤b) :
    2^e∣3*(u*2^b) :=
  dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow 2 he) u) 3

private theorem affineSearch_stop (fuel r M a s : ℕ)
    (hs : M < 3*s/(Nat.gcd (Nat.gcd (3*a+1) (3*s)) M))
    (hg : (3*s)%(2*(Nat.gcd (3*a+1) M))≠0) :
    syracuseAffineCertSearch r M (fuel+1) a s=false := by
  rw [syracuseAffineCertSearch]
  simp [Nat.not_le.mpr hs,hg]

private theorem affineSearch_skip_noncontracting (fuel r K a u b e : ℕ)
    (hK : e≤K) (hb : e<b) (ha : 2^e∣3*a+1) (han : ¬2^(e+1)∣3*a+1)
    (hs : 2^K < (3*u)*2^(b-e)) :
    syracuseAffineCertSearch r (2^K) (fuel+1) a (u*2^b) =
      syracuseAffineCertSearch r (2^K) fuel ((3*a+1)/2^e) ((3*u)*2^(b-e)) := by
  let A := 3*a+1
  let S := 3*(u*2^b)
  have he : e≤b := hb.le
  have hd : A.gcd (2^K)=2^e := gcd_two_pow_exact A K e hK ha han
  have hg : (A.gcd S).gcd (2^K)=2^e := by
    rw [Nat.gcd_assoc,Nat.gcd_comm S (2^K),←Nat.gcd_assoc,hd,
      Nat.gcd_eq_left (two_pow_affine_slope_dvd u b e he)]
  have hguard : S%(2*2^e)=0 := by
    have h := two_pow_affine_slope_dvd u b (e+1) (by omega)
    rw [pow_succ,Nat.mul_comm (2^e) 2] at h
    exact Nat.mod_eq_zero_of_dvd h
  have hodd : (A/2^e)%2=1 := by
    by_contra! h
    have hdiv : 2∣A/2^e := Nat.dvd_of_mod_eq_zero (by omega)
    have hnew : 2^e*2∣2^e*(A/2^e) := mul_dvd_mul_left _ hdiv
    rw [←pow_succ,Nat.mul_div_cancel_left' ha] at hnew
    exact han hnew
  have hquot : S / 2^e=(3*u)*2^(b-e) := two_pow_affine_slope_div u b e he
  rw [syracuseAffineCertSearch]
  change ((decide (A/(A.gcd S).gcd (2^K)<r) &&
      decide (S/(A.gcd S).gcd (2^K)≤2^K)) ||
      ((S%(2*A.gcd (2^K))==0) && (A/A.gcd (2^K)%2==1) &&
        syracuseAffineCertSearch r (2^K) fuel (A/A.gcd (2^K)) (S/A.gcd (2^K)))) =
      syracuseAffineCertSearch r (2^K) fuel (A/2^e) ((3*u)*2^(b-e))
  rw [hd,hg,hguard,hodd,hquot]
  simp [Nat.not_le.mpr hs]

private theorem slope_double_odd (u : ℕ) (hu : u%2=1) : (3*u)%2=1 := by
  simp [Nat.mul_mod,hu]

private theorem affineSearch_stop_odd_slope (fuel r K a u : ℕ)
    (hu : u%2=1) (hsl : 2^K<u) :
    syracuseAffineCertSearch r (2^K) (fuel+1) a u=false := by
  let A := 3*a+1
  let S := 3*u
  have hodd : S%2=1 := slope_double_odd u hu
  have hnd := fun h : 2∣S => (by omega : ¬ S%2=0) (Nat.mod_eq_zero_of_dvd h)
  have hg : (A.gcd S).gcd (2^K)=1 := by
    have hS : S.gcd (2^K)=1 := gcd_two_pow_exact S K 0 (Nat.zero_le _) (by simp) (by simpa)
    rw [Nat.gcd_assoc,hS,Nat.gcd_one_right]
  apply affineSearch_stop
  · change 2^K < S/((A.gcd S).gcd (2^K))
    rw [hg,Nat.div_one]
    dsimp [S]
    omega
  · change S%(2*A.gcd (2^K))≠0
    intro he
    exact hnd ((dvd_mul_right 2 _).trans (Nat.dvd_of_mod_eq_zero he))

private theorem affineSearch_stop_one_bit (fuel r K a u : ℕ)
    (hK : 1≤K) (hu : u%2=1) (ha : 2∣a+1) (hs : 2^K<u*2) :
    syracuseAffineCertSearch r (2^K) (fuel+1) a (u*2)=false := by
  let A := 3*a+1
  let S := 3*(u*2)
  have heA : 2∣A := by apply Nat.dvd_of_mod_eq_zero; have hh:=Nat.mod_eq_zero_of_dvd ha; dsimp [A]; omega
  have heS : 2∣S := by dsimp [S]; exact dvd_mul_of_dvd_right (dvd_mul_left 2 u) 3
  have hnd : ¬4∣S := by
    intro h
    have hmod := Nat.mod_eq_zero_of_dvd h
    have hodd := slope_double_odd u hu
    dsimp [S] at hmod
    have hsm : 3*(u*2)=2*(3*u) := by ring
    rw [hsm] at hmod
    omega
  have hg : (A.gcd S).gcd (2^K)=2 := by
    have hS : S.gcd (2^K)=2 := gcd_two_pow_exact S K 1 hK heS hnd
    rw [Nat.gcd_assoc,hS]
    exact Nat.gcd_eq_right heA
  apply affineSearch_stop
  · change 2^K < S/((A.gcd S).gcd (2^K))
    rw [hg]
    have hquot : S/2=3*u := by dsimp [S]; rw [←Nat.mul_assoc,Nat.mul_div_cancel _ (by decide)]
    rw [hquot]
    omega
  · change S%(2*A.gcd (2^K))≠0
    intro hz
    have hd : 2∣A.gcd (2^K) := Nat.dvd_gcd heA (pow_dvd_pow 2 hK)
    have hh : 4∣2*A.gcd (2^K) := mul_dvd_mul_left 2 hd
    exact hnd (hh.trans (Nat.dvd_of_mod_eq_zero hz))

private theorem affineSearch_growing_ones (fuel r K a u b : ℕ)
    (hK : b≤K) (hu : u%2=1) (ha : 2^b∣a+1) (hs : 2^K<u*2^b) :
    syracuseAffineCertSearch r (2^K) fuel a (u*2^b)=false := by
  induction fuel generalizing a u b with
  | zero => rfl
  | succ fuel ih =>
    rcases b with _ | b
    · simpa using affineSearch_stop_odd_slope fuel r K a u hu (by simpa using hs)
    rcases b with _ | b
    · exact affineSearch_stop_one_bit fuel r K a u hK hu ha hs
    · have haq : 4∣a+1 := (pow_dvd_pow 2 (by omega : 2≤b+1+1)).trans ha
      have ham := Nat.mod_eq_zero_of_dvd haq
      have hA : 2∣3*a+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have hAn : ¬4∣3*a+1 := fun h => by have hd:=Nat.mod_eq_zero_of_dvd h; omega
      have nSlope : 2^K < (3*u)*2^((b+1+1)-1) := by
        have hpow : 2^(b+1+1)=2*2^((b+1+1)-1) := by
          rw [show b+1+1-1=b+1 by omega,pow_succ (2:ℕ) (b+1),Nat.mul_comm]
        have hnum : (3*u)*2^((b+1+1)-1)=3*(u*2^((b+1+1)-1)) := by ring
        rw [hpow] at hs
        have hnum' : u*(2*2^((b+1+1)-1))=2*(u*2^((b+1+1)-1)) := by ring
        rw [hnum'] at hs
        rw [hnum]
        omega
      rw [affineSearch_skip_noncontracting fuel r K a u (b+1+1) 1 (by omega) (by omega) hA hAn nSlope]
      apply ih
      · omega
      · exact slope_double_odd u hu
      · have hn : 2*((3*a+1)/2+1)=3*(a+1) := by omega
        have hnew : 2*2^((b+1+1)-1)∣2*((3*a+1)/2+1) := by
          have hpow : 2*(2^((b+1+1)-1))=2^(b+1+1) := by
            rw [show b+1+1-1=b+1 by omega,pow_succ (2:ℕ) (b+1)]
            ring
          rw [hpow,hn]
          exact dvd_mul_of_dvd_right ha 3
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hnew
      · exact nSlope

theorem solution (K r : ℕ) (hK : 5≤K) (h : 2^K∣9*r+13) :
    syracuseAffineCertificate K r=false := by
  have h32 : 32∣9*r+13 := (pow_dvd_pow 2 hK).trans h
  have hr : r%32=27 := by
    obtain ⟨z,hz⟩ := h32
    omega
  have hrOdd : r%2=1 := by omega
  let a := (3*r+1)/2
  have ham : a%8=1 := by dsimp [a]; omega
  have hrD : 2∣3*r+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hrN : ¬4∣3*r+1 := fun hd => by have hmod := Nat.mod_eq_zero_of_dvd hd; omega
  have haD : 4∣3*a+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have haN : ¬8∣3*a+1 := fun hd => by have hmod := Nat.mod_eq_zero_of_dvd hd; omega
  have hp1 : 2^K=2^(K-1)*2 := by
    rw [←pow_succ, show K-1+1=K by omega]
  have hp3 : 2^K=2^(K-3)*8 := by
    rw [show (8:ℕ)=2^3 by decide,←pow_add, show K-3+3=K by omega]
  have hs1 : 2^K < (3*1)*2^(K-1) := by
    have hpos : 0<(2:ℕ)^(K-1) := Nat.two_pow_pos _
    rw [hp1]
    omega
  have hpSub : K-1-2=K-3 := by omega
  have hs2 : 2^K < (3*(3*1))*2^(K-1-2) := by
    have hpos : 0<(2:ℕ)^(K-3) := Nat.two_pow_pos _
    rw [hp3,hpSub]
    omega
  have hcD : 2^(K-3)∣(3*a+1)/4+1 := by
    have hrel : 8*((3*a+1)/4+1)=9*r+13 := by dsimp [a]; omega
    have heq : 8*2^(K-3)=2^K := by rw [hp3,Nat.mul_comm]
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<8)
    rwa [hrel,heq]
  cases K with
  | zero => omega
  | succ K =>
    rw [syracuseAffineCertificate,hrOdd]
    simp only [beq_self_eq_true,Bool.true_and]
    have hf := affineSearch_skip_noncontracting (K+1) r (K+1) r 1 (K+1) 1
      (by omega) (by omega) hrD hrN hs1
    simp only [one_mul,pow_one] at hf
    rw [hf]
    rw [affineSearch_skip_noncontracting K r (K+1) a (3*1) (K+1-1) 2
      (by omega) (by omega) haD haN hs2]
    rw [hpSub,show (2:ℕ)^2=4 by decide]
    exact affineSearch_growing_ones K r (K+1) ((3*a+1)/4) (3*(3*1)) (K+1-3)
      (by omega) (by decide) hcD (by simpa [hpSub] using hs2)
