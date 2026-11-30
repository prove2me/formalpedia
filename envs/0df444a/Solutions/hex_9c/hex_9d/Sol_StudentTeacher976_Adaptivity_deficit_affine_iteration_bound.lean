-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.deficit_affine_iteration_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:17:31.681797+00:00
-- url     : https://prove2.me/submissions/a0dab50d-b2d0-40bc-ad60-eeae17aa3f79

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.DeficitAffineIteration

private theorem ratio_block (k d : ℕ) (hk : 0<k) (hd : 0<d) (hdk : d≤k) :
    (((k-d : ℕ):ℝ)/k)^((k-d)/d+1)≤(1/2:ℝ) := by
  have hkr : (0:ℝ)<k := by exact_mod_cast hk
  by_cases he : d=k
  · subst d;simp
  have hcN : 0<k-d := by omega
  have hc : (0:ℝ)<((k-d:ℕ):ℝ) := by exact_mod_cast hcN
  have hdr : (0:ℝ)<d := by exact_mod_cast hd
  let ell := (k-d)/d+1
  have hblock : k-d≤ell*d := by
    have hmod := Nat.mod_lt (k-d) hd
    have hdiv := Nat.mod_add_div (k-d) d
    dsimp [ell]
    rw [Nat.add_mul,Nat.one_mul]
    nlinarith
  let a:ℝ := (d:ℝ)/((k-d:ℕ):ℝ)
  have ha : 0<a := by dsimp[a];positivity
  have hba : (1:ℝ)≤ell*a := by
    dsimp[a]
    rw [←mul_div_assoc]
    apply (le_div_iff₀ hc).mpr
    simpa only [one_mul] using (show (((k-d:ℕ):ℝ))≤(ell:ℝ)*d by exact_mod_cast hblock)
  have hbern := one_add_mul_le_pow (show (-2:ℝ)≤a by linarith) ell
  have hbig : (2:ℝ)≤(1+a)^ell := by linarith
  have hm : ((((k-d:ℕ):ℝ)/k)*(1+a))=1 := by
    dsimp[a]
    rw [Nat.cast_sub hdk]
    have hcd : (d:ℝ)<k := by exact_mod_cast (show d<k by omega)
    field_simp [ne_of_gt hkr,sub_ne_zero.mpr (ne_of_gt hcd)] <;> ring
  have hp := congrArg (fun x:ℝ=>x^ell) hm
  rw [mul_pow,one_pow] at hp
  have hn : 0≤((((k-d:ℕ):ℝ)/k)^ell) := by positivity
  change ((((k-d:ℕ):ℝ)/k)^ell)≤1/2
  nlinarith

/-- Deficit-sensitive version of the affine residual iteration on p.20. The fixed
point b and the contraction deficit d are independent natural parameters. -/
theorem bound (n k d b : ℕ) (hk : 0<k) (hd : 0<d) (hdk : d≤k)
    (N : ℕ→ℕ) (hN : N 0≤2^n)
    (hstep : ∀t,k*N (t+1)≤(k-d)*N t+d*b) :
    N (((k-d)/d+1)*(n+1))≤b := by
  let rho:ℝ := ((k-d:ℕ):ℝ)/k
  let ell := (k-d)/d+1
  have hkr : (0:ℝ)<k := by exact_mod_cast hk
  have hrho : 0≤rho := by dsimp[rho];positivity
  have hfix : rho*b+(d:ℝ)*b/k=b := by
    dsimp[rho]
    rw [Nat.cast_sub hdk]
    field_simp <;> ring
  have hbound : ∀t:ℕ,(N t:ℝ)≤rho^t*N 0+b := by
    intro t
    induction t with
    | zero=>simp only[pow_zero,one_mul];exact le_add_of_nonneg_right (by positivity)
    | succ t ih=>
      have hc : (k:ℝ)*N (t+1)≤((k-d:ℕ):ℝ)*N t+(d:ℝ)*b := by exact_mod_cast hstep t
      have hn : (N (t+1):ℝ)≤rho*N t+(d:ℝ)*b/k := by
        dsimp[rho]
        apply (mul_le_mul_iff_left₀ hkr).mp
        field_simp
        nlinarith
      calc
        (N (t+1):ℝ)≤rho*N t+(d:ℝ)*b/k := hn
        _≤rho*(rho^t*N 0+b)+(d:ℝ)*b/k :=
          add_le_add (mul_le_mul_of_nonneg_left ih hrho) le_rfl
        _=rho^(t+1)*N 0+b := by rw[pow_succ,mul_add,add_assoc,hfix];ring
  have hbase : rho^ell≤(1/2:ℝ) := ratio_block k d hk hd hdk
  have hp : rho^(ell*(n+1))≤(1/2:ℝ)^(n+1) := by
    rw[pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hrho _) hbase _
  have hNr : (N 0:ℝ)≤(2:ℝ)^n := by exact_mod_cast hN
  have hsmall : (N (ell*(n+1)):ℝ)≤1/2+(b:ℝ) := by
    calc
      (N (ell*(n+1)):ℝ)≤rho^(ell*(n+1))*N 0+b := hbound _
      _≤(1/2:ℝ)^(n+1)*(2:ℝ)^n+b :=
        add_le_add (mul_le_mul hp hNr (by positivity) (by positivity)) le_rfl
      _=1/2+(b:ℝ) := by rw[pow_succ,div_pow];field_simp;ring
  have hlt : (N (ell*(n+1)):ℝ)<(b:ℝ)+1 := by linarith
  have hnat : N (ell*(n+1))<b+1 := by exact_mod_cast hlt
  exact Nat.lt_succ_iff.mp hnat
end StudentTeacher976.Adaptivity.DeficitAffineIteration
end

section
theorem solution (n k d b : ℕ) (hk : 0<k) (hd : 0<d) (hdk : d≤k)
    (N : ℕ→ℕ) (hN : N 0≤2^n)
    (hstep : ∀t,k*N (t+1)≤(k-d)*N t+d*b) :
    N (((k-d)/d+1)*(n+1))≤b := StudentTeacher976.Adaptivity.DeficitAffineIteration.bound n k d b hk hd hdk N hN hstep
end
