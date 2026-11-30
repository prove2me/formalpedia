-- Prove2me | solution 1 for GRH.centered_moebius_power_bound_iff_one_sample_per_dyadic_square_block
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T14:29:09.759101+00:00
-- url     : https://prove2.me/submissions/62c26df9-a65c-4aee-a1da-0be7e53a4216

import Definitions.hex_89.hex_6f.Def_GRH_OneSidedMoebius
import Theorems.hex_99.hex_bd.Thm_GRH_centered_moebius_mertens_remainder
import Theorems.hex_74.hex_38.Thm_GRH_centered_moebius_variation_from_a_square_cutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

private noncomputable def blockWidth (q A : ℕ) (σ : ℝ) : ℕ :=
  min A (q * ⌊(A:ℝ)^(2*σ-1)⌋₊)

private theorem widthPos {q A : ℕ} [NeZero q] {σ : ℝ} (ha : 0 < A) (hs : 1/2 ≤ σ) :
    0 < blockWidth q A σ := by
  have ha' : (1:ℝ) ≤ A := by exact_mod_cast ha
  have h : 1 ≤ (A:ℝ)^(2*σ-1) := Real.one_le_rpow ha' (by linarith)
  exact lt_min ha (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.floor_pos.mpr h))

private theorem blockVariation (q : ℕ) [NeZero q] (a : ZMod q) (A lo N : ℕ) (σ : ℝ)
    (hA : 0 < A) (hlo : lo ≤ 2*A) (hl : lo^2 ≤ N) (hu : N ≤ (lo+blockWidth q A σ)^2) :
    |GRH.centeredMoebiusBilinear q a N-GRH.centeredMoebiusBilinear q a (lo^2)| ≤
      25*((A:ℝ)^2)^σ+3 := by
  let D := blockWidth q A σ
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hD : (D:ℝ) ≤ A := by exact_mod_cast (min_le_left A (q*⌊(A:ℝ)^(2*σ-1)⌋₊))
  have hcap : (D:ℝ) ≤ (q:ℝ)*(A:ℝ)^(2*σ-1) := by
    have h : (D:ℝ) ≤ (q:ℝ)*(⌊(A:ℝ)^(2*σ-1)⌋₊:ℕ) := by
      exact_mod_cast (min_le_right A (q*⌊(A:ℝ)^(2*σ-1)⌋₊))
    exact h.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hq.le)
  have ha : 0 < (A:ℝ) := by exact_mod_cast hA
  have hp : (A:ℝ)*(A:ℝ)^(2*σ-1)=((A:ℝ)^2)^σ := by
    calc
      _ = (A:ℝ)^(1+(2*σ-1)) := by rw [Real.rpow_add ha,Real.rpow_one]
      _ = (A:ℝ)^((2:ℝ)*σ) := by ring_nf
      _ = _ := by exact Real.rpow_natCast_mul ha.le 2 σ
  have hhi : (N:ℝ) ≤ ((lo:ℝ)+D)^2 := by exact_mod_cast hu
  have hstart : (lo:ℝ) ≤ 2*(A:ℝ) := by exact_mod_cast hlo
  have hdelta : (N:ℝ)-(lo:ℝ)^2 ≤ 5*(A:ℝ)*D := by
    nlinarith only [hhi,mul_le_mul_of_nonneg_right hstart (Nat.cast_nonneg (α:=ℝ) D),
      mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α:=ℝ) D)]
  have hbound : 5*((N:ℝ)-(lo:ℝ)^2)/q ≤ 25*((A:ℝ)^2)^σ := by
    apply (div_le_iff₀ hq).2
    rw [← hp]
    nlinarith only [hdelta,mul_le_mul_of_nonneg_left hcap ha.le]
  exact (GRH.centered_moebius_variation_from_a_square_cutoff q a lo N hl).trans (add_le_add hbound le_rfl)

private theorem sampledCentered (q : ℕ) [NeZero q] (a : ZMod q) (σ : ℝ)
    (hhalf : (1/2:ℝ) ≤ σ) (hone : σ ≤ 1) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
      |GRH.centeredMoebiusBilinear q a N| ≤ K*((N:ℝ)+1)^σ) ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j b : ℕ,
      let A : ℕ := 2^j
      let D : ℕ := min A (q * ⌊(A:ℝ)^(2*σ-1)⌋₊)
      A+b*D < 2*A → ∃ v : ℕ, A+b*D ≤ v ∧ v < min (2*A) (A+(b+1)*D) ∧
        |GRH.centeredMoebiusBilinear q a (v^2)| ≤ C*((v:ℝ)^2+1)^σ := by
  have hs : 0 ≤ σ := by linarith
  constructor
  · rintro ⟨K,hK,h⟩
    refine ⟨K,hK,?_⟩
    intro j b
    let A := 2^j
    let D := blockWidth q A σ
    change A+b*D < 2*A → ∃ v : ℕ, A+b*D ≤ v ∧ v < min (2*A) (A+(b+1)*D) ∧ _
    intro hb
    have hp : 0 < D := widthPos (by dsimp [A];positivity) hhalf
    refine ⟨A+b*D,le_rfl,lt_min hb (by rw [Nat.add_mul,Nat.one_mul];omega),?_⟩
    have hh := h ((A+b*D)*(A+b*D))
    rw [Nat.cast_mul] at hh
    simpa only [pow_two] using hh
  · rintro ⟨C,hC, samples⟩
    refine ⟨4*C+56,by positivity,?_⟩
    intro N
    by_cases hz : N=0
    · subst N
      simp [GRH.centeredMoebiusBilinear]
      linarith only [hC]
    let u := N.sqrt
    let j := Nat.log 2 u
    let A : ℕ := 2^j
    let D := blockWidth q A σ
    let b := (u-A)/D
    let lo := A+b*D
    have hu : u ≠ 0 := fun h => hz (Nat.sqrt_eq_zero.mp h)
    have hA : 0 < A := by dsimp [A];positivity
    have hD : 0 < D := widthPos hA hhalf
    have hAu : A ≤ u := Nat.pow_log_le_self 2 hu
    have huA : u < 2*A := by
      simpa only [j,A,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (b:=2) (by decide) u
    have hparts := Nat.mod_add_div (u-A) D
    rw [Nat.mul_comm D _] at hparts
    have hr := Nat.mod_lt (u-A) hD
    have hlo : lo ≤ u ∧ u < lo+D := by dsimp only [lo,b];omega
    have hb : lo < 2*A := hlo.1.trans_lt huA
    obtain ⟨v,hv1,hv2,hv⟩ := samples j b hb
    change lo ≤ v at hv1
    change v < min (2*A) (A+(b+1)*D) at hv2
    have hvA := lt_of_lt_of_le hv2 (min_le_left _ _)
    have hvD : v < lo+D := by
      have h := lt_of_lt_of_le hv2 (min_le_right _ _)
      simpa only [lo,Nat.add_mul,Nat.one_mul,Nat.add_assoc] using h
    have huN : u^2 ≤ N := Nat.sqrt_le' N
    have hloN := (Nat.pow_le_pow_left hlo.1 2).trans huN
    have hN : N ≤ (lo+D)^2 := by
      have h := Nat.sqrt_lt'.mp (show N.sqrt < lo+D from hlo.2)
      exact h.le
    have vN := blockVariation q a A lo N σ hA hb.le hloN hN
    have vv := blockVariation q a A lo (v^2) σ hA hb.le
      (Nat.pow_le_pow_left hv1 2) (Nat.pow_le_pow_left hvD.le 2)
    let X : ℝ := (N:ℝ)+1
    have hAN : (A:ℝ)^2 ≤ (N:ℝ) := by exact_mod_cast (Nat.pow_le_pow_left hAu 2).trans huN
    have hAX : ((A:ℝ)^2)^σ ≤ X^σ := Real.rpow_le_rpow (sq_nonneg _) (by dsimp [X];linarith only [hAN]) hs
    have hX : 1 ≤ X := by dsimp [X];linarith only [Nat.cast_nonneg (α:=ℝ) N]
    have hXpow := Real.one_le_rpow hX hs
    have hscale : ((v:ℝ)^2+1)^σ ≤ 4*X^σ := by
      have hv' : (v:ℝ) ≤ 2*(A:ℝ) := by exact_mod_cast hvA.le
      have hv'2 : (v:ℝ)^2 ≤ (2*(A:ℝ))^2 := by gcongr
      have hbase : (v:ℝ)^2+1 ≤ 4*X := by dsimp [X];nlinarith only [hv'2,hAN]
      calc
        _ ≤ (4*X)^σ := Real.rpow_le_rpow (by positivity) hbase hs
        _ = (4:ℝ)^σ*X^σ := Real.mul_rpow (by norm_num) (by linarith only [hX])
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hone)
          (Real.rpow_nonneg (by linarith only [hX]) _)
    let B := GRH.centeredMoebiusBilinear q a
    have htri : |B N| ≤ |B N-B (lo^2)|+|B (v^2)-B (lo^2)|+|B (v^2)| := by
      calc
        _ = |(B N-B (lo^2))-(B (v^2)-B (lo^2))+B (v^2)| := by congr 1;ring
        _ ≤ |(B N-B (lo^2))-(B (v^2)-B (lo^2))|+|B (v^2)| := abs_add_le _ _
        _ ≤ _ := add_le_add (abs_sub _ _) le_rfl
    change |B N| ≤ (4*C+56)*X^σ
    change |B N-B (lo^2)| ≤ _ at vN
    change |B (v^2)-B (lo^2)| ≤ _ at vv
    change |B (v^2)| ≤ _ at hv
    nlinarith only [htri,vN,vv,hv,hAX,hXpow,mul_le_mul_of_nonneg_left hscale hC]

private theorem residualComparison (q : ℕ) [NeZero q] (a : ZMod q) (v : ℕ) (σ : ℝ)
    (hs : (1/2:ℝ) ≤ σ) :
    let R := GRH.OneSidedMoebius.residue a (v^2) +
      ((v:ℝ)*GRH.reducedMoebiusHarmonic q v)^2/q
    let B := GRH.centeredMoebiusBilinear q a (v^2)
    |R| ≤ |B|+2*((v:ℝ)^2+1)^σ ∧ |B| ≤ |R|+2*((v:ℝ)^2+1)^σ := by
  let R := GRH.OneSidedMoebius.residue a (v^2) + ((v:ℝ)*GRH.reducedMoebiusHarmonic q v)^2/q
  let B := GRH.centeredMoebiusBilinear q a (v^2)
  have h := (GRH.centered_moebius_mertens_remainder q a (v^2)).2
  change |B+(GRH.OneSidedMoebius.residue a (v^2)+1/(q:ℝ)*((v^2:ℕ):ℝ)*
    (GRH.reducedMoebiusHarmonic q (v^2).sqrt)^2)| ≤ 2*((v^2).sqrt:ℝ) at h
  rw [Nat.sqrt_eq',Nat.cast_pow] at h
  have hb : |B+R| ≤ 2*(v:ℝ) := by
    convert h using 2
    dsimp only [R]
    ring
  have hv : (v:ℝ) ≤ ((v:ℝ)^2+1)^σ := by
    calc
      _ ≤ Real.sqrt ((v:ℝ)^2+1) := (Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith)
      _ ≤ _ := by rw [Real.sqrt_eq_rpow];exact Real.rpow_le_rpow_of_exponent_le (by simp) hs
  have tri (x y : ℝ) : |x| ≤ |x+y|+|y| := by
    simpa only [add_sub_cancel_right] using abs_sub (x+y) y
  have t1 := tri R B
  rw [add_comm R B] at t1
  have t2 := tri B R
  change |R| ≤ |B|+_ ∧ |B| ≤ |R|+_
  constructor <;> linarith only [t1,t2,hb,hv]

theorem solution (q : ℕ) [NeZero q] (a : ZMod q) (σ : ℝ)
    (hhalf : (1/2:ℝ) ≤ σ) (hone : σ ≤ 1) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
      |GRH.centeredMoebiusBilinear q a N| ≤ K*((N:ℝ)+1)^σ) ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j b : ℕ,
      let A : ℕ := 2^j
      let D : ℕ := min A (q * ⌊(A:ℝ)^(2*σ-1)⌋₊)
      A+b*D < 2*A → ∃ v : ℕ, A+b*D ≤ v ∧ v < min (2*A) (A+(b+1)*D) ∧
        |GRH.OneSidedMoebius.residue a (v^2) + ((v:ℝ)*GRH.reducedMoebiusHarmonic q v)^2/q| ≤
          C*((v:ℝ)^2+1)^σ := by
  rw [sampledCentered q a σ hhalf hone]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C+2,by positivity,?_⟩
    intro j b
    dsimp only
    intro hb
    obtain ⟨v,hl,hr,hv⟩ := h j b hb
    refine ⟨v,hl,hr,?_⟩
    have ht := (residualComparison q a v σ hhalf).1
    linarith only [ht,hv]
  · rintro ⟨C,hC,h⟩
    refine ⟨C+2,by positivity,?_⟩
    intro j b
    dsimp only
    intro hb
    obtain ⟨v,hl,hr,hv⟩ := h j b hb
    refine ⟨v,hl,hr,?_⟩
    have ht := (residualComparison q a v σ hhalf).2
    linarith only [ht,hv]
