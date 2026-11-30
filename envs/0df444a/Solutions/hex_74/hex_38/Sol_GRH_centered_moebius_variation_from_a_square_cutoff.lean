-- Prove2me | solution 1 for GRH.centered_moebius_variation_from_a_square_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T14:28:27.432234+00:00
-- url     : https://prove2.me/submissions/5faffde4-33b8-4fef-a990-ff47dc71315f

import Definitions.hex_89.hex_6f.Def_GRH_OneSidedMoebius
import Theorems.hex_99.hex_bd.Thm_GRH_centered_moebius_mertens_remainder
import Theorems.hex_93.hex_80.Thm_GRH_reduced_moebius_harmonic_square_correction_variation
import Theorems.hex_ad.hex_e3.Thm_Helfgott_coprime_mobius_reciprocal_le_one
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset GRH.OneSidedMoebius

private theorem residueChange {q : ℕ} [NeZero q] (a : ZMod q) (x y : ℕ) (hxy : x ≤ y) :
    |residue a y-residue a x| ≤ ((y:ℝ)-x)/q+1 := by
  classical
  let d := y-x
  let S := (range d).filter fun k : ℕ => ((x+1+k:ℕ):ZMod q)=a
  have hc : S.card ≤ d/q+1 := by
    have h := card_le_card_of_injOn (s:=S) (t:=range (d/q+1)) (fun k => k/q) (by
      intro k hk
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hk).1).le))) (by
      intro i hi j hj he
      have hcast : ((x+1+i:ℕ):ZMod q)=((x+1+j:ℕ):ZMod q) :=
        (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      simp only [Nat.cast_add] at hcast
      have hij : (i:ZMod q)=(j:ZMod q) := add_left_cancel hcast
      have hm : i%q=j%q := by simpa only [ZMod.val_natCast] using congrArg ZMod.val hij
      change i/q=j/q at he
      calc i = i%q+q*(i/q) := (Nat.mod_add_div i q).symm
           _ = j%q+q*(j/q) := by rw [hm,he]
           _ = j := Nat.mod_add_div j q)
    simpa only [card_range] using h
  have hsum : residue a y-residue a x = ∑ k ∈ S, (ArithmeticFunction.moebius (x+1+k):ℝ) := by
    unfold residue
    rw [show y+1=(x+1)+d by dsimp [d];omega, sum_range_add,add_sub_cancel_left]
    simp only [S,sum_filter]
  rw [hsum]
  calc
    _ ≤ ∑ k ∈ S, |(ArithmeticFunction.moebius (x+1+k):ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ S, (1:ℝ) := sum_le_sum (fun k _ => by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=x+1+k)))
    _ = (S.card:ℝ) := by simp
    _ ≤ ((d/q:ℕ):ℝ)+1 := by exact_mod_cast hc
    _ ≤ (d:ℝ)/q+1 := add_le_add Nat.cast_div_le le_rfl
    _ = _ := by rw [show (d:ℝ)=(y:ℝ)-x by exact Nat.cast_sub hxy]

private theorem correctionChange (q : ℕ) [NeZero q] (s N : ℕ) (hs : s^2 ≤ N) :
    |(N:ℝ)*(GRH.reducedMoebiusHarmonic q N.sqrt)^2 -
      (s:ℝ)^2*(GRH.reducedMoebiusHarmonic q s)^2| ≤ 2*((N:ℝ)-(s:ℝ)^2) := by
  let t := N.sqrt
  let H := GRH.reducedMoebiusHarmonic q
  have ht : (t:ℝ)^2 ≤ (N:ℝ) := by exact_mod_cast Nat.sqrt_le' N
  have hs' : s ≤ t := Nat.le_sqrt'.mpr hs
  have hvar := (GRH.reduced_moebius_harmonic_square_correction_variation q s t hs').2
  have he : Ioc 0 t = Icc 1 t := by ext n;simp;omega
  have hu : |H t| ≤ 1 := by
    simpa only [H,GRH.reducedMoebiusHarmonic,he,ZMod.isUnit_iff_coprime] using
      Helfgott.coprime_mobius_reciprocal_le_one q t
  have hsq : (H t)^2 ≤ 1 := by
    have ha := abs_le.mp hu
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ 1+H t by linarith only [ha.1])]
  have htail : |((N:ℝ)-(t:ℝ)^2)*(H t)^2| ≤ (N:ℝ)-(t:ℝ)^2 := by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _))]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr ht)
  calc
    _ = |((N:ℝ)-(t:ℝ)^2)*(H t)^2 + (((t:ℝ)*H t)^2-((s:ℝ)*H s)^2)| := by
      change |(N:ℝ)*(H t)^2-(s:ℝ)^2*(H s)^2| = _
      congr 1
      ring
    _ ≤ |((N:ℝ)-(t:ℝ)^2)*(H t)^2| + |((t:ℝ)*H t)^2-((s:ℝ)*H s)^2| := abs_add_le _ _
    _ ≤ ((N:ℝ)-(t:ℝ)^2)+2*((t:ℝ)^2-(s:ℝ)^2) := add_le_add htail hvar
    _ ≤ _ := by linarith only [ht]

theorem solution (q : ℕ) [NeZero q] (a : ZMod q) (s N : ℕ) (hs : s^2 ≤ N) :
    |GRH.centeredMoebiusBilinear q a N-GRH.centeredMoebiusBilinear q a (s^2)| ≤
      5*((N:ℝ)-(s:ℝ)^2)/(q:ℝ)+3 := by
  let t := N.sqrt
  let H := GRH.reducedMoebiusHarmonic q
  let R := residue a
  let B := GRH.centeredMoebiusBilinear q a
  have hq : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have st : s ≤ t := Nat.le_sqrt'.mpr hs
  have hst : (t:ℝ)-s ≤ (N:ℝ)-(s:ℝ)^2 := by
    have ht : (t:ℝ)^2 ≤ (N:ℝ) := by exact_mod_cast Nat.sqrt_le' N
    by_cases he : t=s
    · rw [he] at ht ⊢;linarith only [ht]
    · have h : (1:ℝ) ≤ (t:ℝ)+s := by exact_mod_cast (show 1 ≤ t+s by omega)
      have h' : (s:ℝ) ≤ (t:ℝ) := by exact_mod_cast st
      nlinarith only [ht,mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h)]
  have en := (GRH.centered_moebius_mertens_remainder q a N).1
  have es := (GRH.centered_moebius_mertens_remainder q a (s^2)).1
  change B N + (R N+1/(q:ℝ)*N*(H t)^2)=2*R t at en
  change B (s^2) + (R (s^2)+1/(q:ℝ)*((s^2:ℕ):ℝ)*(H (s^2).sqrt)^2)=2*R (s^2).sqrt at es
  rw [Nat.sqrt_eq',Nat.cast_pow] at es
  have hident : B N-B (s^2) =
      (2*(R t-R s) - (R N-R (s^2))) - ((N:ℝ)*(H t)^2-(s:ℝ)^2*(H s)^2)/q := by
    linear_combination en-es
  have hshort : |R t-R s| ≤ ((N:ℝ)-(s:ℝ)^2)/q+1 :=
    (residueChange a s t st).trans (add_le_add (div_le_div_of_nonneg_right hst hq.le) le_rfl)
  have hlong := residueChange a (s^2) N hs
  rw [Nat.cast_pow] at hlong
  have hcorr := div_le_div_of_nonneg_right (correctionChange q s N hs) hq.le
  change |B N-B (s^2)| ≤ _
  rw [hident]
  calc
    _ ≤ |2*(R t-R s) - (R N-R (s^2))| + |((N:ℝ)*(H t)^2-(s:ℝ)^2*(H s)^2)/q| := abs_sub _ _
    _ ≤ (|2*(R t-R s)|+|R N-R (s^2)|) + |((N:ℝ)*(H t)^2-(s:ℝ)^2*(H s)^2)/q| :=
      add_le_add (abs_sub _ _) le_rfl
    _ ≤ (2*(((N:ℝ)-(s:ℝ)^2)/q+1)+(((N:ℝ)-(s:ℝ)^2)/q+1)) + 2*((N:ℝ)-(s:ℝ)^2)/q := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_div,abs_of_nonneg hq.le]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hshort (by norm_num)) hlong) hcorr
    _ = _ := by ring
