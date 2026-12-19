-- Prove2me | solution 1 for PrimeGap186.kloosterman3_through_37
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T10:30:48.438738+00:00
-- url     : https://prove2.me/submissions/02c4b689-f879-4da3-b53e-7fb09c556705

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_5b.hex_7f.Thm_PrimeGap186_kloosterman3_small_primes
namespace PrimeGap186
variable {p : ℕ} [Fact p.Prime]

def phaseHist (c s : ZMod p) : ℕ :=
  ∑ u : ZMod p, ∑ v : ZMod p, if u*v*(s-u-v)=c then 1 else 0

def phaseConv (d : ZMod p → ℕ) (s : ZMod p) : ℕ :=
  ∑ u : ZMod p, d u * d (s-u)

private theorem phaseExpansion (c a : ZMod p) (ha : a ≠ 0) :
    normalizedKloosterman3 p (a^3*c) = (p : ℂ)⁻¹ *
      ∑ s : ZMod p, (phaseHist c s : ℂ) * ZMod.stdAddChar (s*a) := by
  unfold normalizedKloosterman3
  congr 1
  simp only [phaseHist, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm (f := fun s u => ∑ v : ZMod p,
    if u*v*(s-u-v)=c then ZMod.stdAddChar (s*a) else 0)]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ ?_
  intro u
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ ?_
  intro v
  refine Fintype.sum_equiv ((Equiv.addRight (-(u+v))).trans (Equiv.mulLeft₀ a ha)) _ _ ?_
  intro s
  change _ = if a*u*(a*v)*(a*(s + -(u+v))) = a^3*c then
    ZMod.stdAddChar (a*u + a*v + a*(s + -(u+v))) else 0
  rw [show a*u*(a*v)*(a*(s + -(u+v))) = a^3*(u*v*(s-u-v)) by ring,
      show a*u + a*v + a*(s + -(u+v)) = s*a by ring]
  simp only [mul_right_inj' (pow_ne_zero 3 ha)]

private theorem convExpansion (d : ZMod p → ℕ) (a : ZMod p) :
    (∑ s : ZMod p, (d s : ℂ) * ZMod.stdAddChar (s*a)) ^ 2 =
      ∑ s : ZMod p, (phaseConv d s : ℂ) * ZMod.stdAddChar (s*a) := by
  rw [sq, Finset.sum_mul]
  simp only [phaseConv, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ ?_
  intro v
  change _ = (d u : ℂ) * (d (v+u-u) : ℂ) * ZMod.stdAddChar ((v+u)*a)
  rw [add_sub_cancel_right, add_mul, AddChar.map_add_eq_mul]
  ring
open scoped ComplexConjugate
private theorem phase_orth (u v : ZMod p) (a b : ℂ) :
    (∑ c : ZMod p, (ZMod.stdAddChar (u * c) * a) *
      conj (ZMod.stdAddChar (v * c) * b)) =
    if u = v then (p : ℂ) * (a * conj b) else 0 := by
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  calc
    _ = ∑ c : ZMod p, ψ (c * (u - v)) * (a * conj b) := by
      apply Finset.sum_congr rfl
      intro c _
      dsimp [ψ]
      rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj, mul_mul_mul_comm,
        ← AddChar.map_add_eq_mul]
      rw [mul_sub, mul_comm c u, mul_comm c v, sub_eq_add_neg]
    _ = _ := by
      rw [← Finset.sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
      by_cases h : u = v
      · subst v
        simp only [sub_self, if_true, ZMod.card]
      · have hi : u - v ≠ 0 := sub_ne_zero.mpr (h)
        rw [if_neg hi, if_neg h, Nat.cast_zero, zero_mul]

private theorem phase_energy (f : ZMod p → ℂ) :
    ∑ c : ZMod p, ‖∑ u : ZMod p, ZMod.stdAddChar (u * c) * f u‖ ^ 2 =
      (p : ℝ) * ∑ u, ‖f u‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  simp_rw [phase_orth]
  simp [Complex.mul_conj]

private theorem spectrum (p : ℕ) [Fact p.Prime] (f : ZMod p → ℂ) (a : ZMod p)
    (ha : a ≠ -a) (hf : ∀ s, (starRingEnd ℂ) (f s) = f s) :
    2 * ‖∑ s, ZMod.stdAddChar (s*a) * f s‖ ^ 2 ≤ (p : ℝ) * ∑ s, ‖f s‖ ^ 2 := by
  let g (x : ZMod p) := ∑ s, ZMod.stdAddChar (s*x) * f s
  have he : g (-a) = (starRingEnd ℂ) (g a) := by
    simp only [g, mul_neg, AddChar.map_neg_eq_conj, map_sum, map_mul, hf]
  have h : ∑ x ∈ ({a,-a} : Finset (ZMod p)), ‖g x‖^2 ≤ ∑ x, ‖g x‖^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_pair ha, he, Complex.norm_conj, ← two_mul] at h
  exact h.trans_eq (phase_energy f)

theorem fourthCheck (c a : ZMod p) (m : ℤ) (ha : a ≠ 0) (hn : a ≠ -a)
    (d : ZMod p → ℕ) (hd : ∀ s, phaseHist c s = d s)
    (h : (p : ℤ) * (∑ s, ((phaseConv d s : ℤ) - m)^2) ≤ 162 * (p : ℤ)^4) :
    ‖normalizedKloosterman3 p (a^3*c)‖ ≤ 3 := by
  let f (s : ZMod p) : ℂ := (phaseConv d s : ℂ) - m
  have hf : ∀ s, (starRingEnd ℂ) (f s) = f s := by intro s; simp [f]
  have z : ∑ s : ZMod p, ZMod.stdAddChar (s*a) = 0 := by
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), if_neg ha, Nat.cast_zero]
  let S := ∑ s : ZMod p, (d s : ℂ) * ZMod.stdAddChar (s*a)
  have he : (∑ s, ZMod.stdAddChar (s*a) * f s) = S^2 := by
    simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, z, zero_mul, sub_zero]
    rw [convExpansion]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hx := spectrum p f a hn hf
  rw [he, norm_pow] at hx
  have hf2 (s : ZMod p) : ‖f s‖^2 = ((phaseConv d s : ℝ) - m)^2 := by
    have e : f s = (((phaseConv d s : ℝ) - m : ℝ) : ℂ) := by simp [f]
    rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hf2] at hx
  have hh : (p : ℝ) * (∑ s, ((phaseConv d s : ℝ) - m)^2) ≤ 162 * (p : ℝ)^4 := by exact_mod_cast h
  have hs : ‖S‖ ≤ 3 * (p : ℝ) := by
    by_contra! hgt
    have hg := pow_lt_pow_left₀ hgt (by positivity) (by decide : 4 ≠ 0)
    linarith [hx.trans hh]
  rw [phaseExpansion c a ha, show phaseHist c = d from funext hd, norm_mul, norm_inv, Complex.norm_natCast]
  rw [inv_mul_le_iff₀ (by exact_mod_cast (Fact.out : Nat.Prime p).pos : (0 : ℝ) < p), mul_comm]
  exact hs
end PrimeGap186
namespace PrimeGap186
variable {p : ℕ} [Fact p.Prime]
private def fastSum (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i a => a + f i) n

private theorem fastField (f : ZMod p → ℕ) (g : ℕ → ℕ)
    (h : ∀ x : ZMod p, f x = g x.val) : (∑ x, f x) = fastSum g p := by
  have e (k : ℕ) : fastSum g k = ∑ i ∈ Finset.range k, g i := by
    induction k with
    | zero => simp [fastSum]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      rfl
  rw [e]
  refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ (fun x _ => h x)
  · exact fun x _ => Finset.mem_range.mpr x.val_lt
  · exact fun x _ y _ hxy => ZMod.val_injective p hxy
  · intro b hb
    exact ⟨(b : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩

private def counts (p c s : ℕ) : ℕ :=
  fastSum (fun u => fastSum (fun v =>
    if (u*v*s)%p = (c + u*v*(u+v))%p then 1 else 0) p) p

private theorem hcounts (c s : ZMod p) : phaseHist c s = counts p c.val s.val := by
  unfold phaseHist counts
  apply fastField
  intro u
  apply fastField
  intro v
  have e : u*v*(s-u-v) = c ↔ (u.val*v.val*s.val)%p =
      (c.val + u.val*v.val*(u.val+v.val))%p := by
    rw [show u*v*(s-u-v) = u*v*s - u*v*(u+v) by ring, sub_eq_iff_eq_add]
    change _ ↔ Nat.ModEq p _ _
    rw [← ZMod.natCast_eq_natCast_iff]
    simp
  simp only [e]

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
private instance fp23 : Fact (Nat.Prime 23) := ⟨by decide⟩
private def d23_1 (s : ZMod 23) : ℕ := [21, 21, 21, 22, 15, 21, 15, 27, 12, 24, 15, 24, 27, 30, 24, 18, 15, 21, 18, 18, 27, 27, 21][s.val]?.getD 0
private theorem hist23_1 : ∀ s : ZMod 23, phaseHist 1 s = d23_1 s := by simp_rw [hcounts]; decide +kernel
private theorem test23_1 (x : ZMod 23) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 23 (x^3*1)‖ ≤ 3 := by
  apply fourthCheck 1 x 10185 hx hn d23_1 hist23_1
  decide +kernel
private theorem run23 (c : ZMod 23) (hc : c ≠ 0) :
    ‖normalizedKloosterman3 23 c‖ ≤ 3 := by
  have he : ∀ c : ZMod 23, c ≠ 0 → ∃ x : ZMod 23, x ≠ 0 ∧ x ≠ -x ∧ (c = x^3*1) := by decide +kernel
  obtain ⟨x,hx,hn,h⟩ := he c hc
  · rw [h]; exact test23_1 x hx hn
private instance fp29 : Fact (Nat.Prime 29) := ⟨by decide⟩
private def d29_1 (s : ZMod 29) : ℕ := [27, 21, 21, 28, 33, 33, 21, 27, 27, 30, 36, 18, 33, 33, 24, 30, 30, 27, 21, 21, 27, 33, 24, 27, 18, 36, 21, 24, 33][s.val]?.getD 0
private theorem hist29_1 : ∀ s : ZMod 29, phaseHist 1 s = d29_1 s := by simp_rw [hcounts]; decide +kernel
private theorem test29_1 (x : ZMod 29) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 29 (x^3*1)‖ ≤ 3 := by
  apply fourthCheck 1 x 21195 hx hn d29_1 hist29_1
  decide +kernel
private theorem run29 (c : ZMod 29) (hc : c ≠ 0) :
    ‖normalizedKloosterman3 29 c‖ ≤ 3 := by
  have he : ∀ c : ZMod 29, c ≠ 0 → ∃ x : ZMod 29, x ≠ 0 ∧ x ≠ -x ∧ (c = x^3*1) := by decide +kernel
  obtain ⟨x,hx,hn,h⟩ := he c hc
  · rw [h]; exact test29_1 x hx hn
private instance fp31 : Fact (Nat.Prime 31) := ⟨by decide⟩
private def d31_1 (s : ZMod 31) : ℕ := [33, 33, 33, 28, 33, 33, 33, 33, 24, 24, 33, 24, 33, 28, 24, 28, 24, 24, 24, 33, 33, 33, 24, 24, 24, 33, 33, 24, 24, 33, 33][s.val]?.getD 0
private theorem hist31_1 : ∀ s : ZMod 31, phaseHist 1 s = d31_1 s := by simp_rw [hcounts]; decide +kernel
private theorem test31_1 (x : ZMod 31) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 31 (x^3*1)‖ ≤ 3 := by
  apply fourthCheck 1 x 26129 hx hn d31_1 hist31_1
  decide +kernel
private def d31_3 (s : ZMod 31) : ℕ := [36, 21, 39, 33, 27, 21, 30, 27, 27, 27, 39, 21, 33, 33, 27, 33, 33, 24, 33, 39, 27, 33, 24, 24, 21, 21, 30, 21, 33, 33, 30][s.val]?.getD 0
private theorem hist31_3 : ∀ s : ZMod 31, phaseHist 3 s = d31_3 s := by simp_rw [hcounts]; decide +kernel
private theorem test31_3 (x : ZMod 31) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 31 (x^3*3)‖ ≤ 3 := by
  apply fourthCheck 3 x 26129 hx hn d31_3 hist31_3
  decide +kernel
private def d31_5 (s : ZMod 31) : ℕ := [18, 27, 21, 33, 27, 27, 30, 27, 36, 36, 21, 36, 39, 33, 36, 33, 21, 24, 21, 21, 27, 39, 24, 24, 36, 27, 30, 36, 21, 39, 30][s.val]?.getD 0
private theorem hist31_5 : ∀ s : ZMod 31, phaseHist 5 s = d31_5 s := by simp_rw [hcounts]; decide +kernel
private theorem test31_5 (x : ZMod 31) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 31 (x^3*5)‖ ≤ 3 := by
  apply fourthCheck 5 x 26129 hx hn d31_5 hist31_5
  decide +kernel
private theorem run31 (c : ZMod 31) (hc : c ≠ 0) :
    ‖normalizedKloosterman3 31 c‖ ≤ 3 := by
  have he : ∀ c : ZMod 31, c ≠ 0 → ∃ x : ZMod 31, x ≠ 0 ∧ x ≠ -x ∧ (c = x^3*1 ∨ c = x^3*3 ∨ c = x^3*5) := by decide +kernel
  obtain ⟨x,hx,hn,h⟩ := he c hc
  rcases h with h | h | h
  · rw [h]; exact test31_1 x hx hn
  · rw [h]; exact test31_3 x hx hn
  · rw [h]; exact test31_5 x hx hn
private instance fp37 : Fact (Nat.Prime 37) := ⟨by decide⟩
private def d37_1 (s : ZMod 37) : ℕ := [24, 42, 33, 34, 34, 33, 42, 33, 42, 42, 42, 33, 42, 33, 24, 33, 42, 33, 33, 33, 33, 42, 33, 42, 33, 42, 42, 33, 42, 24, 34, 24, 33, 33, 33, 33, 33][s.val]?.getD 0
private theorem hist37_1 : ∀ s : ZMod 37, phaseHist 1 s = d37_1 s := by simp_rw [hcounts]; decide +kernel
private theorem test37_1 (x : ZMod 37) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 37 (x^3*1)‖ ≤ 3 := by
  apply fourthCheck 1 x 45395 hx hn d37_1 hist37_1
  decide +kernel
private def d37_2 (s : ZMod 37) : ℕ := [45, 45, 27, 33, 33, 39, 33, 39, 33, 27, 45, 30, 27, 39, 33, 27, 27, 45, 42, 39, 27, 24, 45, 33, 42, 24, 45, 30, 24, 33, 33, 33, 42, 39, 39, 45, 30][s.val]?.getD 0
private theorem hist37_2 : ∀ s : ZMod 37, phaseHist 2 s = d37_2 s := by simp_rw [hcounts]; decide +kernel
private theorem test37_2 (x : ZMod 37) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 37 (x^3*2)‖ ≤ 3 := by
  apply fourthCheck 2 x 45395 hx hn d37_2 hist37_2
  decide +kernel
private def d37_3 (s : ZMod 37) : ℕ := [36, 33, 42, 39, 39, 45, 27, 36, 27, 27, 33, 33, 27, 45, 33, 42, 27, 39, 30, 45, 42, 36, 39, 27, 30, 36, 33, 33, 36, 33, 39, 33, 30, 36, 36, 39, 33][s.val]?.getD 0
private theorem hist37_3 : ∀ s : ZMod 37, phaseHist 3 s = d37_3 s := by simp_rw [hcounts]; decide +kernel
private theorem test37_3 (x : ZMod 37) (hx : x ≠ 0) (hn : x ≠ -x) :
    ‖normalizedKloosterman3 37 (x^3*3)‖ ≤ 3 := by
  apply fourthCheck 3 x 45395 hx hn d37_3 hist37_3
  decide +kernel
private theorem run37 (c : ZMod 37) (hc : c ≠ 0) :
    ‖normalizedKloosterman3 37 c‖ ≤ 3 := by
  have he : ∀ c : ZMod 37, c ≠ 0 → ∃ x : ZMod 37, x ≠ 0 ∧ x ≠ -x ∧ (c = x^3*1 ∨ c = x^3*2 ∨ c = x^3*3) := by decide +kernel
  obtain ⟨x,hx,hn,h⟩ := he c hc
  rcases h with h | h | h
  · rw [h]; exact test37_1 x hx hn
  · rw [h]; exact test37_2 x hx hn
  · rw [h]; exact test37_3 x hx hn

end PrimeGap186
open PrimeGap186
theorem solution (p : ℕ) [Fact p.Prime] (c : ZMod p)
    (hc : c ≠ 0) (hp : p ≤ 37) : ‖normalizedKloosterman3 p c‖ ≤ (3 : ℝ) := by
  by_cases h : p ≤ 19
  · exact kloosterman3_small_primes p c hc h
  have cases' : ∀ r ∈ Finset.range 38, r.Prime → 19 < r → r = 23 ∨ r = 29 ∨ r = 31 ∨ r = 37 := by decide +kernel
  rcases cases' p (Finset.mem_range.mpr (by omega)) Fact.out (by omega) with rfl | rfl | rfl | rfl
  · exact run23 c hc
  · exact run29 c hc
  · exact run31 c hc
  · exact run37 c hc
