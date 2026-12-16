-- Prove2me | solution 1 for WuSeven.exact_minFac
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T13:04:54.942266+00:00
-- url     : https://prove2.me/submissions/8ea8c681-c0a2-41c8-9e0c-92d0c3c3710c

import Mathlib.Data.Nat.Prime.Basic

/-! OEIS A248802, Chai Wah Wu's Conjecture 7, including the exceptional class.
The certificate checks every integer divisor candidate from 2 through 2251.
All arithmetic in the finite calculation is reduced after each squaring. -/
namespace WuSevenCert

def term (k : ℕ) := 2 ^ (2 ^ k + 2) + 3

def orbit (d : ℕ) : ℕ → ℕ
  | 0 => 2 % d
  | k+1 => (orbit d k)^2 % d

private theorem residue (d k : ℕ) : orbit d k = 2 ^ (2 ^ k) % d := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    rw [orbit,ih,Nat.pow_succ 2 k,Nat.pow_mul,← Nat.pow_mod]

private theorem divides (d k : ℕ) :
    d ∣ term k ↔ (orbit d k * 4 + 3) % d = 0 := by
  rw [Nat.dvd_iff_mod_eq_zero,term,Nat.pow_add,residue]
  rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (_ * 4), Nat.mul_mod (2 ^ (2 ^ k) % d) 4,Nat.mod_mod]

-- A proposed return time. The scan verifies the return independently.
private def seek (d start x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if x = start then 0 else seek d start (x^2 % d) n + 1

private def good (d g i x : ℕ) : Bool :=
  if d = 1399 then decide (((x*4+3) % d = 0) ↔ i % 29 = 16)
  else if i % g = 0 then decide (((x*4+3) % d = 0) ↔ d = 2251)
  else true

private def scan (d start g : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, x => x == start
  | n+1, i, x => good d g i x && scan d start g n (i+1) (x^2 % d)

private def check (d : ℕ) : Bool :=
  let x := orbit d 68
  let L := seek d x (x^2 % d) d + 1
  (if d = 1399 then L == 29 else true) && scan d x (Nat.gcd 300 L) L 0 x

private theorem scan_sound (d g i n : ℕ)
    (h : scan d (orbit d 68) g n i (orbit d (68+i)) = true) :
    orbit d (68+(i+n)) = orbit d 68 ∧
    ∀ j, i ≤ j → j < i+n → good d g j (orbit d (68+j)) = true := by
  induction n generalizing i with
  | zero =>
    simp only [scan,beq_iff_eq] at h
    exact ⟨h,by intros; omega⟩
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    have e : i+n.succ = (i+1)+n := by omega
    rw [e]
    have hn := ih (i+1) (by rw [← Nat.add_assoc,orbit]; exact h.2)
    refine ⟨hn.1,fun j lo hi => ?_⟩
    by_cases hj : j = i
    · subst j; exact h.1
    · exact hn.2 j (by omega) hi

private theorem reduce (d L : ℕ) (hl : 0 < L)
    (he : orbit d (68+L) = orbit d 68) (i : ℕ) :
    orbit d (68+i) = orbit d (68+i%L) := by
  have step (j : ℕ) : orbit d (68+(j+L)) = orbit d (68+j) := by
    induction j with
    | zero => simpa using he
    | succ j ih =>
      rw [Nat.succ_add j L,Nat.add_succ 68 (j+L),Nat.add_succ 68 j]
      simp only [orbit,ih]
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < L
    · rw [Nat.mod_eq_of_lt hi]
    · rw [Nat.mod_eq_sub_mod (by omega : i ≥ L),← ih (i-L) (by omega),← step (i-L),
        Nat.sub_add_cancel (by omega)]


private def block (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => block a n && check (a+n)

private theorem block_sound (a n : ℕ) (h : block a n = true) (d : ℕ)
    (lo : a ≤ d) (hi : d < a+n) : check d = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [block,Bool.and_eq_true] at h
    by_cases e : d = a+n
    · exact e.symm ▸ h.2
    · exact ih h.1 (by omega)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem sound (d n : ℕ) (h : check d = true) :
    d ∣ term (300*n+68) ↔ d = 2251 ∨ (d = 1399 ∧ n % 29 = 19) := by
  let L := seek d (orbit d 68) ((orbit d 68)^2 % d) d + 1
  have pos : 0 < L := Nat.succ_pos _
  change ((if d = 1399 then L == 29 else true) &&
    scan d (orbit d 68) (Nat.gcd 300 L) L 0 (orbit d 68)) = true at h
  rw [Bool.and_eq_true] at h
  obtain ⟨he,hg⟩ := scan_sound d (Nat.gcd 300 L) 0 L h.2
  rw [Nat.zero_add] at he hg
  specialize hg (300*n % L) (Nat.zero_le _) (Nat.mod_lt _ pos)
  rw [Nat.add_comm (300*n),divides,reduce d L pos he]
  by_cases hd : d = 1399
  · have eq := h.1
    simp [hd] at eq
    rw [good,if_pos hd,decide_eq_true_eq] at hg
    rw [hg,eq,Nat.mod_mod,hd]
    omega
  · have hr : 300*n % L % Nat.gcd 300 L = 0 := by
      rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right _ _)]
      exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
    rw [good,if_neg hd,if_pos hr,decide_eq_true_eq] at hg
    simp [hg,hd]


-- The kernel evaluates the certificate without native_decide or a compiler axiom.
private theorem verified : block 2 2250 = true := by decide +kernel

theorem divisor_table (n d : ℕ) (lo : 2 ≤ d) (hi : d ≤ 2251) :
    d ∣ term (300*n+68) ↔ d = 2251 ∨ (d = 1399 ∧ n % 29 = 19) :=
  sound d n (block_sound 2 2250 verified d lo (by omega))

theorem exact_minFac (n : ℕ) :
    (term (300*n+68)).minFac = if n % 29 = 19 then 1399 else 2251 := by
  let N := term (300*n+68)
  have plus_three (z : ℕ) : z + 3 ≠ 1 := by omega
  have hn : N ≠ 1 := plus_three (2 ^ (2 ^ (300*n+68) + 2))
  have lo : 2 ≤ N.minFac := (Nat.minFac_prime hn).two_le
  have hi : N.minFac ≤ 2251 := Nat.minFac_le_of_dvd (by decide)
    ((divisor_table n 2251 (by decide) (by decide)).mpr (.inl rfl))
  have cases' := (divisor_table n N.minFac lo hi).mp (Nat.minFac_dvd N)
  change N.minFac = _
  split
  · next he =>
    have : N.minFac ≤ 1399 := Nat.minFac_le_of_dvd (by decide)
      ((divisor_table n 1399 (by decide) (by decide)).mpr (.inr ⟨rfl,he⟩))
    omega
  · omega

theorem conjecture_seven (n : ℕ) (hn : n % 29 ≠ 19) :
    (2 ^ (2 ^ (300*n+68) + 2) + 3 : ℕ).minFac = 2251 := by
  exact (exact_minFac n).trans (if_neg hn)

end WuSevenCert

theorem solution (n : ℕ) :
    (2 ^ (2 ^ (300 * n + 68) + 2) + 3 : ℕ).minFac = if n % 29 = 19 then 1399 else 2251 :=
  WuSevenCert.exact_minFac n
