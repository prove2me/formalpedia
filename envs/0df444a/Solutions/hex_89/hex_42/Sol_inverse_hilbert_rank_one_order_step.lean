-- Prove2me | solution 1 for inverse_hilbert_rank_one_order_step
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-02T02:51:41.524154+00:00
-- url     : https://prove2.me/submissions/8e67753c-644c-4b2e-ad92-2b2bd149a8b9

import Mathlib
namespace HilbertNext
private abbrev v (p a : ℕ) := a.factorization p
private abbrev f (p a : ℕ) := v p a.factorial
private def weight (r i : ℕ) := (r+1) * (r.choose i) * ((r+1+i).choose i)
private def entry (r i j : ℕ) := (i+j+1) * (r+1+i).choose (r-j) *
  (r+1+j).choose (r-i) * ((i+j).choose i)^2
private def rows (r : ℕ) := Finset.range (r+1)
private def L (r : ℕ) := (rows r).lcm (weight r)
private def M (r : ℕ) := (rows r ×ˢ rows r).lcm (fun z => entry r z.1 z.2)
private theorem row {r i : ℕ} : i ∈ rows r ↔ i ≤ r := by simp [rows]
private theorem vmul (p : ℕ) {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    v p (a*b) = v p a + v p b := by simp [v, Nat.factorization_mul ha.ne' hb.ne']
private theorem vsq (p a : ℕ) : v p (a^2) = 2*v p a := by
  simp [v, Nat.factorization_pow]
private theorem vc (p : ℕ) {a k : ℕ} (h : k≤a) :
    v p (a.choose k) + f p k + f p (a-k) = f p a := by
  have h' := congrArg (v p) (Nat.choose_mul_factorial_mul_factorial h)
  simpa only [vmul p (Nat.mul_pos (Nat.choose_pos h) (Nat.factorial_pos _)) (Nat.factorial_pos _),
    vmul p (Nat.choose_pos h) (Nat.factorial_pos _)] using h'
private theorem fs (p a : ℕ) : f p (a+1) = v p (a+1) + f p a := by
  change v p ((a+1).factorial) = _
  rw [Nat.factorial_succ, vmul p (by omega) (Nat.factorial_pos _)]
private theorem wp {r i : ℕ} (h : i≤r) : 0<weight r i :=
  Nat.mul_pos (Nat.mul_pos (by omega) (Nat.choose_pos h)) (Nat.choose_pos (by omega))
private theorem ep {r i j : ℕ} (hi : i≤r) (hj : j≤r) : 0<entry r i j :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.choose_pos (by omega))) (Nat.choose_pos (by omega)))
    (pow_pos (Nat.choose_pos (by omega)) _)
private theorem vw (p : ℕ) {r i : ℕ} (hi : i≤r) :
    v p (weight r i) + f p (r-i) + 2*f p i = f p (r+1+i) := by
  have a := vc p hi
  have b := vc p (show i ≤ r+1+i by omega)
  rw [show r+1+i-i = r+1 by omega] at b
  rw [weight, vmul p (Nat.mul_pos (by omega) (Nat.choose_pos hi)) (Nat.choose_pos (by omega)),
    vmul p (by omega) (Nat.choose_pos hi)]
  have := fs p r
  omega
private theorem ve (p : ℕ) {r i j : ℕ} (hi : i≤r) (hj : j≤r) :
    v p (entry r i j) + v p (i+j+1) = v p (weight r i) + v p (weight r j) := by
  have a := vc p (show r-j ≤ r+1+i by omega)
  have b := vc p (show r-i ≤ r+1+j by omega)
  have c := vc p (show i ≤ i+j by omega)
  rw [show r+1+i-(r-j) = i+j+1 by omega] at a
  rw [show r+1+j-(r-i) = i+j+1 by omega] at b
  rw [show i+j-i = j by omega] at c
  have d := fs p (i+j)
  have u := vw p hi
  have w := vw p hj
  have h1 := Nat.choose_pos (show r-j ≤ r+1+i by omega)
  have h2 := Nat.choose_pos (show r-i ≤ r+1+j by omega)
  have h3 := Nat.choose_pos (show i ≤ i+j by omega)
  rw [entry, vmul p (Nat.mul_pos (Nat.mul_pos (by omega) h1) h2) (pow_pos h3 _),
    vmul p (Nat.mul_pos (by omega) h1) h2, vmul p (by omega) h1, vsq]
  omega
private theorem lcBound {ι : Type*} (s : Finset ι) (w : ι → ℕ) (p b : ℕ)
    (hw : ∀ i∈s, 0<w i) (hb : ∀ i∈s, v p (w i)≤b) :
    v p (s.lcm w) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v]
  | @insert i s hi ih =>
    have hpos : s.lcm w ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun j hj =>
      (hw j (Finset.mem_insert_of_mem hj)).ne'
    have h1 := hb i (Finset.mem_insert_self ..)
    have h2 := ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    rw [Finset.lcm_insert]
    change ((w i).lcm (s.lcm w)).factorization p ≤ b
    rw [Nat.factorization_lcm (hw i (Finset.mem_insert_self ..)).ne' hpos]
    exact max_le h1 h2
private theorem lcMember {ι : Type*} {s : Finset ι} {w : ι → ℕ} (p : ℕ)
    (hw : ∀ i∈s, 0<w i) {i : ι} (hi : i∈s) : v p (w i) ≤ v p (s.lcm w) :=
  Nat.factorization_le_factorization_of_dvd_right (Finset.dvd_lcm hi) (hw i hi).ne'
    (Finset.lcm_ne_zero_iff.mpr (fun j hj => (hw j hj).ne'))
private def D (r : ℕ) := (rows r).lcm (fun i => entry r i i)
private theorem Dpos (r : ℕ) : 0<D r := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr
  fun _ hi => (ep (row.mp hi) (row.mp hi)).ne')
private theorem lowerD {r j : ℕ} (p : ℕ) (h : j≤r) : v p (entry r j j) ≤ v p (D r) :=
  lcMember p (fun _ hi => ep (row.mp hi) (row.mp hi)) (row.mpr h)
private theorem entryid {r i j : ℕ} (hi : i≤r) (hj : j≤r) :
    (i+j+1)*entry r i j=weight r i*weight r j := by
  apply Nat.eq_of_factorization_eq (Nat.mul_pos (by omega) (ep hi hj)).ne'
    (Nat.mul_pos (wp hi) (wp hj)).ne'
  intro p
  change v p (_*_) = v p (_*_)
  rw [vmul p (by omega) (ep hi hj), vmul p (wp hi) (wp hj)]
  have := ve p hi hj
  omega
private def V (r i : ℕ) := r.choose i * (r+i).choose i
private theorem step (r i j : ℕ) (hi : i≤r+1) (hj : j≤r+1) :
    entry (r+1) i j = (if i≤r ∧ j≤r then entry r i j else 0) +
      (2*(r+1)+1)*V (r+1) i*V (r+1) j := by
  have cur (k : ℕ) : weight (r+1) k = (r+1+k+1)*V (r+1) k := by
    have a := Nat.choose_mul_succ_eq (r+1+k) k
    rw [show r+1+k+1-k=r+2 by omega, show r+1+k+1=r+2+k by omega] at a
    unfold weight V
    linear_combination (r+1).choose k * a.symm
  have old (k : ℕ) : weight r k = (r+1-k)*V (r+1) k := by
    have a := Nat.choose_mul_succ_eq r k
    unfold weight V
    linear_combination (r+1+k).choose k * a
  apply Nat.eq_of_mul_eq_mul_left (show 0 < i+j+1 by omega)
  rw [entryid hi hj, Nat.mul_add,cur,cur]
  have aux : (i+j+1)*(if i≤r ∧ j≤r then entry r i j else 0) =
      (r+1-i)*V (r+1) i*((r+1-j)*V (r+1) j) := by
    split_ifs with h
    · rw [entryid h.1 h.2,old,old]
    · rcases le_or_gt i r with a|a
      · have : r+1-j=0 := by omega
        simp [this]
      · have : r+1-i=0 := by omega
        simp [this]
  rw [aux]
  zify [hi,hj]
  ring
end HilbertNext

theorem solution (r i j : ℕ) (hi : i≤r+1) (hj : j≤r+1) :
    let E (a x y : ℕ) := (x+y+1)*(a+1+x).choose (a-y)*(a+1+y).choose (a-x)*((x+y).choose x)^2
    let V (k : ℕ) := (r+1).choose k*(r+1+k).choose k
    E (r+1) i j=(if i≤r ∧ j≤r then E r i j else 0)+(2*(r+1)+1)*V i*V j :=
  HilbertNext.step r i j hi hj
