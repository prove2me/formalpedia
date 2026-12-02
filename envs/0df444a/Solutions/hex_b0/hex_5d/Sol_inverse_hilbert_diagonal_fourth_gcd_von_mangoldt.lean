-- Prove2me | solution 1 for inverse_hilbert_diagonal_fourth_gcd_von_mangoldt
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-02T02:51:49.255558+00:00
-- url     : https://prove2.me/submissions/1611e151-3cb2-449b-8e37-076f16e0bf5a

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
private theorem noadj {p x : ℕ} (hp : p.Prime) (hx : p ∣ 2*x+1) : ¬p ∣ x := by
  intro d
  have e : p ∣ 2*x := dvd_mul_of_dvd_right d 2
  have := Nat.dvd_sub hx e
  simp at this
  exact hp.ne_one this
private theorem lower {p r h : ℕ} (hp : p.Prime) (hn : ¬p∣r+1) (ht : p^h≤r+1) :
    4*h ≤ v p (D r) := by
  cases h with
  | zero => simp
  | succ h =>
    let t := p^(h+1)
    let i := t-1
    have ht0 : 0<t := pow_pos hp.pos _
    have hit : i+1=t := by dsimp [i];omega
    have hi : i≤r := by change t≤r+1 at ht;omega
    have d1 := Nat.add_one_mul_choose_eq r i
    have d2 := Nat.choose_succ_right_eq (r+1+i) i
    rw [show r+1+i-i=r+1 by omega] at d2
    have id : (r+1)*weight r i =
        (i+1)^2*((r+1).choose (i+1)*(r+1+i).choose (i+1)) := by
      unfold weight
      calc
        _ = ((r+1)*r.choose i)*((r+1+i).choose i*(r+1)) := by ring
        _ = _ := by rw [d1,←d2];ring
    have dv : (p^(h+1))^2 ∣ (r+1)*weight r i := by
      rw [id,hit]; exact dvd_mul_right _ _
    have vv := Nat.factorization_le_factorization_of_dvd_right (a:=p) dv
      (pow_ne_zero _ (pow_ne_zero _ hp.ne_zero)) (Nat.mul_pos (by omega) (wp hi)).ne'
    change v p ((p^(h+1))^2) ≤ v p ((r+1)*weight r i) at vv
    rw [vsq,show v p (p^(h+1))=h+1 from Nat.factorization_pow_self hp,vmul p (by omega) (wp hi),show v p (r+1)=0 from Nat.factorization_eq_zero_of_not_dvd hn] at vv
    have di : p∣i+1 := by rw [hit]; exact dvd_pow_self p (by omega : h+1≠0)
    have den : ¬p∣i+i+1 := by
      intro bad
      have h1 : p∣(i+1)*2 := dvd_mul_of_dvd_left di _
      have hh := Nat.dvd_sub h1 bad
      rw [show (i+1)*2-(i+i+1)=1 by omega] at hh
      exact hp.not_dvd_one hh
    have va := ve p hi hi
    rw [show v p (i+i+1)=0 from Nat.factorization_eq_zero_of_not_dvd den] at va
    have := lowerD p hi
    omega
private theorem upper {r p a : ℕ} (hp : p.Prime) (hn : ¬p∣r+1) (hP : 2*(r+1)+1=p^(a+1)) :
    v p (D r) ≤ 4*a := by
  apply lcBound _ _ _ _ (fun i hi => ep (row.mp hi) (row.mp hi))
  intro i hi
  have ix := row.mp hi
  have u1 := Nat.factorization_choose_le_log (n:=r) (k:=i) (p:=p)
  have u2 := Nat.factorization_choose_le_log (n:=r+1+i) (k:=i) (p:=p)
  have b : Nat.log p (r+1+i)<a+1 := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).2 (by omega)
  have c := Nat.log_mono_right (b:=p) (show r≤r+1+i by omega)
  have w : v p (weight r i) ≤ 2*a := by
    unfold weight
    rw [vmul p (Nat.mul_pos (by omega) (Nat.choose_pos ix)) (Nat.choose_pos (by omega)),
      vmul p (by omega) (Nat.choose_pos ix),show v p (r+1)=0 from Nat.factorization_eq_zero_of_not_dvd hn]
    change 0 + (r.choose i).factorization p + ((r+1+i).choose i).factorization p ≤ _
    omega
  have := ve p ix ix
  omega
private theorem primecase {r p a : ℕ} (hp : p.Prime) (hP : 2*(r+1)+1=p^(a+1)) :
    Nat.gcd ((2*(r+1)+1)^4) (D r) * p^4 = (2*(r+1)+1)^4 := by
  have pd : p∣2*(r+1)+1 := hP ▸ dvd_pow_self p (by omega : a+1≠0)
  have hn := noadj hp pd
  have hpow : p^a≤r+1 := by
    rw [pow_succ] at hP
    have htwo := hp.two_le
    by_contra! hh
    nlinarith
  have exactv := Nat.le_antisymm (upper hp hn hP) (lower hp hn hpow)
  rw [hP]
  have hp4 : 0<(p^(a+1))^4 := pow_pos (pow_pos hp.pos _) _
  let G := Nat.gcd ((p^(a+1))^4) (D r)
  have gp : 0<G := Nat.gcd_pos_of_pos_left _ hp4
  apply Nat.eq_of_factorization_eq (Nat.mul_pos gp (pow_pos hp.pos _)).ne' hp4.ne'
  intro q
  change v q (G*p^4)=v q ((p^(a+1))^4)
  rw [vmul _ gp (pow_pos hp.pos _)]
  change (((p^(a+1))^4).gcd (D r)).factorization q + _ = _
  rw [Nat.factorization_gcd hp4.ne' (Dpos r).ne']
  by_cases eq : q=p
  · subst q
    simp [v,Nat.factorization_pow,hp.factorization_self,show (D r).factorization p=4*a from exactv]
    omega
  · have z : p.factorization q=0 := by simp [hp.factorization,Ne.symm eq,eq]
    simp [v,Nat.factorization_pow,z]
private theorem multicase {r : ℕ} (h : ¬IsPrimePow (2*(r+1)+1)) :
    (2*(r+1)+1)^4 ∣ D r := by
  apply (Nat.factorization_le_iff_dvd (by positivity) (Dpos r).ne').mp
  intro p
  by_cases pp : p.Prime
  · by_cases pd : p∣2*(r+1)+1
    · let a := (2*(r+1)+1).factorization p
      have de : p^a∣2*(r+1)+1 := Nat.ordProj_dvd _ _
      have ne : p^a≠2*(r+1)+1 := by
        intro eq
        have ha : a≠0 := by intro ha;rw [ha,pow_zero] at eq;omega
        exact h (eq ▸ (pp.prime.isPrimePow.pow ha))
      obtain ⟨b,hb⟩ := de
      have hb2 : 2≤b := by
        by_contra! hh
        interval_cases b <;> simp_all
      have ht : p^a≤r+1 := by nlinarith [Nat.mul_le_mul_left (p^a) hb2]
      have := lower pp (noadj pp pd) ht
      simpa only [Nat.factorization_pow,Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul] using this
    · simp [Nat.factorization_pow,Nat.factorization_eq_zero_of_not_dvd pd]
  · simp [Nat.factorization_eq_zero_of_not_prime _ pp]
private theorem main (r : ℕ) :
    let P := 2*(r+1)+1
    (P^4).gcd (D r) * (if IsPrimePow P then P.minFac else 1)^4 = P^4 := by
  dsimp only
  split_ifs with pp
  · let P := 2*(r+1)+1
    have hp := Nat.minFac_prime (show P≠1 by dsimp [P];omega)
    have e := (isPrimePow_iff_minFac_pow_factorization_eq (show P≠1 by dsimp [P];omega)).mp pp
    cases h : P.factorization P.minFac with
    | zero => rw [h,pow_zero] at e; change 1=2*(r+1)+1 at e;omega
    | succ a => rw [h] at e;exact primecase hp e.symm
  · simpa [Nat.gcd_eq_left (multicase pp)]
end HilbertNext

theorem solution (r : ℕ) :
    let P := 2*(r+1)+1
    let D := (Finset.range (r+1)).lcm (fun i =>
      (i+i+1)*(r+1+i).choose (r-i)*(r+1+i).choose (r-i)*((i+i).choose i)^2)
    (P^4).gcd D * (if IsPrimePow P then P.minFac else 1)^4 = P^4 ∧
      ArithmeticFunction.vonMangoldt P = Real.log P - Real.log ((P^4).gcd D)/4 := by
  classical
  dsimp only
  have id := HilbertNext.main r
  dsimp only at id
  let P := 2*(r+1)+1
  let G := (P^4).gcd (HilbertNext.D r)
  change G * (if IsPrimePow P then P.minFac else 1)^4=P^4 at id
  change _ ∧ ArithmeticFunction.vonMangoldt P=Real.log P-Real.log G/4
  refine ⟨id,?_⟩
  have hp : 0<P := by dsimp [P];omega
  have hg : 0<G := Nat.gcd_pos_of_pos_left _ (pow_pos hp _)
  have hmin := Nat.minFac_pos P
  rw [ArithmeticFunction.vonMangoldt_apply]
  split_ifs at id ⊢ <;>
    have hlog := congrArg (fun m : ℕ => Real.log m) id <;>
    push_cast at hlog <;>
    simp [Real.log_mul,Real.log_pow,hg.ne',hmin.ne'] at hlog <;> linarith
