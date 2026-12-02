-- Prove2me | solution 1 for inverse_hilbert_normalized_row_lcm_valuation
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-02T02:56:50.07478+00:00
-- url     : https://prove2.me/submissions/18f797c0-3f0c-4aa3-92d7-2a40c11d2102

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
private theorem lw {r i : ℕ} (p : ℕ) (h : i≤r) : v p (weight r i) ≤ v p (L r) :=
  lcMember p (fun _ hj => wp (row.mp hj)) (row.mpr h)
private def D (r : ℕ) := (rows r).lcm (fun i => entry r i i)
private theorem Dpos (r : ℕ) : 0<D r := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr
  fun _ hi => (ep (row.mp hi) (row.mp hi)).ne')
private theorem lowerD {r j : ℕ} (p : ℕ) (h : j≤r) : v p (entry r j j) ≤ v p (D r) :=
  lcMember p (fun _ hi => ep (row.mp hi) (row.mp hi)) (row.mpr h)
open Finset
private def W (N h : ℕ) := h*N.choose h
private def S (r : ℕ) := (r+1)*L r
private theorem Lpos (r : ℕ) : 0<L r := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun i hi => (wp (row.mp hi)).ne'))
private theorem normid {r i : ℕ} : (r+1)*weight r i=W (r+1) (i+1)*W (r+1+i) (i+1) := by
  have d1 := Nat.add_one_mul_choose_eq r i
  have d2 := Nat.choose_succ_right_eq (r+1+i) i
  rw [show r+1+i-i=r+1 by omega] at d2
  unfold weight W
  calc
    _ = ((r+1)*r.choose i)*((r+1+i).choose i*(r+1)) := by ring
    _ = _ := by rw [d1,←d2];ring
private theorem boundS {r p B : ℕ}
    (b : ∀ i≤r, v p ((r+1)*weight r i) ≤ B) : v p (S r)≤B := by
  have u : v p (r+1) ≤ B := by have := b 0 (Nat.zero_le r);rw [vmul _ (by omega) (wp (Nat.zero_le r))] at this;omega
  have c : v p (L r) ≤ B-v p (r+1) := by
    apply lcBound _ _ _ _ (fun i hi => wp (row.mp hi))
    intro i hi
    have := b i (row.mp hi)
    rw [vmul _ (by omega) (wp (row.mp hi))] at this;omega
  rw [S,vmul _ (by omega) (Lpos r)];omega
private theorem lowS {r i : ℕ} (p : ℕ) (hi : i≤r) : v p ((r+1)*weight r i) ≤ v p (S r) := by
  rw [S,vmul _ (by omega) (wp hi), vmul _ (by omega) (Lpos _)]
  exact Nat.add_le_add_left (lw p hi) _
private def test (N h t : ℕ) : Prop := t ∣ h ∨ t ≤ h%t+(N-h)%t
private instance (N h t : ℕ) : Decidable (test N h t) := by unfold test; infer_instance
private theorem countW {p N h b : ℕ} (pp : p.Prime) (hN : h≤N) (hz : 0<h)
    (bound : N<p^b) : v p (W N h) = ((Ico 1 b).filter fun j => test N h (p^j)).card := by
  have hn := Nat.log_lt_of_lt_pow (show N≠0 by omega) bound
  have dis : Disjoint {j ∈ Ico 1 b | p^j ∣ h} {j ∈ Ico 1 b | p^j ≤ h%p^j+(N-h)%p^j} := by
    simp +contextual [Finset.disjoint_left,Nat.dvd_iff_mod_eq_zero,Nat.mod_lt _ (pow_pos pp.pos _)]
  rw [W,vmul _ hz (Nat.choose_pos hN)]
  change h.factorization p + (N.choose h).factorization p = _
  rw [Nat.factorization_eq_card_pow_dvd_of_lt pp hz (lt_of_le_of_lt hN bound),
    Nat.factorization_choose pp hN hn,←card_union_of_disjoint dis,filter_union_right]
  rfl
private theorem cap {p N h k : ℕ} (pp : p.Prime) (hN : h≤N) (hz : 0<h) (b : N<p^(k+1)) :
    v p (W N h)≤k := by
  rw [countW pp hN hz b];exact (card_filter_le ..).trans_eq (by simp)
private theorem capMiss {p N h k : ℕ} (pp : p.Prime) (hN : h≤N) (hz : 0<h) (b : N<p^(k+2))
    (miss : ¬test N h (p^(k+1))) : v p (W N h)≤k := by
  rw [countW pp hN hz b,Nat.Ico_succ_right_eq_insert_Ico (by omega : 1≤k+1),Finset.filter_insert]
  simp only [if_neg miss]
  exact (card_filter_le ..).trans_eq (by simp)
private theorem nextCarry {p n h k : ℕ} (pp : p.Prime) (hz : 0<h) (hh : h≤n)
    (hn : n<p^(k+1)) (high : p^(k+1)≤n+h-1) :
    1≤v p ((n+h-1).choose h) := by
  have B : n+h-1 < p^(k+2) := by
    rw [pow_succ p (k+1)];have := Nat.mul_le_mul_left (p^(k+1)) pp.two_le;omega
  change 1≤((n+h-1).choose h).factorization p
  rw [Nat.factorization_choose pp (by omega) (Nat.log_lt_of_lt_pow (by omega) B)]
  apply Finset.card_pos.mpr
  refine ⟨k+1,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩⟩
  rw [Nat.mod_eq_of_lt (by omega : h < p^(k+1)),Nat.mod_eq_of_lt (by omega : n+h-1-h<p^(k+1))]
  omega
private theorem closed {p r k : ℕ} (pp : p.Prime) (lo : p^k≤r+1) (hi : r+1<p^(k+1)) :
    let n := r+1
    let H := n/p^k*p^k
    v p (S r) = 2*k + if p^(k+1)<n+H then 1 else 0 := by
  let n := r+1
  let t := p^k
  let H := n/t*t
  change v p (S r) = 2*k + if p^(k+1)<n+H then 1 else 0
  have tpos : 0<t := pow_pos pp.pos _
  have HN : H≤n := Nat.div_mul_le_self .. 
  have Hpos : 0<H := Nat.mul_pos (Nat.div_pos lo tpos) tpos
  have remH : n%t+H=n := by simpa [H,mul_comm] using Nat.mod_add_div n t
  have remLt := Nat.mod_lt n tpos
  have nlo : 0<n := by dsimp [n];omega
  change n<p^(k+1) at hi
  have bound (i : ℕ) (ix : i≤r) : n+i<p^(k+2) := by
    rw [pow_succ p (k+1)]
    have u := Nat.mul_le_mul_left (p^(k+1)) pp.two_le
    dsimp [n] at *;omega
  have upperB (i : ℕ) (ix : i≤r) : v p ((r+1)*weight r i)≤ 2*k+(if p^(k+1)<n+H then 1 else 0) := by
    let h:=i+1
    have hpos : 0<h := Nat.succ_pos _
    have hn : h≤n := by dsimp [h,n];omega
    have hn' : h≤n+i := by dsimp [h,n];omega
    rw [normid]
    change v p (W n h*W (n+i) h)≤_
    rw [vmul p (show 0<W n h from Nat.mul_pos hpos (Nat.choose_pos hn)) (show 0<W (n+i) h from Nat.mul_pos hpos (Nat.choose_pos hn'))]
    change v p (W n h)+v p (W (n+i) h) ≤ _
    have u := cap pp hn hpos hi
    have z := cap pp hn' hpos (bound i ix)
    by_cases cond : p^(k+1)<n+H
    · rw [if_pos cond];omega
    rw [if_neg cond]
    by_cases small : n+i<p^(k+1)
    · have := cap pp hn' hpos small;omega
    have HH : H<h := by dsimp [h];omega
    have dif : h-H<t := by omega
    have eq : h%t=h-H := by
      calc
        _ = (h-H+H)%t := by rw [Nat.sub_add_cancel HH.le]
        _ = (h-H)%t := by simp [H, Nat.add_mul_mod_self_right]
        _ = _ := Nat.mod_eq_of_lt dif
    have miss : ¬test n h t := by
      unfold test
      rw [Nat.dvd_iff_mod_eq_zero,eq,Nat.mod_eq_of_lt (by omega : n-h<t)]
      omega
    cases k with
    | zero => simp [t,test] at miss
    | succ k => have y:=capMiss pp hn hpos hi miss;omega
  apply Nat.le_antisymm (boundS upperB)
  have hprev : H-1≤r := by dsimp [n] at HN;omega
  have vlow := lowS p hprev
  rw [normid,show H-1+1=H by omega] at vlow
  have bn : H≤r+1+(H-1) := by omega
  change v p (W n H*W (r+1+(H-1)) H) ≤ _ at vlow
  rw [vmul p (show 0<W n H from Nat.mul_pos Hpos (Nat.choose_pos HN)) (show 0<W _ H from Nat.mul_pos Hpos (Nat.choose_pos bn))] at vlow
  simp only [W,vmul _ Hpos (Nat.choose_pos HN),vmul _ Hpos (Nat.choose_pos bn)] at vlow
  have dv : p^k∣H := dvd_mul_left _ _
  have vh := Nat.factorization_le_factorization_of_dvd_right (a:=p) dv tpos.ne' Hpos.ne'
  rw [Nat.factorization_pow_self pp] at vh
  change k ≤ v p H at vh
  split_ifs with c
  · have z:=nextCarry pp Hpos HN hi (by omega : p^(k+1)≤n+H-1)
    rw [show n+H-1=r+1+(H-1) by dsimp [n];omega] at z
    omega
  · omega
end HilbertNext

theorem solution (r p k : ℕ) (hp : p.Prime) (lo : p^k≤r+1) (hi : r+1<p^(k+1)) :
    let n := r+1
    let L := (Finset.range n).lcm (fun i => n*r.choose i*(n+i).choose i)
    (n*L).factorization p = 2*k + if p^(k+1)<n+n/p^k*p^k then 1 else 0 := by
  exact HilbertNext.closed hp lo hi
