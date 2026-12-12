-- Prove2me | solution 1 for syracuse_primitive_cycle_clock_strip
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T23:25:11.698101+00:00
-- url     : https://prove2.me/submissions/0d541dcb-c951-4161-a8a4-bcedc9c8bf87

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

/-!
# Cyclic runs of a Syracuse affine word

The affine quotient at each rotation provides an integer state. Splitting the word after each
exit letter gives exact run equations and a reciprocal bound on the logarithmic gap, as in
Theorem 2.2 of *Syracuse cycles of arbitrary discrepancy width*.
-/

set_option autoImplicit false

namespace SyracuseCapacity
open scoped BigOperators

/-- Composing two affine words gives the indicated affine constant. -/
private lemma word_constant_append (u v : List ℕ) :
    syracuseAffineConstant (u ++ v) =
      3 ^ v.length * syracuseAffineConstant u + 2 ^ u.sum * syracuseAffineConstant v := by
  induction u with
  | nil => simp [syracuseAffineConstant]
  | cons a u ih =>
      simp only [List.cons_append, syracuseAffineConstant, List.length_append, List.sum_cons]
      rw [ih, pow_add, pow_add]
      ring

/-- A positive difference between the two word powers is odd. -/
private lemma word_gap_odd (w : List ℕ) (hgap : 3 ^ w.length < 2 ^ w.sum) :
    Odd (2 ^ w.sum - 3 ^ w.length) := by
  have hsum : 0 < w.sum := by
    by_contra h; have hz : w.sum = 0 := by omega
    simp [hz] at hgap
  rw [Nat.odd_sub' hgap.le]
  exact iff_of_true ((by decide : Odd (3 : ℕ)).pow) (even_two.pow_of_ne_zero (by omega))

/-- Moving the first letter to the end relates the two affine constants without subtraction. -/
private lemma word_rotation_balance (a : ℕ) (w : List ℕ) :
    2 ^ a * syracuseAffineConstant ((a :: w).rotate 1) + 3 ^ (a :: w).length =
      3 * syracuseAffineConstant (a :: w) + 2 ^ (a :: w).sum := by
  simp only [List.rotate_cons_succ, List.rotate_zero, word_constant_append,
    List.sum_cons, List.length_cons, syracuseAffineConstant,
    List.length_nil, pow_zero, mul_zero, add_zero]
  rw [pow_add, pow_succ]
  ring

/-- With a positive gap, moving the first letter gives the exact affine row on constants. -/
private lemma word_rotation_row (a : ℕ) (w : List ℕ)
    (hgap : 3 ^ (a :: w).length < 2 ^ (a :: w).sum) :
    2 ^ a * syracuseAffineConstant ((a :: w).rotate 1) =
      3 * syracuseAffineConstant (a :: w) + (2 ^ (a :: w).sum - 3 ^ (a :: w).length) := by
  have h := word_rotation_balance a w
  omega

/-- The odd gap still divides the affine constant after a one-letter rotation. -/
private lemma word_rotation_dvd_one (w : List ℕ) (hw : w ≠ [])
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant (w.rotate 1) := by
  cases w with
  | nil => contradiction
  | cons a w =>
      have hrow := word_rotation_row a w hgap
      have hd := dvd_add (dvd_mul_of_dvd_right hdiv 3) (dvd_refl (2 ^ (a :: w).sum - 3 ^ (a :: w).length))
      rw [← hrow] at hd
      exact ((word_gap_odd (a :: w) hgap).coprime_two_right.pow_right a).dvd_of_dvd_mul_left hd

/-- Divisibility of the affine constant persists at every cyclic cut. -/
private lemma word_rotation_dvd (w : List ℕ) (hw : w ≠ [])
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) (d : ℕ) :
    (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant (w.rotate d) := by
  induction d with
  | zero => simpa using hdiv
  | succ d ih =>
      have hlen : (w.rotate d).length = w.length := List.length_rotate _ _
      have hsum : (w.rotate d).sum = w.sum := (List.rotate_perm _ _).sum_eq
      have hw' : w.rotate d ≠ [] := by simpa using hw
      have hgap' : 3 ^ (w.rotate d).length < 2 ^ (w.rotate d).sum := by simpa only [hlen, hsum] using hgap
      have hdiv' : (2 ^ (w.rotate d).sum - 3 ^ (w.rotate d).length) ∣ syracuseAffineConstant (w.rotate d) := by simpa only [hlen, hsum] using ih
      simpa only [hlen, hsum, List.rotate_rotate] using word_rotation_dvd_one (w.rotate d) hw' hgap' hdiv'

/-- The candidate integer state is the quotient of the affine constant by the power gap. -/
private def wordState (w : List ℕ) : ℕ := syracuseAffineConstant w / (2 ^ w.sum - 3 ^ w.length)

/-- Divisibility recovers the affine constant from the candidate state. -/
private lemma word_state_factor (w : List ℕ)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    (2 ^ w.sum - 3 ^ w.length) * wordState w = syracuseAffineConstant w := by
  exact Nat.mul_div_cancel' hdiv

/-- The candidate states of consecutive rotations satisfy the affine shortcut equation. -/
private lemma word_state_row (w : List ℕ) (hw : w ≠ [])
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    2 ^ w.head! * wordState (w.rotate 1) = 3 * wordState w + 1 := by
  have hrot := word_rotation_dvd_one w hw hgap hdiv
  have hc := word_state_factor w hdiv
  have hr := word_state_factor (w.rotate 1)
    (by simpa only [List.length_rotate, (List.rotate_perm w 1).sum_eq] using hrot)
  have hD : 0 < 2 ^ w.sum - 3 ^ w.length := Nat.sub_pos_of_lt hgap
  rw [List.length_rotate, (List.rotate_perm w 1).sum_eq] at hr
  cases w with
  | nil => contradiction
  | cons a w =>
      have hrow := word_rotation_row a w hgap
      simp only [List.head!_cons]
      apply Nat.eq_of_mul_eq_mul_left hD
      calc
        _ = 2 ^ a * ((2 ^ (a :: w).sum - 3 ^ (a :: w).length) * wordState ((a :: w).rotate 1)) := by ring
        _ = _ := by rw [hr, hrow, ← hc]; ring

/-- The head of a rotation is the letter at the corresponding cut. -/
private lemma word_head_rotate (w : List ℕ) (d : ℕ) (hd : d < w.length) :
    (w.rotate d).head! = w[d] := by
  rw [List.head!_eq_head?_getD, List.head?_rotate hd, List.getElem?_eq_getElem hd]
  rfl

/-- The candidate state at a cyclic cut, with the denominator of the original word. -/
def stateAt (w : List ℕ) (d : ℕ) : ℕ :=
  syracuseAffineConstant (w.rotate d) / (2 ^ w.sum - 3 ^ w.length)

/-- Length and letter sum invariance identify the two quotient descriptions. -/
private lemma stateAt_eq_wordState_rotate (w : List ℕ) (d : ℕ) :
    stateAt w d = wordState (w.rotate d) := by
  simp only [stateAt, wordState, List.length_rotate, (List.rotate_perm w d).sum_eq]

/-- The letter at an in-range cut gives the exact affine row to the next cut. -/
lemma stateAt_step (w : List ℕ) (hw : w ≠ [])
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w)
    (d : ℕ) (hd : d < w.length) :
    2 ^ (w.getD d 0) * stateAt w (d + 1) = 3 * stateAt w d + 1 := by
  have hne : w.rotate d ≠ [] := by simpa using hw
  have hg : 3 ^ (w.rotate d).length < 2 ^ (w.rotate d).sum := by
    simpa only [List.length_rotate, (List.rotate_perm w d).sum_eq] using hgap
  have hrot : (2 ^ (w.rotate d).sum - 3 ^ (w.rotate d).length) ∣
      syracuseAffineConstant (w.rotate d) := by
    simpa only [List.length_rotate, (List.rotate_perm w d).sum_eq]
      using word_rotation_dvd w hw hgap hdiv d
  have hr := word_state_row (w.rotate d) hne hg hrot
  rw [List.rotate_rotate, word_head_rotate w d hd] at hr
  have hget : w.getD d 0 = w[d] := by
    exact List.getD_eq_getElem w 0 hd
  rw [hget, stateAt_eq_wordState_rotate, stateAt_eq_wordState_rotate]
  exact hr

/-- A lower bound on the rotated affine constants gives a lower bound on the states at every cut. -/
lemma stateAt_lower_bound (w : List ℕ) (B : ℕ) (hw : w ≠ [])
    (hg : 3 ^ w.length < 2 ^ w.sum)
    (hd : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w)
    (hb : ∀ j < w.length,
      B * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate j)) :
    ∀ j, B ≤ stateAt w j := by
  intro j
  have hp : 0 < w.length := List.length_pos_iff.mpr hw
  have hdiv := word_rotation_dvd w hw hg hd (j % w.length)
  have hf := Nat.mul_div_cancel' hdiv
  change (2 ^ w.sum - 3 ^ w.length) * stateAt w (j % w.length) =
    syracuseAffineConstant (w.rotate (j % w.length)) at hf
  have hineq := hb (j % w.length) (Nat.mod_lt j hp)
  rw [← hf, mul_comm B] at hineq
  have hD : 0 < (2 ^ w.sum - 3 ^ w.length) := Nat.sub_pos_of_lt hg
  have hq : B ≤ stateAt w (j % w.length) := by
    by_contra! hn
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hn hD)) hineq
  simpa only [stateAt,List.rotate_mod] using hq

/-- A run is described by the number of unit letters and its terminal exit letter. -/
private abbrev Chunk := ℕ × ℕ

/-- Expand a run into its unit letters followed by its terminal exit letter. -/
private def chunkWord (c : Chunk) : List ℕ := List.replicate c.1 1 ++ [c.2]

/-- The terminal exit adds one letter to the unit letters. -/
private lemma chunk_length (c : Chunk) : (chunkWord c).length = c.1 + 1 := by
  simp [chunkWord]

/-- An exit contributes one letter of size at least two. -/
private lemma chunk_filter (c : Chunk) (he : 2 ≤ c.2) :
    ((chunkWord c).filter (fun a => 2 ≤ a)).length = 1 := by
  rcases c with ⟨k,e⟩
  have hone (j : ℕ) : (List.replicate j (1 : ℕ)).filter (fun a => 2 ≤ a) = [] := by
    induction j with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ, ih]
  simp [chunkWord, hone, he]

/-- A positive word ending at an exit decomposes into successive runs. -/
private lemma chunks_of_terminal_exit (u : List ℕ) (e : ℕ) (he : 2 ≤ e)
    (hp : ∀ a ∈ u, 0 < a) :
    ∃ c : Chunk, ∃ cs : List Chunk,
      (c :: cs).flatMap chunkWord = u ++ [e] ∧
      ∀ j ∈ c :: cs, 2 ≤ j.2 := by
  induction u with
  | nil =>
    exact ⟨(0,e), [], by simp [chunkWord], by simpa using he⟩
  | cons a us ih =>
    obtain ⟨c,cs,hc,hcs⟩ := ih (fun b hb => hp b (by simp [hb]))
    by_cases ha : 2 ≤ a
    · refine ⟨(0,a), c :: cs, ?_, ?_⟩
      · change chunkWord (0,a) ++ (c :: cs).flatMap chunkWord = a :: (us ++ [e])
        rw [hc]
        simp [chunkWord]
      · intro j hj
        rcases List.mem_cons.mp hj with h | h
        · simpa [h] using ha
        · exact hcs j h
    · have h1 : a = 1 := by
        have := hp a (by simp)
        omega
      refine ⟨(c.1 + 1,c.2), cs, ?_, ?_⟩
      · change chunkWord (c.1+1,c.2) ++ cs.flatMap chunkWord = a :: (us ++ [e])
        rw [← hc, List.flatMap_cons, h1]
        simp [chunkWord, List.replicate_succ]
      · intro j hj
        rcases List.mem_cons.mp hj with h | h
        · simpa [h] using hcs c (by simp)
        · exact hcs j (by simp [h])

/-- The run lengths add to the word length, and the exits count the runs. -/
private lemma chunks_totals (cs : List Chunk) (he : ∀ c ∈ cs, 2 ≤ c.2) :
    (cs.flatMap chunkWord).length = (cs.map (fun c => c.1+1)).sum ∧
    ((cs.flatMap chunkWord).filter (fun a => 2 ≤ a)).length = cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨hl, hf⟩ := ih (fun j hj => he j (by simp [hj]))
    have hc := chunk_filter c (he c (by simp))
    simp [chunk_length, hl, hf, hc, Nat.add_comm]

/-- A word with positive letters and a positive power gap has an exit. -/
private lemma exit_exists (w : List ℕ) (hp : ∀ a ∈ w, 0 < a)
    (hg : 3 ^ w.length < 2 ^ w.sum) : ∃ e ∈ w, 2 ≤ e := by
  by_contra! hn
  have eq : w.sum = w.length := by
    clear hg
    induction w with
    | nil => rfl
    | cons a w ih =>
      have ha := hp a (by simp)
      have hb := hn a (by simp)
      have ht := ih (fun b hb => hp b (by simp [hb]))
        (fun b hb => hn b (by simp [hb]))
      simp only [List.sum_cons, List.length_cons]
      omega
  rw [eq] at hg
  have h : (2 : ℕ) ^ w.length ≤ 3 ^ w.length := Nat.pow_le_pow_left (by decide) _
  omega

/-- Rotate a cyclic word to end at an exit, then decompose it into runs. -/
private lemma circular_chunks (w : List ℕ) (hp : ∀ a ∈ w, 0 < a)
    (hg : 3 ^ w.length < 2 ^ w.sum) :
    ∃ d : ℕ, ∃ c : Chunk, ∃ cs : List Chunk,
      (c :: cs).flatMap chunkWord = w.rotate d ∧
      (∀ j ∈ c :: cs, 2 ≤ j.2) ∧
      ((c :: cs).map (fun j => j.1+1)).sum = w.length ∧
      (c :: cs).length = (w.filter (fun a => 2 ≤ a)).length := by
  obtain ⟨e, hem, he⟩ := exit_exists w hp hg
  obtain ⟨u,v,hw⟩ := List.append_of_mem hem
  have hrot : w.rotate (u ++ [e]).length = (v ++ u) ++ [e] := by
    rw [hw]
    simpa only [List.append_assoc, List.singleton_append] using
      (List.rotate_append_length_eq (u ++ [e]) v)
  have hp' : ∀ a ∈ v ++ u, 0 < a := by
    intro a ha
    apply hp a
    rw [hw]
    simp only [List.mem_append, List.mem_cons] at ha ⊢
    tauto
  obtain ⟨c,cs,hc,hec⟩ := chunks_of_terminal_exit (v ++ u) e he hp'
  have hf : (c :: cs).flatMap chunkWord = w.rotate (u ++ [e]).length := hc.trans hrot.symm
  obtain ⟨hl,hcount⟩ := chunks_totals (c :: cs) hec
  rw [hf] at hl hcount
  exact ⟨(u ++ [e]).length, c, cs, hf, hec,
    hl.symm.trans (List.length_rotate _ _),
    hcount.symm.trans ((List.rotate_perm _ _).filter _).length_eq⟩


/-- The logarithmic contribution of the affine increment at an odd step. -/
private noncomputable def logCharge (x : ℕ) : ℝ := Real.log (1 + 1/(3*(x : ℝ)))

/-- The logarithmic contribution is bounded by the affine increment divided by the linear term. -/
private lemma logCharge_le (x : ℕ) (hx : 0 < x) : logCharge x ≤ 1/(3*(x : ℝ)) := by
  unfold logCharge
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 1/(3*(x : ℝ)) by positivity)
  linarith

/-- An affine path with a constraint on the starting state of each row and an accumulated logarithmic contribution. -/
private def AffineRows (B : ℕ → Prop) : ℕ → List ℕ → ℕ → ℝ → Prop
  | x, [], z, L => x = z ∧ L = 0
  | x, a :: as, z, L => B x ∧ ∃ y : ℕ, ∃ T : ℝ,
      2^a*y = 3*x+1 ∧ AffineRows B y as z T ∧ L = logCharge x + T

/-- Indexed affine equations and lower bounds give a path with a total logarithmic contribution. -/
private lemma affineRows_of_indexed (B : ℕ → Prop) (xs : ℕ → ℕ) (w : List ℕ) (t : ℕ)
    (hbase : ∀ j < w.length, B (xs (t+j)))
    (hrow : ∀ j (hj : j < w.length), 2 ^ w[j] * xs (t+j+1) = 3 * xs (t+j) + 1) :
    ∃ L : ℝ, AffineRows B (xs t) w (xs (t+w.length)) L := by
  induction w generalizing t with
  | nil => exact ⟨0,by simp [AffineRows]⟩
  | cons a w ih =>
    have hb : B (xs t) := by simpa using hbase 0 (by simp)
    have h0 := hrow 0 (by simp)
    change 2^a * xs (t+1) = 3*xs t+1 at h0

    have hbase' : ∀ j < w.length, B (xs ((t+1)+j)) := by
      intro j hj
      have hh := hbase (j+1) (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
    have hrow' : ∀ j (hj : j < w.length),
        2 ^ w[j] * xs ((t+1)+j+1) = 3*xs ((t+1)+j)+1 := by
      intro j hj
      have hh := hrow (j+1) (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
    obtain ⟨T,hT⟩ := ih (t+1) hbase' hrow'
    refine ⟨logCharge (xs t)+T,hb,xs (t+1),T,h0,?_,rfl⟩
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hT

/-- Splitting a path at a word boundary adds the two logarithmic contributions. -/
private lemma affineRows_append (B : ℕ → Prop) (x z : ℕ) (u v : List ℕ) (L : ℝ) :
    AffineRows B x (u ++ v) z L ↔ ∃ y A C,
      AffineRows B x u y A ∧ AffineRows B y v z C ∧ L = A+C := by
  induction u generalizing x L with
  | nil =>
    constructor
    · intro h
      exact ⟨x,0,L,⟨rfl,rfl⟩,h,by simp⟩
    · rintro ⟨y,A,C,⟨hxy,hA⟩,h,hL⟩
      subst y
      subst A
      simpa [show L = C by simpa using hL] using h
  | cons a u ih =>
    constructor
    · rintro ⟨hb,s,T,hs,ht,hL⟩
      obtain ⟨y,A,C,hA,hC,hT⟩ := (ih s T).mp ht
      refine ⟨y,logCharge x+A,C,⟨hb,s,A,hs,hA,rfl⟩,hC,?_⟩
      rw [hL,hT,add_assoc]
    · rintro ⟨y,D,C,⟨hb,s,A,hs,hA,hD⟩,hC,hL⟩
      refine ⟨hb,s,A+C,hs,(ih s (A+C)).mpr ⟨y,A,C,hA,hC,rfl⟩,?_⟩
      rw [hL,hD,add_assoc]

/-- A run contributes strictly less than the reciprocal of its starting state. -/
private lemma charged_chunk_mass {B : ℕ → Prop} (k e n z : ℕ) (L : ℝ) (hn : 0 < n)
    (h : AffineRows B n (chunkWord (k,e)) z L) :
    L < 1/(n : ℝ) := by
  induction k generalizing n L with
  | zero =>
    obtain ⟨_,_,_,_,⟨_,hT⟩,hL⟩ := h
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hL,hT,add_zero]
    refine (logCharge_le n hn).trans_lt ?_
    exact one_div_lt_one_div_of_lt hp (by linarith)
  | succ k ih =>
    have hh : AffineRows B n (1 :: chunkWord (k,e)) z L := by
      simpa only [chunkWord, List.replicate_succ, List.cons_append] using h
    obtain ⟨_,y,T,hy,ht,hL⟩ := hh
    norm_num at hy
    have hypos : 0 < y := by omega
    have hy' : 2*(y : ℝ) = 3*(n : ℝ)+1 := by exact_mod_cast hy
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    have hp' : (0 : ℝ) < y := by exact_mod_cast hypos
    have hinv : (1 : ℝ)/(y : ℝ) ≤ 2/(3*(n : ℝ)) := by
      apply (div_le_div_iff₀ hp' (by positivity)).2
      nlinarith
    calc
      L = logCharge n + T := hL
      _ < 1/(3*(n : ℝ)) + 1/(y : ℝ) := add_lt_add_of_le_of_lt (logCharge_le n hn) (ih (n := y) (L := T) hypos ht)
      _ ≤ 1/(3*(n : ℝ)) + 2/(3*(n : ℝ)) := add_le_add le_rfl hinv
      _ = 1/(n : ℝ) := by field_simp; ring

/-- The logarithmic contributions telescope to the word gap and the endpoint logarithms. -/
private lemma charged_rows_telescope {B : ℕ → Prop} (x z : ℕ) (w : List ℕ) (L : ℝ)
    (hx : 0 < x) (h : AffineRows B x w z L) :
    L = (w.sum : ℝ)*Real.log 2 - (w.length : ℝ)*Real.log 3 +
      Real.log z - Real.log x := by
  induction w generalizing x L with
  | nil =>
    obtain ⟨hxy,hL⟩ := h
    subst z
    simp [hL]
  | cons a w ih =>
    obtain ⟨_,y,T,hy,ht,hL⟩ := h
    have hyp : 0 < y := by
      by_contra! hzero
      have hz : y = 0 := by omega
      simp [hz] at hy
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have hy' : (0 : ℝ) < y := by exact_mod_cast hyp
    have hh : (2 : ℝ)^a * (y:ℝ) = 3*(x:ℝ)+1 := by exact_mod_cast hy
    have he : 1 + (1 : ℝ)/(3*(x:ℝ)) = (2^a*(y:ℝ))/(3*(x:ℝ)) := by
      rw [hh]
      field_simp
    have hid : logCharge x = (a : ℝ)*Real.log 2 - Real.log 3 + Real.log y - Real.log x := by
      unfold logCharge
      rw [he, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) hy'.ne', Real.log_pow,
        Real.log_mul (by norm_num) hx'.ne']
      ring
    rw [hL,hid,ih y T hyp ht, List.sum_cons, List.length_cons]
    push_cast
    ring

/-- Iterating the affine equations of a run gives the shifted shortcut identity. -/
private lemma chunk_row {B : ℕ → Prop} (k e n z : ℕ) (L : ℝ) (he : 2 ≤ e)
    (h : AffineRows B n (chunkWord (k,e)) z L) :
    2 ^ (k+1) * (2 ^ (e-1) * z + 1) = 3 ^ (k+1) * (n+1) := by
  induction k generalizing n L with
  | zero =>
    obtain ⟨_,y,_,hy,⟨hyz,_⟩,_⟩ := h
    subst y
    have hf : 2 * 2 ^ (e-1) = (2 : ℕ)^e := by
      rw [mul_comm, ← pow_succ, show e-1+1=e by omega]
    calc
      _ = (2 * 2 ^ (e-1)) * z + 2 := by ring
      _ = _ := by rw [hf,hy]; ring
  | succ k ih =>
    have hr : AffineRows B n (1 :: chunkWord (k,e)) z L := by
      simpa only [chunkWord, List.replicate_succ, List.cons_append] using h
    obtain ⟨_,y,T,hy,hyz,_⟩ := hr
    have hy' : 2 * (y+1) = 3 * (n+1) := by
      norm_num at hy
      omega
    calc
      _ = 2 * (2 ^ (k+1) * (2 ^ (e-1) * z + 1)) := by rw [pow_succ _ (k+1)]; ring
      _ = 2 * (3 ^ (k+1) * (y+1)) := by rw [ih y T hyz]
      _ = 3 ^ (k+1) * (2 * (y+1)) := by ring
      _ = _ := by rw [hy', pow_succ _ (k+1)]; ring

/-- Coprimality of the two powers splits the shifted shortcut identity at its positive cofactor. -/
private lemma chunk_cofactor {B : ℕ → Prop} (k e n z : ℕ) (L : ℝ) (he : 2 ≤ e)
    (h : AffineRows B n (chunkWord (k, e)) z L) :
    ∃ q : ℕ, 0 < q ∧ n + 1 = 2 ^ (k + 1) * q ∧
      2 ^ (e - 1) * z + 1 = 3 ^ (k + 1) * q := by
  have hrow := chunk_row k e n z L he h
  have hcop : Nat.Coprime (2 ^ (k + 1)) (3 ^ (k + 1)) :=
    (((by decide : Odd (3 : ℕ)).coprime_two_right).pow_right (k + 1)).symm.pow_right (k + 1)
  have hd : (2 : ℕ) ^ (k + 1) ∣ 3 ^ (k + 1) * (n + 1) := ⟨_, hrow.symm⟩
  obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_left hd
  have hpos : 0 < q := Nat.pos_of_ne_zero (fun hzero => by simp [hzero] at hq)
  refine ⟨q, hpos, hq, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (2 : ℕ) ^ (k + 1) by positivity)
  calc
    _ = 3 ^ (k + 1) * (n + 1) := hrow
    _ = _ := by rw [hq]; ring

/-- Endpoints, lengths, cofactor, and logarithmic contribution of one run. -/
private structure Run where
  n : ℕ
  z : ℕ
  a : ℕ
  b : ℕ
  q : ℕ
  charge : ℝ
deriving Inhabited

/-- A run meets the floor, satisfies the exact shortcut equations, and obeys the reciprocal bound. -/
private def Run.Valid (r : Run) (F : ℕ) : Prop :=
  F ≤ r.n ∧ 0 < r.a ∧ 0 < r.b ∧ 0 < r.q ∧
    r.n + 1 = 2 ^ r.a * r.q ∧ 2 ^ r.b * r.z + 1 = 3 ^ r.a * r.q ∧
    r.charge < 1 / (r.n : ℝ)

/-- The runs connect their endpoints in the given order from the initial to the terminal state. -/
private def RunChain (z : ℕ) : ℕ → List Run → Prop
  | x, [] => x = z
  | x, r :: rs => x = r.n ∧ RunChain z r.z rs

/-- A path on a concatenation of chunks gives one run per chunk and preserves length and charge totals. -/
private lemma runs_of_affineRows {F : ℕ} (hF : 0 < F) (cs : List Chunk) (x z : ℕ) (L : ℝ)
    (he : ∀ c ∈ cs, 2 ≤ c.2)
    (h : AffineRows (fun n => F ≤ n) x (cs.flatMap chunkWord) z L) :
    ∃ rs : List Run, rs.length = cs.length ∧ RunChain z x rs ∧
      (∀ r ∈ rs, r.Valid F) ∧ (rs.map Run.a).sum = (cs.map (fun c => c.1 + 1)).sum ∧
      (rs.map Run.charge).sum = L := by
  induction cs generalizing x L with
  | nil =>
    obtain ⟨h0, hL⟩ := h
    exact ⟨[], rfl, h0, by simp, rfl, by simpa using hL.symm⟩
  | cons c cs ih =>
    obtain ⟨y, A, C, ha, hc, hL⟩ :=
      (affineRows_append _ x z (chunkWord c) (cs.flatMap chunkWord) L).mp h
    have hcE := he c (by simp)
    have hb : F ≤ x := by
      rcases c with ⟨j, e⟩
      cases j <;>
        simp only [chunkWord, List.replicate_zero, List.replicate_succ,
          List.nil_append, List.cons_append] at ha <;>
        exact ha.1
    obtain ⟨q, hq, hN, hEq⟩ := chunk_cofactor c.1 c.2 x y A hcE ha
    obtain ⟨rs, hlen, hlink, hvalid, hk, hcharge⟩ := ih y C (fun d hd => he d (by simp [hd])) hc
    let r : Run := ⟨x, y, c.1 + 1, c.2 - 1, q, A⟩
    have hvalid_r : r.Valid F :=
      ⟨hb, Nat.succ_pos _, by dsimp [r]; omega, hq, hN, hEq,
        charged_chunk_mass c.1 c.2 x y A (hF.trans_le hb) ha⟩
    refine ⟨r :: rs, by simp [hlen], ⟨rfl, hlink⟩, ?_, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with hu | hu
      · simpa only [hu] using hvalid_r
      · exact hvalid u hu
    · simp [r, hk]
    · simp [r, hcharge, hL]

/-- A divisible positive-gap word gives a nonempty closed list of runs with the word's length and logarithmic gap. -/
private lemma cyclic_runs_of_divisibility (w : List ℕ) {F : ℕ} (hF : 0 < F)
    (hpositive : ∀ a ∈ w, 0 < a) (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ j < w.length, F * (2 ^ w.sum - 3 ^ w.length) ≤
      syracuseAffineConstant (w.rotate j))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    ∃ (rs : List Run) (x : ℕ), 0 < rs.length ∧
      rs.length = (w.filter (fun a => 2 ≤ a)).length ∧ RunChain x x rs ∧
      (∀ r ∈ rs, r.Valid F) ∧ (rs.map Run.a).sum = w.length ∧
      (rs.map Run.charge).sum =
        (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
  have hw : w ≠ [] := by
    rintro rfl
    simp at hgap
  obtain ⟨d, c, cs, hchunks, he, hlen, hcount⟩ := circular_chunks w hpositive hgap
  let v := w.rotate d
  have hv : v ≠ [] := by simpa [v] using hw
  have hvlen : v.length = w.length := List.length_rotate _ _
  have hvsum : v.sum = w.sum := (List.rotate_perm _ _).sum_eq
  have hvg : 3 ^ v.length < 2 ^ v.sum := by simpa only [hvlen, hvsum] using hgap
  have hvd : (2 ^ v.sum - 3 ^ v.length) ∣ syracuseAffineConstant v := by
    simpa only [hvlen, hvsum] using word_rotation_dvd w hw hgap hdiv d
  have hvbase (j : ℕ) : F ≤ stateAt v j := by
    simpa only [v, stateAt, List.rotate_rotate, List.length_rotate, (List.rotate_perm w d).sum_eq]
      using stateAt_lower_bound w F hw hgap hdiv hrotated (d + j)
  obtain ⟨L, hL⟩ := affineRows_of_indexed (fun n => F ≤ n) (stateAt v) v 0
    (fun j _ => by simpa only [Nat.zero_add] using hvbase j)
    (fun j hj => by
      have hh := stateAt_step v hv hvg hvd j hj
      simpa only [List.getD_eq_getElem v 0 hj, Nat.zero_add] using hh)
  have hcycle : AffineRows (fun n => F ≤ n) (stateAt v 0) v (stateAt v 0) L := by
    simpa [stateAt, List.rotate_length] using hL
  have hx : 0 < stateAt v 0 := hF.trans_le (hvbase 0)
  have ht := charged_rows_telescope (stateAt v 0) (stateAt v 0) v L hx hcycle
  have hgapL : L = (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
    rw [ht, hvlen, hvsum]
    ring
  have hc : AffineRows (fun n => F ≤ n) (stateAt v 0)
      ((c :: cs).flatMap chunkWord) (stateAt v 0) L := by
    rw [hchunks]
    exact hcycle
  obtain ⟨rs, hrlen, hlink, hvalid, hk, hcharge⟩ := runs_of_affineRows hF (c :: cs) _ _ L he hc
  have hrpos : 0 < rs.length := by
    rw [hrlen]
    exact Nat.succ_pos _
  exact ⟨rs, stateAt v 0, hrpos, hrlen.trans hcount, hlink, hvalid, hk.trans hlen,
    hcharge.trans hgapL⟩

/-- Express a sum over a list as a sum over its valid indices. -/
private lemma sum_map_eq_sum_range {A : Type} [AddCommMonoid A] {X : Type} [Inhabited X] (ns : List X) (f : X → A) :
    (ns.map f).sum = ∑ i ∈ Finset.range ns.length, f (ns.getD i default) := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simp only [List.map_cons,List.sum_cons,List.getD_cons_zero,List.getD_cons_succ,ih,add_comm]

/-- Indexing a list in range returns one of its entries. -/
private lemma getD_mem_of_lt {X : Type} [Inhabited X] (ns : List X) (i : ℕ) (hi : i < ns.length) :
    ns.getD i default ∈ ns := by
  rw [List.getD_eq_getElem ns default hi]
  exact List.getElem_mem hi

/-- Consecutive runs meet at their shared state, with the final run ending at the designated endpoint. -/
private lemma run_link_at (rs : List Run) (x z : ℕ) (h : RunChain z x rs) :
    ∀ i < rs.length, (rs.getD i default).z =
      if i+1 < rs.length then (rs.getD (i+1) default).n else z := by
  induction rs generalizing x with
  | nil => simp
  | cons r rs ih =>
    intro i hi
    cases i with
    | zero =>
      cases rs with
      | nil => exact h.2
      | cons s ss => exact h.2.1
    | succ i =>
      have hi' : i<rs.length := by simpa using hi
      have hh := ih r.z h.2 i hi'
      have htest : (i+1+1 < (r::rs).length) ↔ i+1<rs.length := by simp
      simpa only [List.getD_cons_succ,htest] using hh

/-- In a nonempty closed list of runs, the final run returns to the first starting state. -/
private lemma run_link_mod (rs : List Run) (x : ℕ) (h : RunChain x x rs) (hn : 0<rs.length) :
    ∀ i < rs.length, (rs.getD i default).z=(rs.getD ((i+1)%rs.length) default).n := by
  intro i hi
  have hh := run_link_at rs x x h i hi
  by_cases hi' : i+1<rs.length
  · rwa [Nat.mod_eq_of_lt hi',if_pos hi'] at *
  · have hl : i+1=rs.length := by omega
    have hfirst : (rs.getD 0 default).n=x := by
      cases rs with
      | nil => simp at hn
      | cons r rs => exact h.1.symm
    rw [hl,Nat.mod_self,hfirst]
    simpa only [if_neg hi'] using hh

/-- Every full-period sum is unchanged when its starting index shifts. -/
private lemma sum_range_periodic {A : Type} [AddCommMonoid A] (f : ℕ → A) (p : ℕ) (hp : 0<p)
    (h : ∀ i, f (i+p)=f i) (t : ℕ) :
    (∑ j ∈ Finset.range p, f (t+j)) = ∑ j ∈ Finset.range p, f j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← ih,Finset.sum_range_succ,Finset.sum_range_succ' (f := fun j => f (t+j))]
    rw [show t+1+k=t+(k+1) by omega,h]
    simp only [Nat.add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show t+1+j=t+(j+1) by omega]

/-- Read the run at an arbitrary index by reducing it modulo the period. -/
private def runAt (rs : List Run) (i : ℕ) : Run :=
  rs.getD (i%rs.length) default

/-- Reading a run is periodic in the number of runs. -/
private lemma runAt_period (rs : List Run) (i : ℕ) : runAt rs (i+rs.length)=runAt rs i := by
  simp [runAt]

/-- Every entry in the periodic extension is valid. -/
private lemma runAt_valid {F : ℕ} (rs : List Run) (hn : 0<rs.length)
    (hgood : ∀ r ∈ rs, Run.Valid r F) (i : ℕ) : Run.Valid (runAt rs i) F :=
  hgood _ (getD_mem_of_lt rs _ (Nat.mod_lt i hn))

/-- The periodic extension preserves adjacency of endpoints. -/
private lemma runAt_link (rs : List Run) (x : ℕ) (hn : 0<rs.length)
    (h : RunChain x x rs) (i : ℕ) : (runAt rs i).z = (runAt rs (i+1)).n := by
  have hh := run_link_mod rs x h hn (i%rs.length) (Nat.mod_lt i hn)
  simpa only [runAt,Nat.mod_add_mod] using hh

/-- A strict pointwise comparison over a nonempty list gives a strict comparison of sums. -/
private lemma sum_map_lt_sum_map {X : Type*} (l : List X) (f g : X→ℝ)
    (hn : l ≠ []) (h : ∀ x ∈ l, f x < g x) : (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => exact False.elim (hn rfl)
  | cons x xs ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      have hhead := h x (by simp)
      have htail : (xs.map f).sum ≤ (xs.map g).sum := by
        by_cases hnil : xs=[]
        · simp [hnil]
        · exact (ih hnil (fun y hy => h y (List.mem_cons_of_mem x hy))).le
      exact add_lt_add_of_lt_of_le hhead htail

/-- Divisibility yields cyclic run equations, the full word length in every run window, and the
strict reciprocal bound on the logarithmic gap (shortcut identities and charge, Theorem 2.2). -/
theorem runs_of_divisibility (w : List ℕ) {F : ℕ} (hF : 0 < F)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i, i < w.length →
      F * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    ∃ (n a b q : ℕ → ℕ),
      let h := (w.filter (fun a => 2 ≤ a)).length
      (∀ i, F ≤ n i ∧ 0 < a i ∧ 0 < b i ∧ 0 < q i ∧
        n i + 1 = 2 ^ a i * q i ∧ 2 ^ b i * n (i + 1) + 1 = 3 ^ a i * q i) ∧
      (∀ i, (∑ j ∈ Finset.range h, a (i + j)) = w.length) ∧
      (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 <
        ∑ i ∈ Finset.range h, 1 / (n i : ℝ) := by
  obtain ⟨rs, x, hpos, hcount, hlink, hvalid, hlength, hcharge⟩ :=
    cyclic_runs_of_divisibility w hF hpositive hgap hrotated hdiv
  have sum_runAt {A : Type} [AddCommMonoid A] (f : Run → A) :
      (∑ i ∈ Finset.range rs.length, f (runAt rs i)) = (rs.map f).sum := by
    rw [sum_map_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    rw [runAt, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
  refine ⟨fun i => (runAt rs i).n, fun i => (runAt rs i).a, fun i => (runAt rs i).b,
    fun i => (runAt rs i).q, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hb, ha, hbpos, hq, hfirst, hsecond, _⟩ := runAt_valid rs hpos hvalid i
    rw [runAt_link rs x hpos hlink i] at hsecond
    exact ⟨hb, ha, hbpos, hq, hfirst, hsecond⟩
  · intro i
    rw [← hcount]
    calc
      _ = ∑ j ∈ Finset.range rs.length, (runAt rs j).a :=
        sum_range_periodic (fun j => (runAt rs j).a) rs.length hpos
          (fun j => congrArg Run.a (runAt_period rs j)) i
      _ = _ := (sum_runAt Run.a).trans hlength
  · rw [← hcount, ← hcharge]
    have hne : rs ≠ [] := List.length_pos_iff.mp hpos
    calc
      _ < (rs.map (fun r => 1 / (r.n : ℝ))).sum :=
        sum_map_lt_sum_map rs Run.charge (fun r => 1 / (r.n : ℝ)) hne
          (fun r hr => (hvalid r hr).2.2.2.2.2.2)
      _ = _ := (sum_runAt (fun r => 1 / (r.n : ℝ))).symm

end SyracuseCapacity

/-!
# Data for the reciprocal mass of a finite shortcut permutation

Each dyadic scale has twenty-four lifts per parity class. The coefficient
`weight` counts an upper bound on the lifts that can reach the lower cutoff.
-/

set_option autoImplicit false

namespace SyracuseDrift

/-- One ordinary Collatz step followed, when necessary, by a division by two. -/
def step (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x + 1) / 2

/-- A finite population above the specified floor permuted by the shortcut. -/
structure Population (S : Finset ℕ) : Prop where
  floor : ∀ x ∈ S, 6148849664 ≤ x
  unit : ∀ x ∈ S, x % 3 ≠ 0
  closed : ∀ x ∈ S, step x ∈ S
  inj : Set.InjOn step (S : Set ℕ)

/-- Count the odd starting states in the first n shortcut steps. -/
def oddCount (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => oddCount x n + (step^[n] x) % 2

/-- Lower endpoint of a dyadic interval, truncated at the given floor. -/
def lower (n : ℕ) : ℕ := max 6148849664 (12 * 2^n)

/-- First lift which the upper affine estimate does not exclude. -/
def cutoff (n a : ℕ) : ℕ := ((lower n + 1) * 2^a - 3^a) / (3^a * 2^a)

/-- At least one lift in every three is a multiple of three. -/
def weight (n a : ℕ) : ℕ :=
  let m := 24 - cutoff n a
  m - m / 3

/-- A weighted binomial row bounding the population of one shell. -/
def shellBound (n : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (n+1), n.choose a * weight n a

/-- A quarter of the reciprocal mass estimate rounded upward to millionths. -/
def rounded (n : ℕ) : ℕ := (250000 * shellBound n + lower n - 1) / lower n

end SyracuseDrift

/-!
# The shortcut population of an affine word

The exact rows give an odd orbit. Expanding each row into its ordinary shortcut
steps produces a finite permutation. Logarithmic telescoping and reciprocal
permutation then bound the affine word's logarithmic gap by its population mass.
-/

set_option autoImplicit false

namespace SyracuseDrift
open SyracuseCapacity (stateAt stateAt_step stateAt_lower_bound)
open scoped BigOperators

/-- The exponent at a cyclic word position. -/
private def letterAt (w : List ℕ) (i : ℕ) : ℕ :=
  w.getD (i % w.length) 0

/-- An affine word whose rotated quotients satisfy the exact positive-exponent rows. -/
private structure WordOrbit (w : List ℕ) : Prop where
  nonempty : w ≠ []
  letter_pos : ∀ i, 0 < letterAt w i
  row : ∀ i, 2 ^ letterAt w i * stateAt w (i + 1) = 3 * stateAt w i + 1

/-- Rotating through a full additional lap leaves the same rotation. -/
private theorem rotate_add_length (w : List ℕ) (i : ℕ) :
    w.rotate (i + w.length) = w.rotate i := by
  rw [← List.rotate_rotate, ← List.length_rotate w i, List.rotate_length]

/-- Reducing a cut modulo the period preserves its quotient. -/
private theorem state_mod (w : List ℕ) (i : ℕ) :
    stateAt w (i % w.length) = stateAt w i := by
  simp only [stateAt, List.rotate_mod]

/-- Advancing after reducing a cut still gives the same next quotient. -/
private theorem state_succ_mod (w : List ℕ) (i : ℕ) :
    stateAt w (i % w.length + 1) = stateAt w (i + 1) := by
  rw [← state_mod w (i % w.length + 1), Nat.mod_add_mod, state_mod]

/-- Divisibility and positivity realize the affine word at every cyclic cut. -/
private theorem word_orbit (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) : WordOrbit w := by
  have hw : w ≠ [] := by
    rintro rfl
    simp at hgap
  have hp := List.length_pos_iff.mpr hw
  refine ⟨hw, ?_, ?_⟩
  · intro i
    rw [letterAt, List.getD_eq_getElem w 0 (Nat.mod_lt i hp)]
    exact hpositive _ (List.getElem_mem (Nat.mod_lt i hp))
  · intro i
    have hr := stateAt_step w hw hgap hdiv (i % w.length) (Nat.mod_lt i hp)
    rw [state_succ_mod, state_mod] at hr
    exact hr

/-- A positive exponent in the outgoing row makes the state odd. -/
private theorem WordOrbit.odd {w : List ℕ} (o : WordOrbit w) (i : ℕ) :
    ¬ 2 ∣ stateAt w i := by
  have hpow : 2 ∣ (2 : ℕ) ^ letterAt w i := by
    simpa only [pow_one] using pow_dvd_pow 2 (Nat.succ_le_of_lt (o.letter_pos i))
  have hrow : 2 ∣ 3 * stateAt w i + 1 := by
    rw [← o.row i]
    exact dvd_mul_of_dvd_left hpow _
  intro hn
  have h₁ := Nat.mod_eq_zero_of_dvd hrow
  have h₂ := Nat.mod_eq_zero_of_dvd hn
  omega

/-- The odd cofactor and exponent of a power-of-two factorization are unique. -/
private theorem odd_factor_unique {a b x y : ℕ} (hx : ¬ 2 ∣ x) (hy : ¬ 2 ∣ y)
    (he : (2 : ℕ) ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  have hx0 : x ≠ 0 := fun hz => hx (hz ▸ dvd_zero 2)
  have hy0 : y ≠ 0 := fun hz => hy (hz ▸ dvd_zero 2)
  have hf := congrArg (fun k : ℕ => k.factorization 2) he
  beta_reduce at hf
  rw [Nat.factorization_mul (by positivity) hx0, Nat.factorization_mul (by positivity) hy0,
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hx,
    Nat.factorization_eq_zero_of_not_dvd hy] at hf
  have hab : a = b := by simpa only [Nat.add_zero] using hf
  refine ⟨hab, Nat.eq_of_mul_eq_mul_left (show 0 < (2 : ℕ) ^ a by positivity) ?_⟩
  simpa only [hab] using he

/-- Equal entry states have equal outgoing exponents and equal succeeding states. -/
private theorem WordOrbit.successor_unique {w : List ℕ} (o : WordOrbit w) {i j : ℕ}
    (he : stateAt w i = stateAt w j) :
    letterAt w i = letterAt w j ∧ stateAt w (i + 1) = stateAt w (j + 1) := by
  apply odd_factor_unique (o.odd (i + 1)) (o.odd (j + 1))
  rw [o.row i, o.row j, he]

/-- Equal states force equality of the words rooted at their cuts. -/
private theorem WordOrbit.rotate_eq {w : List ℕ} (o : WordOrbit w) {i j : ℕ}
    (he : stateAt w i = stateAt w j) : w.rotate i = w.rotate j := by
  have hstate (k : ℕ) : stateAt w (i + k) = stateAt w (j + k) := by
    induction k with
    | zero => simpa only [Nat.add_zero] using he
    | succ k ih =>
      simpa only [Nat.add_assoc] using (o.successor_unique ih).2
  apply List.ext_getElem (by simp only [List.length_rotate])
  intro k _ _
  have hp := List.length_pos_iff.mpr o.nonempty
  have hletter := (o.successor_unique (hstate k)).1
  simp only [letterAt, List.getD_eq_getElem w 0 (Nat.mod_lt _ hp)] at hletter
  simpa only [List.getElem_rotate, Nat.add_comm k i, Nat.add_comm k j] using hletter

/-- Primitivity gives distinct odd states on the cuts in one lap. -/
private theorem WordOrbit.injOn {w : List ℕ} (o : WordOrbit w)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w) :
    Set.InjOn (stateAt w) (Finset.range w.length : Set ℕ) := by
  have hlt (i j : ℕ) (hij : i < j) (hj : j < w.length) (hr : w.rotate i = w.rotate j) : False := by
    have he := congrArg (fun v : List ℕ => v.rotate (w.length - i)) hr
    simp only [List.rotate_rotate] at he
    rw [show i + (w.length - i) = w.length by omega,
      show j + (w.length - i) = (j - i) + w.length by omega,
      List.rotate_length, rotate_add_length] at he
    exact hprimitive (j - i) (by omega) (by omega) he.symm
  intro i hi j hj he
  have hi' : i < w.length := Finset.mem_range.mp hi
  have hj' : j < w.length := Finset.mem_range.mp hj
  have hr := o.rotate_eq he
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (hlt i j hij hj' hr).elim
  · exact hij
  · exact (hlt j i hji hi' hr.symm).elim

/-- Removing one power of two is the shortcut step on an even chain. -/
private theorem step_even_chain (x j : ℕ) : step (2 ^ (j + 1) * x) = 2 ^ j * x := by
  rw [pow_succ', mul_assoc, step]
  have hm : 2 * (2 ^ j * x) % 2 = 0 := by omega
  rw [if_pos hm]
  omega

/-- The first shortcut step lands at the top of the next halving chain. -/
private theorem WordOrbit.first_step {w : List ℕ} (o : WordOrbit w) (i : ℕ) :
    step (stateAt w i) = 2 ^ (letterAt w i - 1) * stateAt w (i + 1) := by
  have hodd : stateAt w i % 2 ≠ 0 := fun h => o.odd i (Nat.dvd_of_mod_eq_zero h)
  have hpow : (2 : ℕ) ^ letterAt w i = 2 * 2 ^ (letterAt w i - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt (o.letter_pos i))]
  rw [step, if_neg hodd, ← o.row i, hpow, mul_assoc]
  omega

/-- Every state on an incoming halving chain is prime to three. -/
private theorem WordOrbit.unit {w : List ℕ} (o : WordOrbit w) (i j : ℕ) :
    (2 ^ j * stateAt w (i + 1)) % 3 ≠ 0 := by
  intro hm
  rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero hm) with hp | hs
  · exact (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow hp)
  · have hrow : 3 ∣ 2 ^ letterAt w i * stateAt w (i + 1) := dvd_mul_of_dvd_right hs _
    rw [o.row i] at hrow
    have hz := Nat.mod_eq_zero_of_dvd hrow
    omega

/-- A primitive divisible word above the floor gives a finite shortcut
permutation containing the distinct odd states of its word positions. -/
theorem word_population (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i : ℕ, i < w.length →
      6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    ∃ S : Finset ℕ, Population S ∧
      Set.InjOn (stateAt w) (Finset.range w.length : Set ℕ) ∧
      ∀ i < w.length, stateAt w i ∈ S ∧ stateAt w i % 2 ≠ 0 := by
  let o := word_orbit w hpositive hgap hdiv
  have hp := List.length_pos_iff.mpr o.nonempty
  have hfloor := stateAt_lower_bound w 6148849664 o.nonempty hgap hdiv hrotated
  let S := (Finset.range w.length).biUnion (fun i =>
    (Finset.range (letterAt w i)).image (fun j => 2 ^ j * stateAt w (i + 1)))
  have hS (x : ℕ) : x ∈ S ↔
      ∃ i < w.length, ∃ j < letterAt w i, 2 ^ j * stateAt w (i + 1) = x := by
    simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  have hmember (i j : ℕ) (hj : j < letterAt w i) : 2 ^ j * stateAt w (i + 1) ∈ S := by
    have he : letterAt w (i % w.length) = letterAt w i := by
      simp only [letterAt, Nat.mod_mod]
    exact (hS _).mpr ⟨i % w.length, Nat.mod_lt _ hp, j, by rwa [he], by rw [state_succ_mod]⟩
  have hodd_member (i : ℕ) : stateAt w i ∈ S := by
    have hm := hmember (i + w.length - 1) 0 (o.letter_pos _)
    have hi : i + w.length - 1 + 1 = i + w.length := by omega
    simpa only [pow_zero, one_mul, hi, stateAt, rotate_add_length] using hm
  have hclosed : Set.MapsTo step (S : Set ℕ) (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, _, j, hj, rfl⟩ := (hS x).mp hx
    cases j with
    | zero =>
      rw [pow_zero, one_mul, o.first_step]
      exact hmember (i + 1) (letterAt w (i + 1) - 1)
        (by have := o.letter_pos (i + 1); omega)
    | succ j =>
      rw [step_even_chain]
      exact hmember i j (by omega)
  have hsurj : Set.SurjOn step (S : Set ℕ) (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, _, j, hj, rfl⟩ := (hS x).mp hx
    by_cases hsucc : j + 1 < letterAt w i
    · exact ⟨_, hmember i (j + 1) hsucc, step_even_chain _ _⟩
    · have he : letterAt w i - 1 = j := by omega
      exact ⟨stateAt w i, hodd_member i, by rw [o.first_step, he]⟩
  have hinj := ((S.finite_toSet.surjOn_iff_bijOn_of_mapsTo hclosed).mp hsurj).injOn
  refine ⟨S, ⟨?_, ?_, hclosed, hinj⟩, o.injOn hprimitive, ?_⟩
  · intro x hx
    obtain ⟨i, _, j, _, rfl⟩ := (hS x).mp hx
    exact (hfloor (i + 1)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  · intro x hx
    obtain ⟨i, _, j, _, rfl⟩ := (hS x).mp hx
    exact o.unit i j
  · intro i _
    exact ⟨hodd_member i, fun h => o.odd i (Nat.dvd_of_mod_eq_zero h)⟩

/-- The logarithmic charge at an odd state. -/
private noncomputable def charge (x : ℕ) : ℝ :=
  Real.log (1 + 1 / (3 * (x : ℝ)))

/-- A single affine row writes the logarithmic charge as a power gap and an endpoint difference. -/
private theorem charge_row {x y e : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : 2 ^ e * y = 3 * x + 1) :
    charge x = (e : ℝ) * Real.log 2 - Real.log 3 + (Real.log y - Real.log x) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hrow : (2 : ℝ) ^ e * (y : ℝ) = 3 * (x : ℝ) + 1 := by exact_mod_cast he
  have hid : 1 + 1 / (3 * (x : ℝ)) = (2 ^ e * (y : ℝ)) / (3 * (x : ℝ)) := by
    rw [hrow]
    field_simp
  rw [charge, hid, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) hyR.ne', Real.log_pow,
    Real.log_mul (by norm_num) hxR.ne']
  ring

/-- Summing the letters indexed through a full lap gives the word's letter sum. -/
private theorem letter_sum (w : List ℕ) : ∑ i ∈ Finset.range w.length, letterAt w i = w.sum := by
  have h : (∑ i ∈ Finset.range w.length, w.getD i 0) = w.sum := by
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons, ih, add_comm]
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  rw [letterAt, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]

/-- One lap telescopes the individual row charges to the full logarithmic gap. -/
private theorem WordOrbit.charge_sum {w : List ℕ} (o : WordOrbit w) :
    (∑ i ∈ Finset.range w.length, charge (stateAt w i)) =
      (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
  let f (i : ℕ) := Real.log (stateAt w i : ℝ)
  have hdiff (m : ℕ) : (∑ i ∈ Finset.range m, (f (i + 1) - f i)) = f m - f 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hlast : f w.length = f 0 := by
    dsimp only [f]
    simp only [stateAt, List.rotate_length, List.rotate_zero]
  have hsum : (∑ i ∈ Finset.range w.length, (letterAt w i : ℝ)) = (w.sum : ℝ) := by
    exact_mod_cast letter_sum w
  have hpos (i : ℕ) : 0 < stateAt w i :=
    Nat.pos_of_ne_zero (fun hz => o.odd i (hz ▸ dvd_zero 2))
  calc
    _ = ∑ i ∈ Finset.range w.length,
        ((letterAt w i : ℝ) * Real.log 2 - Real.log 3 + (f (i + 1) - f i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact charge_row (hpos i) (hpos (i + 1)) (o.row i)
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, hdiff, hlast, sub_self, add_zero]

/-- The loss of reciprocal mass relative to two copies of the starting reciprocal. -/
private noncomputable def reciprocalLoss (x : ℕ) : ℝ :=
  2 / (x : ℝ) - 1 / (step x : ℝ)

/-- Reciprocal loss is nonnegative and at an odd source bounds four times the logarithmic charge. -/
private theorem reciprocal_loss (x : ℕ) (hx : 0 < x) :
    0 ≤ reciprocalLoss x ∧ (x % 2 ≠ 0 → 4 * charge x ≤ reciprocalLoss x) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  by_cases he : x % 2 = 0
  · have hs : 2 * step x = x := by
      rw [step, if_pos he]
      omega
    have hsR : 2 * (step x : ℝ) = (x : ℝ) := by exact_mod_cast hs
    have hyR : (0 : ℝ) < step x := by linarith only [hsR, hxR]
    have hInv : 1 / (step x : ℝ) = 2 / (x : ℝ) :=
      (div_eq_div_iff hyR.ne' hxR.ne').mpr (by linarith only [hsR])
    refine ⟨?_, fun ho => (ho he).elim⟩
    simp only [reciprocalLoss, hInv, sub_self, le_refl]
  · have hs : 2 * step x = 3 * x + 1 := by
      rw [step, if_neg he]
      omega
    have hsR : 2 * (step x : ℝ) = 3 * (x : ℝ) + 1 := by exact_mod_cast hs
    have hyR : (0 : ℝ) < step x := by linarith only [hsR, hxR]
    have hInv : 1 / (step x : ℝ) ≤ 2 * (1 / (3 * (x : ℝ))) := by
      rw [← mul_div_assoc, mul_one]
      apply (div_le_div_iff₀ hyR (by positivity)).mpr
      linarith only [hsR]
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (3 * (x : ℝ)) by positivity)
    have hcharge : 0 ≤ charge x := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hscale : 2 / (x : ℝ) = 6 * (1 / (3 * (x : ℝ))) := by
      rw [← mul_div_assoc, mul_one]
      field_simp
      norm_num
    have hle : 4 * charge x ≤ reciprocalLoss x := by
      unfold charge reciprocalLoss
      linarith only [hlog, hInv, hscale]
    exact ⟨(mul_nonneg (by norm_num) hcharge).trans hle, fun _ => hle⟩

/-- The reciprocal losses of a finite shortcut permutation sum to its reciprocal mass. -/
private theorem population_loss {S : Finset ℕ} (hS : Population S) :
    (∑ x ∈ S, reciprocalLoss x) = ∑ x ∈ S, 1 / (x : ℝ) := by
  have hsub : S.image step ⊆ S := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hS.closed y hy
  have hcard : S.card ≤ (S.image step).card :=
    (Finset.card_image_of_injOn hS.inj).ge
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hperm : (∑ x ∈ S, 1 / (step x : ℝ)) = ∑ x ∈ S, 1 / (x : ℝ) := by
    calc
      _ = ∑ y ∈ S.image step, 1 / (y : ℝ) := (Finset.sum_image hS.inj).symm
      _ = _ := by rw [heq]
  have hscale : (∑ x ∈ S, 2 / (x : ℝ)) = 2 * ∑ x ∈ S, 1 / (x : ℝ) := by
    simp only [div_eq_mul_inv, one_mul, Finset.mul_sum]
  simp only [reciprocalLoss, Finset.sum_sub_distrib, hperm, hscale]
  ring

/-- Four times the affine word's logarithmic gap is bounded by the reciprocal
mass of its ordinary shortcut population. -/
theorem word_mass (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i : ℕ, i < w.length →
      6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    ∃ S : Finset ℕ, Population S ∧
      4 * ((w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3) ≤
        ∑ x ∈ S, 1 / (x : ℝ) := by
  obtain ⟨S, hS, hinj, hmember⟩ := word_population w hpositive hprimitive hgap hrotated hdiv
  have hsub : (Finset.range w.length).image (stateAt w) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (hmember i (Finset.mem_range.mp hi)).1
  have hpos {x : ℕ} (hx : x ∈ S) : 0 < x :=
    (by decide : 0 < 6148849664).trans_le (hS.floor x hx)
  refine ⟨S, hS, ?_⟩
  calc
    _ = ∑ i ∈ Finset.range w.length, 4 * charge (stateAt w i) := by
      rw [← Finset.mul_sum, (word_orbit w hpositive hgap hdiv).charge_sum]
    _ ≤ ∑ i ∈ Finset.range w.length, reciprocalLoss (stateAt w i) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hm, ho⟩ := hmember i (Finset.mem_range.mp hi)
      exact (reciprocal_loss _ (hpos hm)).2 ho
    _ = ∑ x ∈ (Finset.range w.length).image (stateAt w), reciprocalLoss x :=
      (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ S, reciprocalLoss x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => (reciprocal_loss x (hpos hx)).1)
    _ = _ := population_loss hS

end SyracuseDrift

/-!
# Lifting shortcut parity prefixes

A dyadic lift preserves the parities before the end of a prefix. Its next
parity is controlled by the odd endpoint increment, producing Pascal's rule.
-/

set_option autoImplicit false

namespace SyracuseDrift

/-- Adding an even amount preserves the branch and scales the resulting shift. -/
private theorem step_add_even (x j : ℕ) :
    step (x + 2 * j) = step x + (if x % 2 = 0 then j else 3 * j) := by
  have hparity : (x + 2 * j) % 2 = x % 2 := by omega
  simp only [step, hparity]
  split <;> omega

/-- At a dyadic lift the prefix count is constant and the endpoint increases by an odd power. -/
theorem oddCount_lift (x j n : ℕ) :
    oddCount (x + j * 2 ^ n) n = oddCount x n ∧
    step^[n] (x + j * 2 ^ n) = step^[n] x + j * 3 ^ (oddCount x n) := by
  induction n generalizing j with
  | zero => simp only [oddCount, pow_zero, mul_one, Function.iterate_zero_apply, and_self]
  | succ n ih =>
    have hindex : x + j * 2 ^ (n + 1) = x + (2 * j) * 2 ^ n := by rw [pow_succ]; ring
    rw [hindex]
    obtain ⟨hcount, hiterate⟩ := ih (2 * j)
    rw [show (2 * j) * 3 ^ oddCount x n = 2 * (j * 3 ^ oddCount x n) by ring] at hiterate
    have hparity : (step^[n] (x + (2 * j) * 2 ^ n)) % 2 = (step^[n] x) % 2 := by
      rw [hiterate]
      omega
    rw [oddCount, oddCount, hcount, hparity]
    refine ⟨rfl, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hiterate, step_add_even]
    by_cases heven : (step^[n] x) % 2 = 0
    · rw [if_pos heven, heven, Nat.add_zero]
    · have hodd : (step^[n] x) % 2 = 1 := by omega
      rw [if_neg heven, hodd, pow_succ]
      ring

/-- A pair of lifts of one residue supplies both next parity possibilities. -/
private theorem oddCount_pair (n x : ℕ) (f : ℕ → ℕ) :
    f (oddCount x (n + 1)) + f (oddCount (2 ^ n + x) (n + 1)) =
    f (oddCount x n) + f (oddCount x n + 1) := by
  obtain ⟨hc, hs⟩ := oddCount_lift x 1 n
  rw [one_mul, Nat.add_comm x] at hc hs
  have hpow : (3 : ℕ) ^ oddCount x n % 2 = 1 :=
    Nat.odd_iff.mp ((by decide : Odd (3 : ℕ)).pow)
  have hp : (step^[n] (2 ^ n + x)) % 2 = 1 - (step^[n] x) % 2 := by
    rw [hs]
    omega
  rw [oddCount, oddCount, hc, hp]
  by_cases heven : (step^[n] x) % 2 = 0
  · simp only [heven, Nat.add_zero, Nat.sub_zero]
  · have hodd : (step^[n] x) % 2 = 1 := by omega
    rw [hodd, Nat.sub_self, Nat.add_zero]
    exact add_comm _ _

/-- Pascal's rule for any weights on the number of odd steps. -/
private theorem binomial_row_succ (n : ℕ) (f : ℕ → ℕ) :
    (∑ a ∈ Finset.range (n + 1), n.choose a * (f a + f (a + 1))) =
    ∑ a ∈ Finset.range (n + 2), (n + 1).choose a * f a := by
  have hzero : n.choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hshift : f 0 + (∑ a ∈ Finset.range (n + 1), n.choose (a + 1) * f (a + 1)) =
      ∑ a ∈ Finset.range (n + 1), n.choose a * f a := by
    calc
      _ = ∑ a ∈ Finset.range (n + 2), n.choose a * f a := by
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, one_mul, add_comm]
      _ = _ := by rw [Finset.sum_range_succ, hzero, zero_mul, add_zero]
  simp only [mul_add, Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_mul, Nat.choose_succ_succ, add_mul, Finset.sum_add_distrib]
  rw [← hshift]
  ac_rfl

/-- The weighted sum over dyadic residues is its corresponding weighted binomial row. -/
theorem sum_oddCount (n : ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ Finset.range (2 ^ n), f (oddCount x n)) =
    ∑ a ∈ Finset.range (n + 1), n.choose a * f a := by
  induction n generalizing f with
  | zero => simp [oddCount]
  | succ n ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
    calc
      _ = ∑ x ∈ Finset.range (2 ^ n), (f (oddCount x n) + f (oddCount x n + 1)) := by
        exact Finset.sum_congr rfl (fun x _ => oddCount_pair n x f)
      _ = ∑ a ∈ Finset.range (n + 1), n.choose a * (f a + f (a + 1)) :=
        ih (fun a => f a + f (a + 1))
      _ = _ := binomial_row_succ n f

end SyracuseDrift

/-!
# Counting lifts that reach the lower cutoff

An affine bound excludes an initial segment of each parity class. Among the
remaining lifts three consecutive positions supply at most two eligible starts.
-/

set_option autoImplicit false

namespace SyracuseDrift

/-- A prefix contains at most one odd source per step. -/
private theorem oddCount_le_length (x n : ℕ) : oddCount x n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [oddCount]
    have hp := Nat.mod_lt (step^[n] x) (by decide : 0 < 2)
    omega

/-- An affine upper bound keeping track of the number of odd steps. -/
private theorem iterate_affine_bound (x n : ℕ) :
    2 ^ n * (step^[n] x + 1) ≤ 3 ^ oddCount x n * (x + 2 ^ (n - oddCount x n)) := by
  induction n with
  | zero => simp only [pow_zero, Function.iterate_zero_apply, one_mul, oddCount, Nat.sub_zero, le_refl]
  | succ n ih =>
    let a := oddCount x n
    let z := step^[n] x
    have ha : a ≤ n := oddCount_le_length x n
    change 2 ^ n * (z + 1) ≤ 3 ^ a * (x + 2 ^ (n - a)) at ih
    rw [Function.iterate_succ_apply', oddCount]
    change 2 ^ (n + 1) * (step z + 1) ≤ 3 ^ (a + z % 2) * (x + 2 ^ (n + 1 - (a + z % 2)))
    by_cases heven : z % 2 = 0
    · have hz : 2 * (step z + 1) = z + 2 := by
        simp only [step, if_pos heven]
        omega
      have hpow : (2 : ℕ) ^ n ≤ 3 ^ a * 2 ^ (n - a) := by
        have h := Nat.mul_le_mul_right (2 ^ (n - a)) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) a)
        rwa [← pow_add, Nat.add_sub_of_le ha] at h
      simp only [heven, Nat.add_zero]
      rw [show n + 1 - a = n - a + 1 by omega]
      calc
        _ = 2 ^ n * (z + 1) + 2 ^ n := by rw [pow_succ (2 : ℕ) n, mul_assoc, hz]; ring
        _ ≤ 3 ^ a * (x + 2 ^ (n - a)) + 3 ^ a * 2 ^ (n - a) := add_le_add ih hpow
        _ = _ := by rw [pow_succ (2 : ℕ) (n - a)]; ring
    · have hodd : z % 2 = 1 := by omega
      have hz : 2 * (step z + 1) = 3 * (z + 1) := by
        simp only [step, if_neg heven]
        omega
      rw [hodd, show n + 1 - (a + 1) = n - a by omega]
      calc
        _ = 3 * (2 ^ n * (z + 1)) := by rw [pow_succ (2 : ℕ) n, mul_assoc, hz]; ring
        _ ≤ 3 * (3 ^ a * (x + 2 ^ (n - a))) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ (3 : ℕ) a]; ring

/-- An eligible lift lies beyond the cutoff determined by its parity count. -/
private theorem cutoff_le_lift {n u j : ℕ} (hu : u < 2 ^ n)
    (h : lower n ≤ step^[n] (u + j * 2 ^ n)) : cutoff n (oddCount u n) ≤ j := by
  let x := u + j * 2 ^ n
  let a := oddCount x n
  let b := n - a
  have ha : a ≤ n := oddCount_le_length x n
  have he : a = oddCount u n := (oddCount_lift u j n).1
  have hsplit : (2 : ℕ) ^ n = 2 ^ a * 2 ^ b := by rw [← pow_add, Nat.add_sub_of_le ha]
  have hx : x + 2 ^ b < (j + 1) * 2 ^ n + 2 ^ b := by
    calc
      _ < 2 ^ n + j * 2 ^ n + 2 ^ b := Nat.add_lt_add_right (Nat.add_lt_add_right hu _) _
      _ = _ := by ring
  have hstrict : ((lower n + 1) * 2 ^ a) * 2 ^ b <
      (3 ^ a * ((j + 1) * 2 ^ a + 1)) * 2 ^ b := by
    calc
      _ = 2 ^ n * (lower n + 1) := by rw [hsplit]; ring
      _ ≤ 2 ^ n * (step^[n] x + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ h)
      _ ≤ 3 ^ a * (x + 2 ^ b) := iterate_affine_bound x n
      _ < 3 ^ a * ((j + 1) * 2 ^ n + 2 ^ b) := Nat.mul_lt_mul_of_pos_left hx (by positivity)
      _ = _ := by rw [hsplit]; ring
  have hcan : (lower n + 1) * 2 ^ a < 3 ^ a * ((j + 1) * 2 ^ a + 1) := by
    by_contra! hreverse
    exact (not_lt_of_ge (Nat.mul_le_mul_right _ hreverse)) hstrict
  have hrow : 3 ^ a * ((j + 1) * 2 ^ a + 1) = (j + 1) * (3 ^ a * 2 ^ a) + 3 ^ a := by ring
  rw [hrow] at hcan
  rw [← he]
  unfold cutoff
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  have hsub {A C D : ℕ} (hD : 0 < D) (hA : A < D + C) : A - C < D := by omega
  exact hsub (by positivity) hcan

/-- The indicator that a lift is prime to three. -/
private def unitScore (x : ℕ) : ℕ := if x % 3 ≠ 0 then 1 else 0

/-- One position in a group of three consecutive lifts is a multiple of three. -/
private theorem unitScore_three {x M : ℕ} (hM : M % 3 ≠ 0) :
    unitScore x + unitScore (x + M) + unitScore (x + 2 * M) = 2 := by
  have h₂ : (x + 2 * M) % 3 = (x % 3 + 2 * (M % 3)) % 3 := by
    rw [Nat.add_mod x (2 * M), Nat.mul_mod 2 M, show 2 % 3 = 2 by decide, Nat.add_mod_mod]
  simp only [unitScore, Nat.add_mod x M 3, h₂]
  have hxlt := Nat.mod_lt x (by decide : 0 < 3)
  have hMlt := Nat.mod_lt M (by decide : 0 < 3)
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hm : M % 3 = 1 ∨ M % 3 = 2 := by omega
  rcases hx with hx | hx | hx <;> rcases hm with hm | hm <;> norm_num [hx, hm]

/-- A block of consecutive lifts contains at least one multiple of three per full triple. -/
private theorem sum_unitScore (M x m : ℕ) (hM : M % 3 ≠ 0) :
    (∑ j ∈ Finset.range m, unitScore (x + j * M)) ≤ m - m / 3 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 3
    · rw [Nat.div_eq_of_lt hm, Nat.sub_zero]
      calc
        _ ≤ ∑ _j ∈ Finset.range m, (1 : ℕ) := by
          apply Finset.sum_le_sum
          intro j _
          unfold unitScore
          split <;> decide
        _ = _ := by simp
    · let b := m - 3
      have he : m = b + 3 := by dsimp [b]; omega
      have hsum : (∑ j ∈ Finset.range 3, unitScore (x + (b + j) * M)) = 2 := by
        have h₁ : x + (b + 1) * M = (x + b * M) + M := by ring
        have h₂ : x + (b + 2) * M = (x + b * M) + 2 * M := by ring
        simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero, h₁, h₂]
          using unitScore_three (x := x + b * M) hM
      have hi := ih b (by dsimp [b]; omega)
      conv_lhs => rw [he, Finset.sum_range_add, hsum]
      omega

/-- Powers of two are units modulo three. -/
private theorem two_pow_mod_three_ne_zero (n : ℕ) : (2 : ℕ) ^ n % 3 ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, show 2 % 3 = 2 by decide]
    have hr := Nat.mod_lt ((2 : ℕ) ^ n) (by decide : 0 < 3)
    omega

/-- The suffix from the cutoff to the last possible lift is bounded by its triple count. -/
private theorem eligible_suffix (M u d : ℕ) (hM : M % 3 ≠ 0) :
    (∑ j ∈ Finset.range 24, if d ≤ j ∧ (u + j * M) % 3 ≠ 0 then 1 else 0) ≤
      (24 - d) - (24 - d) / 3 := by
  let b := min 24 d
  have he : 24 = b + (24 - d) := by dsimp [b]; omega
  have hlo : (∑ j ∈ Finset.range b, if d ≤ j ∧ (u + j * M) % 3 ≠ 0 then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjb := Finset.mem_range.mp hj
    exact if_neg (fun h => (not_lt_of_ge ((min_le_right 24 d).trans h.1)) hjb)
  conv_lhs => rw [he, Finset.sum_range_add, hlo, zero_add]
  refine (Finset.sum_le_sum ?_).trans (sum_unitScore M (u + b * M) (24 - d) hM)
  intro j _
  have hindex : u + (b + j) * M = (u + b * M) + j * M := by ring
  rw [hindex]
  unfold unitScore
  split_ifs <;> omega

/-- Split a range into blocks and index each number by its residue and lift. -/
private theorem sum_range_blocks (M k : ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ Finset.range (k * M), f x) =
    ∑ j ∈ Finset.range k, ∑ u ∈ Finset.range M, f (u + j * M) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    simp only [Nat.add_comm (k * M)]

/-- The weighted binomial row bounds all eligible starts in the shell comparison range. -/
theorem lift_count (n : ℕ) :
    ((Finset.range (24 * 2 ^ n)).filter (fun x => x % 3 ≠ 0 ∧ lower n ≤ step^[n] x)).card ≤
      shellBound n := by
  rw [Finset.card_filter, sum_range_blocks, Finset.sum_comm]
  calc
    _ ≤ ∑ u ∈ Finset.range (2 ^ n), weight n (oddCount u n) := by
      apply Finset.sum_le_sum
      intro u hu
      have hlt := Finset.mem_range.mp hu
      refine (Finset.sum_le_sum ?_).trans
        (eligible_suffix (2 ^ n) u (cutoff n (oddCount u n)) (two_pow_mod_three_ne_zero n))
      intro j _
      split_ifs with hgood heligible
      · exact le_rfl
      · exact False.elim (heligible ⟨cutoff_le_lift hlt hgood.2, hgood.1⟩)
      · exact Nat.zero_le _
      · exact le_rfl
    _ = shellBound n := sum_oddCount n (weight n)

end SyracuseDrift

/-!
# The finite part of the reciprocal-mass bound

Binomial coefficients are propagated from the left edge of each row by
exact division. This gives a computable counterpart of the weighted sum.
-/

namespace SyracuseDrift

/-- Sum the next `k` weights, starting with coefficient `c` at index `a`. -/
private def rowSum (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, c => c * weight n a + rowSum n k (a + 1) (c * (n - a) / (a + 1))

/-- Advancing the coefficient preserves the binomial row. -/
private theorem next_choose (n a : ℕ) :
    n.choose a * (n - a) / (a + 1) = n.choose (a + 1) := by
  rw [← Nat.choose_succ_right_eq]
  exact Nat.mul_div_cancel _ (Nat.succ_pos a)

/-- The recursive sum counts exactly the indicated interval of the row. -/
private theorem rowSum_eq (n k a : ℕ) :
    rowSum n k a (n.choose a) =
      ∑ i ∈ Finset.range k, n.choose (a + i) * weight n (a + i) := by
  induction k generalizing a with
  | zero => simp [rowSum]
  | succ k ih =>
    rw [rowSum, next_choose, ih, Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [Nat.add_comm (n.choose a * weight n a)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show a + 1 + i = a + (i + 1) by omega]

/-- Evaluate the upward rounding of one shell using the recursive row sum. -/
private def roundedRow (n : ℕ) : ℕ :=
  (250000 * rowSum n (n + 1) 0 1 + lower n - 1) / lower n

private theorem roundedRow_eq (n : ℕ) : roundedRow n = rounded n := by
  have h := rowSum_eq n (n + 1) 0
  simp only [Nat.choose_zero_right, Nat.zero_add] at h
  simp only [roundedRow, rounded, shellBound, h]

/-- Sum the first `k` rounded shells beginning at scale (28). -/
private def roundedTotal : ℕ → ℕ
  | 0 => 0
  | k + 1 => roundedTotal k + roundedRow (28 + k)

private theorem roundedTotal_eq (k : ℕ) :
    roundedTotal k = ∑ i ∈ Finset.range k, rounded (28 + i) := by
  induction k with
  | zero => simp [roundedTotal]
  | succ k ih => rw [roundedTotal, ih, roundedRow_eq, Finset.sum_range_succ]

/-- The first 180 contributions sum to 649878 millionths. -/
theorem finite_sum : (∑ i ∈ Finset.range 180, rounded (28 + i)) = 649878 := by
  rw [← roundedTotal_eq]
  decide +kernel

/-- The finite rounded contribution is bounded by 649878 millionths. -/
theorem finite_bound : (∑ i ∈ Finset.range 180, rounded (28 + i)) ≤ 649878 :=
  finite_sum.le

end SyracuseDrift

/-!
# Summing the large-scale contributions

A nonzero lift weight forces an inequality between two integer powers.
Squaring two rational bounds converts it to a binomial estimate at a
single positive argument. The resulting geometric majorant is uniform.
-/

set_option autoImplicit false

namespace SyracuseDrift

open Finset

/-- The lower endpoint is positive even in the initial truncated interval. -/
lemma lower_pos (n : ℕ) : 0 < lower n :=
  lt_of_lt_of_le (by decide : 0 < 6148849664) (le_max_left _ _)

/-- Retaining any lift forces a large enough odd count. -/
private lemma powers_of_weight {n a : ℕ} (hw : weight n a ≠ 0) :
    12 * 2^n ≤ 25 * 3^a := by
  have hd : cutoff n a < 24 := by
    unfold weight at hw
    dsimp only at hw
    omega
  unfold cutoff at hd
  have ht := (Nat.div_lt_iff_lt_mul (by positivity)).mp hd
  have h3 : 3^a ≤ 3^a * 2^a := Nat.le_mul_of_pos_right _ (by positivity)
  have hsmall : (lower n + 1) * 2^a ≤ 25 * (3^a * 2^a) := by omega
  have hy : lower n + 1 ≤ 25 * 3^a := by
    rw [← mul_assoc] at hsmall
    exact Nat.le_of_mul_le_mul_right hsmall (by positivity)
  exact le_trans (le_max_right _ _) ((Nat.le_succ (lower n)).trans hy)

/-- A rational comparison obtained by squaring, with no real powers. -/
private lemma tilted_power {n a : ℕ} (h : 12 * 2^n ≤ 25 * 3^a) :
    (1414/1000:ℝ)^n ≤ 3/2 * (1733/1000:ℝ)^a := by
  have hreal : 12 * (2:ℝ)^n ≤ 25 * (3:ℝ)^a := by exact_mod_cast h
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2, Nat.mul_comm a 2, pow_mul, pow_mul]
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (1414/1000:ℝ)^2)
    (show (1414/1000:ℝ)^2 ≤ 2 by norm_num) n
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3)
    (show (3:ℝ) ≤ (1733/1000:ℝ)^2 by norm_num) a
  linarith only [hreal, h₂, h₃, show (0:ℝ) ≤ 3^a by positivity]

/-- Each residue has at most sixteen unit lifts, and a surviving residue
absorbs an extra factor of three halves in the tilted estimate. -/
private lemma tilted_weight (n a : ℕ) :
    (1414/1000:ℝ)^n * weight n a ≤ 24 * (1733/1000:ℝ)^a := by
  by_cases hw : weight n a = 0
  · rw [hw, Nat.cast_zero, mul_zero]
    positivity
  have h16 : weight n a ≤ 16 := by
    unfold weight
    dsimp only
    omega
  have hbound : (weight n a : ℝ) ≤ 16 := by exact_mod_cast h16
  calc
    _ ≤ (3/2 * (1733/1000:ℝ)^a) * 16 :=
      mul_le_mul (tilted_power (powers_of_weight hw)) hbound (by positivity) (by positivity)
    _ = _ := by ring

/-- Summing the weighted row at a fixed positive argument gives a single power. -/
lemma tilted_sum (n : ℕ) :
    (1414/1000:ℝ)^n * shellBound n ≤ 24 * (1733/1000 + 1:ℝ)^n := by
  unfold shellBound
  rw [Nat.cast_sum, add_pow (1733/1000:ℝ) 1, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [Nat.cast_mul, one_pow, mul_one]
  convert mul_le_mul_of_nonneg_right (tilted_weight n a)
    (show 0 ≤ (n.choose a:ℝ) by positivity) using 1 <;> ring

/-- The scaled reciprocal contribution of one shell. -/
noncomputable def contribution (n : ℕ) : ℝ := (shellBound n:ℝ) / (4 * lower n)

/-- A common geometric upper bound for the entire tail. -/
theorem tail_term (n : ℕ) :
    contribution n ≤ 1/2 * (967/1000:ℝ)^n := by
  have hy : 12 * (2:ℝ)^n ≤ (lower n:ℝ) := by
    exact_mod_cast (show 12 * 2^n ≤ lower n from le_max_right _ _)
  have hpos : 0 < (lower n:ℝ) := by exact_mod_cast lower_pos n
  have hbase : (1733/1000 + 1:ℝ) ≤ 1414/1000 * 2 * (967/1000) := by norm_num
  unfold contribution
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1414/1000:ℝ)^n)
  calc
    _ ≤ 24 * (1733/1000 + 1:ℝ)^n := tilted_sum n
    _ ≤ 24 * (1414/1000 * 2 * (967/1000):ℝ)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase n) (by positivity)
    _ = (1414/1000:ℝ)^n * (1/2 * (967/1000:ℝ)^n * (4 * (12 * 2^n))) := by
      rw [mul_pow, mul_pow]
      ring
    _ ≤ _ := by gcongr

/-- The majorant from index 208 costs at most 14099 millionths. -/
theorem geometric_tail (k : ℕ) :
    ∑ i ∈ range k, contribution (208+i) ≤ (14099/1000000:ℝ) := by
  let r := (967/1000:ℝ)
  have hr : 0 < r := by unfold r; norm_num
  have hs : (∑ i ∈ range k, r^i) ≤ 1000/33 := by
    have h := geom_sum_mul_neg r k
    have hsub : 1 - r = 33/1000 := by unfold r; norm_num
    rw [hsub] at h
    linarith only [h, show 0 ≤ r^k by positivity]
  calc
    _ ≤ ∑ i ∈ range k, 1/2 * r^(208+i) := sum_le_sum fun i _ => tail_term (208+i)
    _ = 1/2 * r^208 * ∑ i ∈ range k, r^i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add, mul_assoc]
    _ ≤ 1/2 * r^208 * (1000/33) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by unfold r; norm_num

end SyracuseDrift

/-!
# A uniform bound for any finite string of consecutive shells

Round the first 180 terms upwards, then sum the geometric majorant.
-/

set_option autoImplicit false

namespace SyracuseDrift

open Finset

/-- Rounding up after multiplication by one million bounds the original term. -/
lemma contribution_le_rounded (n : ℕ) :
    contribution n ≤ (rounded n:ℝ) / 1000000 := by
  have hpos := lower_pos n
  have hceil : 250000 * shellBound n ≤ rounded n * lower n := by
    have hd := Nat.div_lt_iff_lt_mul hpos |>.mp (show
      (250000 * shellBound n + lower n - 1) / lower n < rounded n + 1
      from Nat.lt_succ_self _)
    rw [Nat.add_mul, one_mul] at hd
    omega
  have hreal : 250000 * (shellBound n:ℝ) ≤ (rounded n:ℝ) * lower n := by
    exact_mod_cast hceil
  have hr : 0 < (lower n:ℝ) := by exact_mod_cast hpos
  unfold contribution
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  linarith only [hreal]

/-- A bound for a whole initial interval suffices after rounding each term separately. -/
lemma initial_bound
    (hfinite : (∑ i ∈ range 180, rounded (28+i)) ≤ 649878) :
    ∑ i ∈ range 180, contribution (28+i) ≤ (649878/1000000:ℝ) := by
  calc
    _ ≤ ∑ i ∈ range 180, (rounded (28+i):ℝ) / 1000000 :=
      Finset.sum_le_sum fun i _ => contribution_le_rounded _
    _ = ((∑ i ∈ range 180, rounded (28+i):ℕ):ℝ) / 1000000 := by
      rw [← Finset.sum_div, Nat.cast_sum]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hfinite) (by norm_num)

/-- The total bound has positive slack for every finite population. -/
theorem aggregate
    (hfinite : (∑ i ∈ range 180, rounded (28+i)) ≤ 649878) (k : ℕ) :
    ∑ i ∈ range (180+k), contribution (28+i) < (2/3:ℝ) := by
  rw [Finset.sum_range_add]
  have h := geometric_tail k
  simp only [← Nat.add_assoc]
  have h28 : 28 + 180 = 208 := by decide
  rw [h28]
  exact lt_of_le_of_lt (add_le_add (initial_bound hfinite) h) (by norm_num)

end SyracuseDrift

/-!
# Cancellation in the actual periodic population

Inject contracting starts below the upper threshold into the population
below the lower threshold. Only exceptional lifts can increase the count.
-/

set_option autoImplicit false

namespace SyracuseDrift

open Finset

/-- The part of the population below the lower endpoint. -/
def below (S : Finset ℕ) (n : ℕ) : Finset ℕ := S.filter fun x => x < lower n

/-- The threshold after the first shell is the full dyadic endpoint. -/
lemma lower_succ {n : ℕ} (hn : 28 ≤ n) : lower (n+1) = 24 * 2^n := by
  have h : (2:ℕ)^28 ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
  unfold lower
  rw [pow_succ]
  norm_num at h
  omega

/-- Even at the truncated shell, the next endpoint is at least the current one. -/
lemma lower_mono (n : ℕ) : lower n ≤ lower (n+1) := by
  unfold lower
  rw [pow_succ]
  omega

/-- Splitting the larger prefix by its lower cutoff recovers the preceding prefix. -/
lemma below_filter (S : Finset ℕ) (n : ℕ) :
    (below S (n+1)).filter (fun x => x < lower n) = below S n := by
  ext x
  simp only [below, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le (lower_mono n)⟩, h.2⟩⟩

/-- Contracting starts land at distinct elements of the lower prefix. -/
private lemma contracting_le {S : Finset ℕ} (h : Population S) (n : ℕ) :
    ((below S (n+1)).filter fun x => step^[n] x < lower n).card ≤ (below S n).card := by
  have hmap : Set.MapsTo step (S : Set ℕ) S := fun x hx => h.closed x hx
  apply Finset.card_le_card_of_injOn (step^[n])
  · intro x hx
    obtain ⟨hx, hlt⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hmap.iterate n (Finset.mem_filter.mp hx).1, hlt⟩
  · apply (h.inj.iterate hmap n).mono
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1

/-- Cancel the lower population to bound the increment by all admissible lifts. -/
theorem shell_card {S : Finset ℕ} (h : Population S) (n : ℕ) (hn : 28 ≤ n)
    (hlift : ((range (24 * 2^n)).filter (fun x => x % 3 ≠ 0 ∧ lower n ≤ step^[n] x)).card
      ≤ shellBound n) :
    ((below S (n+1)).filter fun x => ¬ x < lower n).card ≤ shellBound n := by
  have hupper : ((below S (n+1)).filter fun x => ¬ step^[n] x < lower n).card
      ≤ shellBound n := by
    refine le_trans (Finset.card_le_card ?_) hlift
    intro x hx
    obtain ⟨hmem, hge⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxS, hlt⟩ := Finset.mem_filter.mp hmem
    rw [lower_succ hn] at hlt
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h.unit x hxS, le_of_not_gt hge⟩
  have hstart := Finset.card_filter_add_card_filter_not (s := below S (n+1))
    (fun x => x < lower n)
  rw [below_filter] at hstart
  have hend := Finset.card_filter_add_card_filter_not (s := below S (n+1))
    (fun x => step^[n] x < lower n)
  have hlow := contracting_le h n
  omega

/-- Each shell member contributes at most the reciprocal of the lower endpoint. -/
private lemma shell_sum {S : Finset ℕ} (n : ℕ)
    (hc : ((below S (n+1)).filter fun x => ¬ x < lower n).card ≤ shellBound n) :
    (∑ x ∈ below S (n+1), 1 / (x:ℝ)) ≤
      (∑ x ∈ below S n, 1 / (x:ℝ)) + 4 * contribution n := by
  let A := (below S (n+1)).filter fun x => ¬ x < lower n
  have hy : 0 < (lower n:ℝ) := by exact_mod_cast lower_pos n
  have hineq : (∑ x ∈ A, 1 / (x:ℝ)) ≤ 4 * contribution n := by
    calc
      _ ≤ ∑ _x ∈ A, 1 / (lower n:ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        have hx' : lower n ≤ x := le_of_not_gt (Finset.mem_filter.mp hx).2
        exact one_div_le_one_div_of_le hy (by exact_mod_cast hx')
      _ = A.card / (lower n:ℝ) := by simp [div_eq_mul_inv]
      _ ≤ shellBound n / (lower n:ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hc) hy.le
      _ = 4 * contribution n := by
        unfold contribution
        ring
  rw [← Finset.sum_filter_add_sum_filter_not (below S (n+1)) (fun x => x < lower n),
    below_filter]
  exact add_le_add le_rfl hineq

/-- Starting at the given floor, the lower prefix contributes nothing. -/
lemma below_first {S : Finset ℕ} (h : Population S) : below S 28 = ∅ := by
  ext x
  simp only [below, Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨hx, hlt⟩
  rw [show lower 28 = 6148849664 by decide] at hlt
  exact (h.floor x hx).not_gt hlt

/-- Accumulation of shell bounds, stopping at an arbitrary finite endpoint. -/
theorem prefix_sum {S : Finset ℕ} (h : Population S)
    (hlift : ∀ n : ℕ, ((range (24 * 2^n)).filter
      (fun x => x % 3 ≠ 0 ∧ lower n ≤ step^[n] x)).card ≤ shellBound n) (k : ℕ) :
    (∑ x ∈ below S (28+k), 1 / (x:ℝ)) ≤ 4 * ∑ i ∈ range k, contribution (28+i) := by
  induction k with
  | zero => simp [below_first h]
  | succ k ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, mul_add]
    exact (shell_sum _ (shell_card h (28+k) (by omega) (hlift _))).trans (add_le_add ih le_rfl)

/-- A finite population fits below an endpoint beyond the finite calculation. -/
lemma eventual_cover (S : Finset ℕ) : ∃ k, below S (28+(180+k)) = S := by
  let k := S.sup id
  refine ⟨k, ?_⟩
  apply Finset.filter_true_of_mem
  intro x hx
  have hxk : x ≤ k := Finset.le_sup (f := id) hx
  have hlt : k < 2^k := Nat.lt_two_pow_self
  have hp : (2:ℕ)^k ≤ 2^(28+(180+k)) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold lower
  omega

/-- Population mass from the lift count and the finite arithmetic. -/
theorem mass_of_bounds {S : Finset ℕ} (h : Population S)
    (hlift : ∀ n : ℕ, ((range (24 * 2^n)).filter
      (fun x => x % 3 ≠ 0 ∧ lower n ≤ step^[n] x)).card ≤ shellBound n)
    (hfinite : (∑ i ∈ range 180, rounded (28+i)) ≤ 649878) :
    (∑ x ∈ S, 1 / (x:ℝ)) / 4 < 2/3 := by
  obtain ⟨k, hk⟩ := eventual_cover S
  have hsum := prefix_sum h hlift (180+k)
  rw [hk] at hsum
  linarith only [hsum, aggregate hfinite k]

end SyracuseDrift

/-!
# An absolute logarithmic bound for primitive Syracuse cycles

An integral primitive word expands to a finite permutation of the shortcut.
The dyadic shell count bounds its reciprocal mass, hence the total drift.
-/

set_option autoImplicit false

namespace SyracuseDrift

/-- A quarter of the reciprocal mass is below two thirds for every finite
shortcut permutation above the floor consisting of units modulo three. -/
theorem population_bound {S : Finset ℕ} (hS : Population S) :
    (∑ x ∈ S, 1 / (x:ℝ)) / 4 < 2/3 :=
  mass_of_bounds hS lift_count finite_bound

/-- The logarithmic inequality places the power of two below twice the power of three. -/
theorem power_strip {p H : ℕ}
    (h : (H:ℝ) * Real.log 2 - (p:ℝ) * Real.log 3 < 2/3) :
    2^H < 2 * 3^p := by
  have hlog : Real.log ((2:ℝ)^H) < Real.log (2 * (3:ℝ)^p) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    linarith only [h, Real.log_two_gt_d9]
  have hreal := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
  exact_mod_cast hreal

end SyracuseDrift

/-- The total exponent of a primitive integral Syracuse word above the floor
lies in the first positive logarithmic strip. -/
theorem syracuse_primitive_cycle_clock_strip (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i : ℕ, i < w.length →
      6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 < 2/3 ∧
      2 ^ w.sum < 2 * 3 ^ w.length := by
  obtain ⟨S, hS, hmass⟩ := SyracuseDrift.word_mass w hpositive hprimitive hgap hrotated hdiv
  have hsmall := SyracuseDrift.population_bound hS
  have hdrift : (w.sum:ℝ) * Real.log 2 - (w.length:ℝ) * Real.log 3 < 2/3 := by
    linarith only [hmass, hsmall]
  exact ⟨hdrift, SyracuseDrift.power_strip hdrift⟩

theorem solution (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i : ℕ, i < w.length →
      6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 < 2/3 ∧
      2 ^ w.sum < 2 * 3 ^ w.length :=
  syracuse_primitive_cycle_clock_strip w hpositive hprimitive hgap hrotated hdiv
