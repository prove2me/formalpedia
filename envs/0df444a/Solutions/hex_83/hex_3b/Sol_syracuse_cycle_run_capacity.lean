-- Prove2me | solution 1 for syracuse_cycle_run_capacity
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T23:09:29.413761+00:00
-- url     : https://prove2.me/submissions/419d08b1-bebd-4fbc-8a45-0db863baebfe

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Theorems.hex_4e.hex_77.Thm_CollatzPade_log_two_log_three_separation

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
# One-sided bounds for the period of a Syracuse word

The logarithms are enclosed by Taylor sums with a proved remainder. For two
neighboring rationals the determinant identity controls every integer pair
between the prescribed period bounds, including nonprimitive multiples.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A rational enclosure of the natural logarithm of two. -/
lemma log_two_bounds :
    (0.69314718055994530941 : ℝ) < Real.log 2 ∧
    Real.log 2 < 0.69314718055994530942 := by
  have h := Real.sum_range_sub_log_div_le
    (x := (1 / 3 : ℝ)) (by norm_num) 24
  have ha : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
  rw [ha, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at h
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- The corresponding enclosure of the natural logarithm of three. -/
lemma log_three_bounds :
    (1.09861228866810969139 : ℝ) < Real.log 3 ∧
    Real.log 3 < 1.09861228866810969140 := by
  have h := Real.sum_range_sub_log_div_le
    (x := (1 / 2 : ℝ)) (by norm_num) 36
  have ha : (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 := by norm_num
  rw [ha, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  have hlo := (abs_le.mp h).1
  have hhi := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Logarithmic excess of the dyadic denominator over the ternary numerator. -/
noncomputable def excess (H p : ℕ) : ℝ :=
  (H : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3

/-- Two adjacent fractions of determinant one bound all positive excesses below
the sum of their denominators. -/
lemma excess_lower_of_neighbors (a b c d H p : ℕ)
    (hb : 0 < b) (hc : c * b = a * d + 1)
    (ha : excess a b < 0) (hd : 0 < excess c d)
    (hp : p < b + d) (hpos : 0 < excess H p) :
    excess c d ≤ excess H p := by
  let A : ℤ := (H : ℤ) * b - (a : ℤ) * p
  let B : ℤ := (c : ℤ) * p - (d : ℤ) * H
  have hdetZ : (c : ℤ) * b = (a : ℤ) * d + 1 := by exact_mod_cast hc
  have hu : (c : ℤ) * b - (a : ℤ) * d = 1 := by linarith only [hdetZ]
  have hj : (p : ℤ) = B * b + A * d := by
    calc
      (p : ℤ) = (p : ℤ) * ((c : ℤ) * b - (a : ℤ) * d) := by rw [hu, mul_one]
      _ = _ := by dsimp [A, B]; ring
  have hi : (H : ℤ) = B * a + A * c := by
    calc
      (H : ℤ) = (H : ℤ) * ((c : ℤ) * b - (a : ℤ) * d) := by rw [hu, mul_one]
      _ = _ := by dsimp [A, B]; ring
  have hAR : (A : ℝ) = (H : ℝ) * b - (a : ℝ) * p := by
    dsimp [A]
    push_cast
    rfl
  have hArewrite : (A : ℝ) * Real.log 2 =
      (b : ℝ) * excess H p + (p : ℝ) * (-excess a b) := by
    rw [hAR]
    unfold excess
    ring
  have habR : (0 : ℝ) < b := by exact_mod_cast hb
  have hppR : (0 : ℝ) ≤ p := by positivity
  have hlg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAr_pos : (0 : ℝ) < A := by
    by_contra hn
    have hz := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hlg.le
    rw [hArewrite] at hz
    exact (not_lt_of_ge hz)
      (add_pos_of_pos_of_nonneg (mul_pos habR hpos) (mul_nonneg hppR (neg_pos.mpr ha).le))
  have hApos : (0 : ℤ) < A := by exact_mod_cast hAr_pos
  have hAone : (1 : ℤ) ≤ A := by omega
  have hAd : (d : ℤ) ≤ A * d := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hAone (show (0 : ℤ) ≤ d by positivity)
  have hBnonpos : B ≤ 0 := by
    by_contra hn
    have hBpos : 0 < B := lt_of_not_ge hn
    have hBone : (1 : ℤ) ≤ B := by omega
    have hBb : (b : ℤ) ≤ B * b := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hBone (show (0 : ℤ) ≤ b by positivity)
    have hq := add_le_add hBb hAd
    rw [← hj] at hq
    have hpr : (p : ℤ) < (b : ℤ) + d := by exact_mod_cast hp
    exact (not_lt_of_ge hq) hpr
  have hjR : (p : ℝ) = (B : ℝ) * b + (A : ℝ) * d := by exact_mod_cast hj
  have hiR : (H : ℝ) = (B : ℝ) * a + (A : ℝ) * c := by exact_mod_cast hi
  have hform : excess H p =
      (A : ℝ) * excess c d + (B : ℝ) * excess a b := by
    unfold excess
    rw [hjR, hiR]
    ring
  have hAoneR : (1 : ℝ) ≤ A := by exact_mod_cast hAone
  have hBnonposR : (B : ℝ) ≤ 0 := by exact_mod_cast hBnonpos
  have hfirst : excess c d ≤ (A : ℝ) * excess c d := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hAoneR hd.le
  have hBterm := mul_nonneg_of_nonpos_of_nonpos hBnonposR ha.le
  rw [hform]
  exact hfirst.trans (le_add_of_nonneg_right hBterm)

/-- A period below the stated threshold has an explicit lower bound on its excess.
The two integer vectors need only straddle the logarithmic slope. -/
lemma excess_above {H p : ℕ} (hpos : 0 < excess H p)
    (a b c d : ℕ) (hb : 0 < b) (hc : c * b = a * d + 1)
    (hp : p < b + d) (t : ℝ) (ht : 0 < t)
    (ha : (a : ℝ) * 0.69314718055994530942 < (b : ℝ) * 1.09861228866810969139)
    (hd : t < (c : ℝ) * 0.69314718055994530941 - (d : ℝ) * 1.09861228866810969140) :
    t < excess H p := by
  obtain ⟨l, u⟩ := log_two_bounds
  obtain ⟨m, v⟩ := log_three_bounds
  have ha' : excess a b < 0 := by
    unfold excess
    exact sub_neg.mpr ((mul_le_mul_of_nonneg_left u.le (Nat.cast_nonneg _)).trans_lt
      (ha.trans_le (mul_le_mul_of_nonneg_left m.le (Nat.cast_nonneg _))))
  have hd' : t < excess c d :=
    hd.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left v.le (Nat.cast_nonneg _)))
  exact hd'.trans_le (excess_lower_of_neighbors a b c d H p hb hc ha' (ht.trans hd') hp hpos)

/-- After the first refinement, even the smallest possible excess forces a low entry. -/
lemma excess_second {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 10590737) :
    1 / 16000000 < excess H p := by
  exact excess_above hpos 16785921 10590737 301994 190537 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Below period 190537 the accumulated reciprocals must support several low entries. -/
lemma excess_short {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 190537) :
    1 / 280000 < excess H p := by
  exact excess_above hpos 176251 111202 125743 79335 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Even 25 entries at the baseline cannot supply this much excess. -/
lemma excess_small {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 79335) :
    25 / 2310000 < excess H p := by
  exact excess_above hpos 50508 31867 75235 47468 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

/-- Below the previous convergent even thirty baseline reciprocals are insufficient. -/
lemma excess_tiny {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 47468) :
    30 / 2310000 < excess H p := by
  exact excess_above hpos 50508 31867 24727 15601 (by decide) (by decide)
    (by omega) _ (by norm_num) (by norm_num) (by norm_num)

end SyracuseCapacity

/-!
# Growth of a consecutive block of Syracuse runs

The logarithmic height is measured at each run entry. An exit contributes
at least one additional division by two. Keeping this loss gives a bound
on the sum of lengths from any starting entry.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- At each cut, `a` counts odd steps and `b` counts additional divisions by two. -/
def Linked (n a b q : ℕ → ℕ) : Prop :=
  ∀ i, 2310000 ≤ n i ∧ 0 < a i ∧ 0 < b i ∧ 0 < q i ∧
    n i + 1 = 2 ^ a i * q i ∧ 2 ^ b i * n (i+1) + 1 = 3 ^ a i * q i

/-- Logarithmic height with the additive shift from the run equation. -/
noncomputable def height (x : ℕ) : ℝ := Real.log ((x : ℝ) + 1) / Real.log 2

/-- Odd steps covered by a block starting at the specified run index. -/
noncomputable def rows (a : ℕ → ℕ) (i t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range t, (a (i+j) : ℝ)

/-- Sum of the first `t` powers of the upper approximation 317/200 to log₂ 3. -/
noncomputable def geom : ℕ → ℝ
  | 0 => 0
  | t+1 => 1 + 317/200 * geom t

/-- Concatenation of blocks adds their odd lengths. -/
lemma rows_add (a : ℕ → ℕ) (i s t : ℕ) :
    rows a i (s+t) = rows a i s + rows a (i+s) t := by
  unfold rows
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

/-- Every prefix is bounded by the entire block. -/
lemma rows_mono (a : ℕ → ℕ) (i : ℕ) : Monotone (rows a i) := by
  intro u v huv
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono huv)
    (fun _ _ _ => Nat.cast_nonneg _)

/-- A cyclic sum hypothesis gives the real length of the block at every cut. -/
lemma rows_period {a : ℕ → ℕ} {p h : ℕ}
    (hsum : ∀ i, (∑ j ∈ Finset.range h, a (i+j)) = p) (i : ℕ) :
    rows a i h = p := by
  unfold rows
  exact_mod_cast hsum i

/-- The geometric sum is nonnegative. -/
lemma geom_nonneg (t : ℕ) : 0 ≤ geom t := by
  induction t with
  | zero => rw [geom]
  | succ t ih => rw [geom]; positivity

/-- Increasing the number of runs increases the geometric sum. -/
lemma geom_mono : Monotone geom := by
  apply monotone_nat_of_le_succ
  intro t
  rw [geom]
  linarith only [geom_nonneg t]

/-- Express the geometric bound in terms of a single rational power. -/
lemma geom_formula (h : ℕ) : 117/200 * geom h = (317/200 : ℝ)^h - 1 := by
  induction h with
  | zero => norm_num [geom]
  | succ h ih =>
    rw [geom, pow_succ]
    linarith only [ih]

/-- The log threshold includes equality at a power of two. -/
lemma height_le_iff (x k : ℕ) : height x ≤ k ↔ x+1 ≤ 2^k := by
  unfold height
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)), ← Real.log_pow,
    Real.log_le_log_iff (by positivity) (by positivity)]
  norm_cast

/-- A run's exponent cannot exceed the shifted logarithmic height at entry. -/
lemma length_le_height {a q x : ℕ} (hq : 0 < q) (h : x+1 = 2^a * q) :
    (a : ℝ) ≤ height x := by
  have hd : (2:ℕ)^a ≤ x+1 := by rw [h]; exact Nat.le_mul_of_pos_right _ hq
  have hreal : (2:ℝ)^a ≤ (x:ℝ)+1 := by exact_mod_cast hd
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hlog

/-- An exit above the baseline loses at least 19/20 of a bit. -/
lemma exit_loss {z b : ℕ} (hz : 2310000 ≤ z) (hb : 0 < b) :
    Real.log ((z:ℝ)+1) + 19/20 * Real.log 2 ≤ Real.log ((2:ℝ)^b * z + 1) := by
  have htwo : (2:ℝ) ≤ 2^b := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ b by omega)
  have hz' : (2310000:ℝ) ≤ z := by exact_mod_cast hz
  have hratio : 2 * ((z:ℝ)+1) / (2^b * z + 1) ≤ 101/100 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hz', mul_le_mul_of_nonneg_right htwo (Nat.cast_nonneg (α := ℝ) z)]
  have hlog := Real.log_le_sub_one_of_pos
    (show 0 < 2 * ((z:ℝ)+1) / (2^b * z + 1) by positivity)
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity)] at hlog
  linarith only [log_two_bounds.1, hlog, hratio]

/-- Taking logs of the exact run equations bounds the height change in terms of odd steps. -/
lemma height_step {x y a b q : ℕ} (hy : 2310000 ≤ y) (hb : 0 < b) (hq : 0 < q)
    (hx : x+1 = 2^a * q) (he : 2^b * y + 1 = 3^a * q) :
    height y ≤ height x + 117/200 * a - 19/20 := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h₁ : (x:ℝ)+1 = 2^a*(q:ℝ) := by exact_mod_cast hx
  have h₂ : (2:ℝ)^b*y+1 = 3^a*(q:ℝ) := by exact_mod_cast he
  have h := exit_loss hy hb
  rw [h₂, Real.log_mul (by positivity) hq'.ne', Real.log_pow] at h
  have hbase : Real.log 3 ≤ 317/200 * Real.log 2 := by
    linarith only [log_two_bounds.1, log_three_bounds.2]
  unfold height
  rw [h₁, Real.log_mul (by positivity) hq'.ne', Real.log_pow]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  linarith only [h, mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α := ℝ) a)]

namespace Linked

variable {n a b q : ℕ → ℕ}

/-- Each run is short relative to the bits of its initial entry. -/
lemma length_le (r : Linked n a b q) (i : ℕ) : (a i : ℝ) ≤ height (n i) :=
  length_le_height (r i).2.2.2.1 (r i).2.2.2.2.1

/-- The gain depends on the number of odd steps, with a uniform loss at the exit. -/
lemma step (r : Linked n a b q) (i : ℕ) :
    height (n (i+1)) ≤ height (n i) + 117/200 * a i - 19/20 :=
  height_step (r (i+1)).1 (r i).2.2.1 (r i).2.2.2.1 (r i).2.2.2.2.1 (r i).2.2.2.2.2

/-- Geometric capacity for any consecutive block, including one that wraps around a word. -/
theorem block (r : Linked n a b q) (i t : ℕ) :
    rows a i t ≤ geom t * height (n i) := by
  induction t generalizing i with
  | zero => simp [rows, geom]
  | succ t ih =>
    rw [Nat.add_comm t 1, rows_add, show rows a i 1 = a i by simp [rows],
      Nat.add_comm 1 t, geom]
    have hstep : height (n (i+1)) ≤ 317/200 * height (n i) := by
      linarith only [r.step i, r.length_le i]
    linarith only [r.length_le i, ih (i+1), mul_le_mul_of_nonneg_left hstep (geom_nonneg t)]

end Linked

end SyracuseCapacity

/-!
# Matching binary windows

Filter a mask of candidate offsets by comparing one bit of the pattern at a time.
A band of offsets is represented by the difference of two powers of two.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- The bits of `C` whose offsets in `x` start an `s`-bit match with the low bits of `P`.
Each recursive step filters every candidate using a single bitwise mask and consumes one bit. -/
def windowMask (x C P s : ℕ) : ℕ :=
  match s with
  | 0 => C
  | s + 1 =>
    if C = 0 then 0
    else
      let selectedOnes := C &&& x
      let remaining := if P % 2 = 1 then selectedOnes else C ^^^ selectedOnes
      windowMask (x >>> 1) remaining (P >>> 1) s

/-- A selected offset that agrees with the pattern bit by bit survives every mask update. -/
private theorem windowMask_keeps_bit {x C P s z : ℕ} (hz : C.testBit z = true)
    (h : ∀ j < s, x.testBit (z + j) = P.testBit j) :
    (windowMask x C P s).testBit z = true := by
  induction s generalizing x C P with
  | zero => exact hz
  | succ s ih =>
    have hC : C ≠ 0 := by
      rintro rfl
      simp at hz
    have hbit : x.testBit z = decide (P % 2 = 1) := by
      simpa only [Nat.add_zero, Nat.testBit_zero] using h 0 (Nat.zero_lt_succ s)
    have htail (j : ℕ) (hj : j < s) :
        (x >>> 1).testBit (z + j) = (P >>> 1).testBit j := by
      rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        show 1 + (z + j) = z + (j + 1) by omega, show 1 + j = j + 1 by omega]
      exact h (j + 1) (Nat.succ_lt_succ hj)
    have hnext : (if P % 2 = 1 then C &&& x else C ^^^ (C &&& x)).testBit z = true := by
      by_cases hp : P % 2 = 1
      · rw [if_pos hp, Nat.testBit_and, hz, hbit, decide_eq_true hp]
        rfl
      · rw [if_neg hp, Nat.testBit_xor, Nat.testBit_and, hz, hbit, decide_eq_false hp]
        rfl
    simpa only [windowMask, if_neg hC] using ih hnext htail

/-- Agreement of the low residues at a candidate offset makes the matching mask nonzero. -/
theorem windowMask_ne_zero {x C P s z : ℕ} (hz : C.testBit z = true)
    (h : (x / 2 ^ z) % 2 ^ s = P % 2 ^ s) : windowMask x C P s ≠ 0 := by
  have hbits (j : ℕ) (hj : j < s) : x.testBit (z + j) = P.testBit j := by
    have htest := congrArg (fun a : ℕ => a.testBit j) h
    simpa only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true hj,
      Bool.true_and, Nat.add_comm j z] using htest
  have hkeep := windowMask_keeps_bit hz hbits
  intro hzero
  simp [hzero] at hkeep

/-- Every offset in the half-open band `[l, u)` is selected by its power-of-two difference mask. -/
theorem band_bit {l u z : ℕ} (hl : l ≤ z) (hu : z < u) :
    (2 ^ u - 2 ^ l : ℕ).testBit z = true := by
  have hpow : (2 : ℕ) ^ (u - l) * 2 ^ l = 2 ^ u := by
    rw [← pow_add, Nat.sub_add_cancel (hl.trans hu.le)]
  have hshift : (2 ^ u - 2 ^ l : ℕ) = (2 ^ (u - l) - 1 : ℕ) <<< l := by
    rw [Nat.shiftLeft_eq, Nat.mul_sub_right_distrib, hpow, one_mul]
  rw [hshift, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    decide_eq_true hl, decide_eq_true (show z - l < u - l by omega)]
  rfl

end SyracuseCapacity

/-!
# Carry constraints from two consecutive runs

A small addition permits at most one carry into the selected binary window. The
two run equations turn the same addition into a congruence of a shifted inverse.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- Adding a quotient below the window can increase its lower boundary by at most one. -/
theorem carry_windows {I q b t s : ℕ} (hq : q < 2 ^ t)
    (h : Nat.ModEq (2 ^ (t + s)) I (q + 2 ^ b * I)) :
    let P := (I / 2 ^ t) % 2 ^ s
    let W := (2 ^ b * I / 2 ^ t) % 2 ^ s
    W = P ∨ W = (P + 2 ^ s - 1) % 2 ^ s := by
  let U : ℕ := 2 ^ t
  let M : ℕ := 2 ^ s
  let z : ℕ := 2 ^ b * I
  let P := (I / U) % M
  let W := (z / U) % M
  change W = P ∨ W = (P + M - 1) % M
  change q < U at hq
  have hU : 0 < U := by dsimp [U]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hfull : I % (U * M) = (q + z) % (U * M) := by
    dsimp only [U, M, z]
    rw [← pow_add]
    exact h
  have hwindow : P = ((q + z) / U) % M := by
    change (I / U) % M = _
    simpa only [Nat.mod_mul_right_div_self] using congrArg (fun k : ℕ => k / U) hfull
  have hlo : z / U ≤ (q + z) / U := Nat.div_le_div_right (by omega)
  have hhi : (q + z) / U < z / U + 2 := by
    apply (Nat.div_lt_iff_lt_mul hU).mpr
    have hz : z < (z / U + 1) * U :=
      (Nat.div_lt_iff_lt_mul hU).mp (Nat.lt_succ_self _)
    calc
      q + z < U + (z / U + 1) * U := Nat.add_lt_add hq hz
      _ = (z / U + 2) * U := by ring
  have hcarry : (q + z) / U = z / U ∨ (q + z) / U = z / U + 1 := by omega
  rcases hcarry with hsame | hsucc
  · left
    change (z / U) % M = P
    simpa only [hsame] using hwindow.symm
  · right
    have hPs : P = (z / U + 1) % M := hwindow.trans (congrArg (· % M) hsucc)
    have hc : Nat.ModEq M (z / U + 1) P := by
      rw [hPs]
      exact (Nat.mod_modEq _ _).symm
    have hzero : Nat.ModEq M M 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    have hshift : Nat.ModEq M (P + M) P := by
      simpa only [add_zero] using hzero.add_left P
    have hsum : Nat.ModEq M (z / U + 1) ((P + M - 1) + 1) := by
      rw [show P + M - 1 + 1 = P + M by omega]
      exact hc.trans hshift.symm
    exact Nat.ModEq.add_right_cancel' 1 hsum

/-- The next-run divisibility makes the quotient a shifted difference of the inverse. -/
theorem shifted_inverse {a b I q y t s : ℕ} (hinv : (3 ^ a * I) % 2 ^ (t + s) = 1)
    (hrow : 2 ^ b * y + 1 = 3 ^ a * q) (hnext : 2 ^ (t + s) ∣ y + 1) :
    Nat.ModEq (2 ^ (t + s)) I (q + 2 ^ b * I) := by
  let M : ℕ := 2 ^ (t + s)
  change (3 ^ a * I) % M = 1 at hinv
  have hM : 1 < M := by
    have hlt := Nat.mod_lt (3 ^ a * I) (show 0 < M by dsimp [M]; positivity)
    rwa [hinv] at hlt
  have hInv : Nat.ModEq M (3 ^ a * I) 1 := by
    unfold Nat.ModEq
    rw [hinv, Nat.mod_eq_of_lt hM]
  have hzero : Nat.ModEq M (2 ^ b * (y + 1)) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hnext _)
  have hsum : 3 ^ a * q + 2 ^ b = 2 ^ b * (y + 1) + 1 := by
    rw [← hrow]
    ring
  have hcong : Nat.ModEq M (3 ^ a * q + 2 ^ b) 1 := by
    rw [hsum]
    simpa only [zero_add] using hzero.add_right 1
  have hmul := hcong.mul_right I
  rw [add_mul, mul_right_comm (3 ^ a) q I, one_mul] at hmul
  have hquotient := hInv.mul_right q
  rw [one_mul] at hquotient
  exact ((hquotient.add_right (2 ^ b * I)).symm.trans hmul).symm

/-- The size cap on the quotient bounds the total shift if the next entry has enough trailing bits. -/
theorem shift_bound {N a b s q y : ℕ} (ha : a ≤ N) (hcap : q ≤ 2 ^ (N - a))
    (hrow : 2 ^ b * y + 1 = 3 ^ a * q) (hnext : 2 ^ (N + 1 - a + s) ∣ y + 1) :
    b + s < 2 * a := by
  let m := N - a + s
  have hexp : N + 1 - a + s = m + 1 := by dsimp [m]; omega
  rw [hexp, pow_succ] at hnext
  have hy : (2 : ℕ) ^ m ≤ y := by
    have hpositive : 0 < (2 : ℕ) ^ m := by positivity
    have hdiv : (2 : ℕ) ^ m * 2 ≤ y + 1 := Nat.le_of_dvd (Nat.succ_pos _) hnext
    omega
  have hlo : (2 : ℕ) ^ (b + m) ≤ 2 ^ b * y := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hy
  have hhi : (3 : ℕ) ^ a * q ≤ 2 ^ (a + a + (N - a)) := by
    rw [pow_add, pow_add]
    have hthree : (3 : ℕ) ^ a ≤ 2 ^ a * 2 ^ a := by
      calc
        _ ≤ 4 ^ a := Nat.pow_le_pow_left (by decide) _
        _ = _ := by rw [← mul_pow, show (2 : ℕ) * 2 = 4 by decide]
    exact Nat.mul_le_mul hthree hcap
  have hstrict := hlo.trans_lt ((show 2 ^ b * y < 3 ^ a * q by omega).trans_le hhi)
  by_contra! hshift
  have hreverse : a + a + (N - a) ≤ b + m := by dsimp [m]; omega
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) hreverse)) hstrict

end SyracuseCapacity

/-!
# Simultaneous exclusion of all exit exponents

Suppose the first odd run has length `a`, its entry plus one is at most `2^N`,
and two successive lengths sum to more than `N+s`. Put `t = N+1-a`.
The quotient is smaller than `2^t`. The inverse of `3^a` modulo `2^(t+s)`
then has an s-bit window that must agree with one of two patterns determined
by the carry. Padding the inverse on the right by `2*a` zero bits permits
a single comparison for every feasible shift, including shifts larger than `t`.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A sufficient exclusion condition for a fixed first run and inverse candidate. -/
private def excludes (N s a I : ℕ) : Bool :=
  let t := N + 1 - a
  let P := (I / 2^t) % 2^s
  let x := I * 2^(2*a)
  let C := 2^(t+2*a) - 2^(t+s)
  decide ((3^a * I) % 2^(t+s) = 1) &&
    (decide (windowMask x C P s = 0) &&
     decide (windowMask x C (P + 2^s - 1) s = 0))

/-- Test successive inverse candidates. Only multiplication and reduction are needed
to advance the candidate. Each test checks its own inverse identity. -/
private def testExponents (N s J M a I : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 =>
    let V := (I * J) % M
    excludes N s (a+1) V && testExponents N s J M (a+1) V k

/-- The inverse of three is easy to compute at odd precision.
Using a common precision lets successive exponents share the same multiplier. -/
def windowBound (N s : ℕ) : Bool :=
  let M := 2^(2*(N+s)+1)
  testExponents N s ((M+1)/3) M 0 1 N

/-- A successful traversal supplies an inverse passing the mask tests at any covered index. -/
private theorem testExponents_sound {N s J M a I k j : ℕ}
    (ht : testExponents N s J M a I k = true) (hl : a < j) (hu : j ≤ a + k) :
    ∃ V, excludes N s j V = true := by
  induction k generalizing a I with
  | zero => omega
  | succ k ih =>
    rw [testExponents, Bool.and_eq_true] at ht
    by_cases he : j = a+1
    · exact ⟨_, he.symm ▸ ht.1⟩
    · exact ih ht.2 (by omega) (by omega)

/-- Padding the binary expansion makes the shifted inverse a window at a natural offset. -/
private theorem padded_div {I a b t z : ℕ} (he : z + b = t + 2*a) :
    I * 2^(2*a) / 2^z = 2^b * I / 2^t := by
  have hmul : I * 2^(2*a) * 2^t = 2^b * I * 2^z := by
    calc
      _ = I * 2^(t+2*a) := by rw [pow_add]; ring
      _ = _ := by rw [← he, pow_add]; ring
  have hleft := Nat.mul_div_mul_right (I * 2^(2*a)) (2^z) (show 0 < 2^t by positivity)
  have hright := Nat.mul_div_mul_right (2^b * I) (2^t) (show 0 < 2^z by positivity)
  rw [← hleft, ← hright, hmul, Nat.mul_comm (2^z) (2^t)]

/-- A long successor would put a surviving bit in one of the two masks. -/
private theorem excludes_sound {N s a b q y I : ℕ} (he : excludes N s a I = true)
    (ha : a ≤ N) (hb : 0 < b) (hcap : q ≤ 2^(N-a))
    (hrow : 2^b * y + 1 = 3^a * q) (hnext : 2^(N+1-a+s) ∣ y+1) : False := by
  let t := N+1-a
  let z := t+2*a-b
  have ht : t = N-a+1 := by dsimp [t]; omega
  have hq : q < 2^t := hcap.trans_lt
    (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by omega))
  have hshift : b + s < 2*a := shift_bound ha hcap hrow hnext
  have hz : z + b = t + 2*a := by dsimp [z]; omega
  have hbit := band_bit (l := t+s) (u := t+2*a) (z := z) (by omega) (by omega)
  simp only [excludes, Bool.and_eq_true, decide_eq_true_eq] at he
  have hcong := shifted_inverse (t := t) (s := s) he.1 hrow hnext
  have hw := carry_windows hq hcong
  dsimp only at hw
  rw [← padded_div (I := I) hz] at hw
  rcases hw with h0 | h1
  · have h0' : (I * 2^(2*a) / 2^z) % 2^s = ((I / 2^t) % 2^s) % 2^s := by
      rw [Nat.mod_mod]; exact h0
    exact windowMask_ne_zero hbit h0' he.2.1
  · exact windowMask_ne_zero hbit h1 he.2.2

/-- A checked bound on two successive run lengths, uniform in the exit exponent,
the quotient and the next state. -/
theorem windowBound_sound {N s a b c q y : ℕ} (check : windowBound N s = true)
    (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (hsize : 2^a * q ≤ 2^N)
    (hrow : 2^b * y + 1 = 3^a * q) (hnext : 2^c ∣ y+1) : a+c ≤ N+s := by
  have hpow := (Nat.le_mul_of_pos_right (2^a) hq).trans hsize
  have haN : a ≤ N := by
    by_contra! h
    exact (not_lt_of_ge hpow) (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) h)
  have hcap : q ≤ 2^(N-a) := by
    have hsplit : (2:ℕ)^a * 2^(N-a) = 2^N := by rw [← pow_add, Nat.add_sub_of_le haN]
    rw [← hsplit] at hsize
    exact Nat.le_of_mul_le_mul_left hsize (by positivity)
  unfold windowBound at check
  obtain ⟨I, hi⟩ := testExponents_sound check ha (show a ≤ 0+N by omega)
  by_contra! h
  exact excludes_sound hi haN hb hcap hrow
    ((pow_dvd_pow 2 (show N+1-a+s ≤ c by omega)).trans hnext)

end SyracuseCapacity

/-!
# Bounding long blocks by successively pairing runs

At the end of a prefix one records its total odd length and the height of
the next entry. Two runs can be appended using a binary window exclusion.
For the remaining tail it suffices to use geometric growth.
-/

set_option autoImplicit false

namespace SyracuseCapacity

variable {n a b q : ℕ → ℕ} {i t C N s Z : ℕ}

/-- A prefix of `t` runs covers at most `C` odd steps and ends at height at most `N`. -/
structure Prefix (n a : ℕ → ℕ) (i t C N : ℕ) : Prop where
  size : rows a i t ≤ (C:ℝ)
  entry : n (i+t) + 1 ≤ 2^N

/-- Start with an empty prefix at a height-bounded entry. -/
lemma empty_prefix (a : ℕ → ℕ) (h : n i + 1 ≤ 2^N) : Prefix n a i 0 0 N :=
  ⟨by simp [rows], h⟩

/-- Simultaneous control of the number of odd steps and the new shifted entry. -/
lemma Linked.two (r : Linked n a b q) (h : n i + 1 ≤ 2^N)
    (check : windowBound N s = true)
    (hz : 200*N + 117*(N+s) ≤ 200*Z + 380) :
    rows a i 2 ≤ ((N+s:ℕ):ℝ) ∧ n (i+2) + 1 ≤ 2^Z := by
  obtain ⟨_, ha, hb, hq, hn, he⟩ := r i
  have hn' : 2 ^ a (i+1) ∣ n (i+1) + 1 := ⟨_, (r (i+1)).2.2.2.2.1⟩
  rw [hn] at h
  have hlen := windowBound_sound check ha hb hq h he hn'
  have hlenR : (a i:ℝ) + a (i+1) ≤ (N:ℝ)+s := by exact_mod_cast hlen
  constructor
  · simpa [rows, Finset.sum_range_succ] using hlenR
  · rw [← hn] at h
    have hzR : 200*(N:ℝ)+117*((N:ℝ)+s) ≤ 200*(Z:ℝ)+380 := by exact_mod_cast hz
    apply (height_le_iff _ _).mp
    have h₀ := (height_le_iff _ _).mpr h
    have h₂ := r.step (i+1)
    rw [Nat.add_assoc] at h₂
    linarith only [hlenR, hzR, h₀, r.step i, h₂]

/-- Use the two-run bound at the next entry of a prefix. -/
lemma Prefix.extend (h : Prefix n a i t C N) (r : Linked n a b q)
    (check : windowBound N s = true) (hz : 200*N + 117*(N+s) ≤ 200*Z + 380) :
    Prefix n a i (t+2) (C+(N+s)) Z := by
  obtain ⟨hlen, hnext⟩ := r.two h.entry check hz
  constructor
  · rw [rows_add, Nat.cast_add]
    exact add_le_add h.size hlen
  · rwa [Nat.add_assoc] at hnext

/-- Append a geometric tail to any certified prefix. -/
lemma Prefix.tail (h : Prefix n a i t C N) (r : Linked n a b q) (d : ℕ) :
    rows a i (t+d) ≤ C + geom d * (N:ℝ) := by
  rw [rows_add]
  exact add_le_add h.size ((r.block (i+t) d).trans
    (mul_le_mul_of_nonneg_left ((height_le_iff _ _).mpr h.entry) (geom_nonneg d)))

/-- Concatenate independent bounds, transporting only the height at their common endpoint. -/
lemma Prefix.append {t' C' : ℕ} (h : Prefix n a i t C N)
    (tail : Prefix n a (i+t) t' C' Z) : Prefix n a i (t+t') (C+C') Z := by
  constructor
  · rw [rows_add, Nat.cast_add]
    exact add_le_add h.size tail.size
  · rw [← Nat.add_assoc]; exact tail.entry

/-- Four pairs apply from every entry of height at most 235. -/
theorem Linked.from235 (r : Linked n a b q) (h : n i + 1 ≤ 2^235) :
    Prefix n a i 8 2278 1561 := by
  have u := empty_prefix a h
  have v : Prefix n a i 2 251 380 := u.extend (s := 16) r (by decide +kernel) (by decide)
  have w : Prefix n a i 4 649 611 := v.extend (s := 18) r (by decide +kernel) (by decide)
  have x : Prefix n a i 6 1279 978 := w.extend (s := 19) r (by decide +kernel) (by decide)
  exact x.extend (s := 21) r (by decide +kernel) (by decide)

/-- Two additional pairs bring a height of 86 into the previous range. -/
theorem Linked.from86 (r : Linked n a b q) (h : n i + 1 ≤ 2^86) :
    Prefix n a i 12 2537 1561 := by
  have u := empty_prefix a h
  have v : Prefix n a i 2 99 143 := u.extend (s := 13) r (by decide +kernel) (by decide)
  have w : Prefix n a i 4 259 235 := v.extend (s := 17) r (by decide +kernel) (by decide)
  exact w.append (r.from235 w.entry)

/-- Fourteen consecutive runs starting at a height of at most 51. -/
theorem Linked.from51 (r : Linked n a b q) (h : n i + 1 ≤ 2^51) :
    Prefix n a i 14 2600 1561 := by
  have u := empty_prefix a h
  have v : Prefix n a i 2 63 86 := u.extend (s := 12) r (by decide +kernel) (by decide)
  exact v.append (r.from86 v.entry)

/-- Sixteen consecutive runs starting at a height of at most 29. -/
theorem Linked.sixteen (r : Linked n a b q) (h : n i + 1 ≤ 2^29) :
    Prefix n a i 16 2640 1561 := by
  have u := empty_prefix a h
  have v : Prefix n a i 2 40 51 := u.extend (s := 11) r (by decide +kernel) (by decide)
  exact v.append (r.from51 v.entry)

end SyracuseCapacity

/-!
# Period and initial height bounds

The separation and reciprocal mass bounds give a starting height for the geometric
capacity inequality. This estimate applies for an arbitrary positive number of runs.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A reciprocal sum above `h / T` forces at least one entry below `T`. -/
theorem exists_entry_lt_of_reciprocal_mass {n : ℕ → ℕ} {h : ℕ} {T : ℝ}
    (hT : 0 < T) (hmass : (h : ℝ) / T < ∑ i ∈ Finset.range h, 1 / (n i : ℝ)) :
    ∃ i, (n i : ℝ) < T := by
  by_contra! hentry
  have hsum : (∑ i ∈ Finset.range h, 1 / (n i : ℝ)) ≤ (h : ℝ) / T := by
    calc
      _ ≤ ∑ _i ∈ Finset.range h, (1 : ℝ) / T :=
        Finset.sum_le_sum (fun i _ => one_div_le_one_div_of_le hT (hentry i))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv, one_mul]
  exact (not_lt_of_ge hsum) hmass

/-- The separation bound controls the full odd period by the geometric capacity at a low entry. -/
theorem geometric_period {n a b q : ℕ → ℕ} {h H p : ℕ} (r : Linked n a b q)
    (hsum : ∀ i, (∑ j ∈ Finset.range h, a (i+j)) = p) (hp : 0 < p)
    (hh : 0 < h) (hhp : h ≤ p)
    (hmass : excess H p < ∑ i ∈ Finset.range h, 1 / (n i : ℝ))
    (hsep : (1 : ℝ) / (2^100 * (p : ℝ)^75) < excess H p) :
    (p : ℝ) ≤ geom h * (101 + 76 * (Real.log (p : ℝ) / Real.log 2)) := by
  let T : ℝ := 2^100 * (p : ℝ)^76
  have hpR : (0 : ℝ) < p := by exact_mod_cast hh.trans_le hhp
  have hT : 0 < T := by dsimp [T]; positivity
  have hpOne : (1 : ℝ) ≤ p := by exact_mod_cast Nat.succ_le_of_lt hp
  have hTOne : 1 ≤ T := by
    have hpPow : 1 ≤ (p : ℝ)^76 := one_le_pow₀ hpOne
    dsimp [T]
    linarith only [hpPow]
  have hfactor : T = (2^100 * (p : ℝ)^75) * p := by
    dsimp [T]
    rw [pow_succ (p : ℝ) 75, mul_assoc]
  have hdiv : (h : ℝ) / T ≤ 1 / (2^100 * (p : ℝ)^75) := by
    apply (div_le_iff₀ hT).mpr
    have hcancel : (1 / (2^100 * (p : ℝ)^75)) * T = p := by
      rw [hfactor, ← mul_assoc, div_mul_cancel₀ _ (by positivity), one_mul]
    rw [hcancel]
    exact_mod_cast hhp
  obtain ⟨i, hi⟩ := exists_entry_lt_of_reciprocal_mass hT (hdiv.trans_lt (hsep.trans hmass))
  have hentry : (n i : ℝ) + 1 ≤ 2 * T := by linarith only [hi, hTOne]
  have hpow : 2 * T = (2 : ℝ)^101 * (p : ℝ)^76 := by
    dsimp [T]
    rw [pow_succ (2 : ℝ) 100]
    ring
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (n i : ℝ) + 1) hentry
  rw [hpow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hheight : height (n i) ≤ 101 + 76 * (Real.log (p : ℝ) / Real.log 2) := by
    unfold height
    apply (div_le_iff₀ hlogTwo).mpr
    rw [add_mul, mul_assoc 76, div_mul_cancel₀ _ hlogTwo.ne']
    exact_mod_cast hlog
  have hblock := r.block i h
  rw [rows_period hsum] at hblock
  exact hblock.trans (mul_le_mul_of_nonneg_left hheight (geom_nonneg h))

end SyracuseCapacity

/-!
# Turning a logarithmic constraint on the period into an exponential bound

Normalize the period by the geometric growth factor. A tangent bound for its
logarithm removes the remaining dependence of the right hand side on the period.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- The growth factor is less than the cube root of four. -/
private lemma log_growth_le : Real.log (317/200) ≤ 2/3 * Real.log 2 := by
  have h := Real.log_le_log (by positivity : 0 < (317/200:ℝ)^3)
    (show (317/200:ℝ)^3 ≤ 2^2 by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith only [h]

/-- Bound the logarithm of the normalized period by a line. -/
private lemma log_tangent {x : ℝ} (hx : 0 < x) :
    Real.log x / Real.log 2 ≤ 11 + 3/2 * (x/4096) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx' := Real.log_le_sub_one_of_pos (div_pos hx (by norm_num : (0:ℝ) < 2^12))
  rw [Real.log_div hx.ne' (by positivity), Real.log_pow] at hx'
  have hmul := mul_le_mul_of_nonneg_left (show (2:ℝ)/3 ≤ Real.log 2 by
    linarith only [log_two_bounds.1]) hx.le
  apply (div_le_iff₀ h2).mpr
  push_cast at hx'
  linarith only [hx', hmul, log_two_bounds.2]

/-- Removing the period from the right side of geometric capacity. -/
theorem explicit_envelope {p h : ℕ} (hp : 0 < p)
    (hbound : (p:ℝ) ≤ geom h * (101 + 76 * (Real.log (p:ℝ) / Real.log 2))) :
    (p:ℝ) < (1700 + 91 * (h:ℝ)) * (317/200:ℝ)^h := by
  let D := (317/200:ℝ)^h
  let x := (p:ℝ)/D
  have hD : 0 < D := by unfold D; positivity
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hx : 0 < x := div_pos hpR hD
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (p:ℝ) / Real.log 2 ≤
      11 + 3/2 * (x/4096) + 2/3 * (h:ℝ) := by
    have ht := log_tangent hx
    unfold x D at ht
    rw [Real.log_div hpR.ne' (by positivity), Real.log_pow, div_le_iff₀ htwo] at ht
    rw [div_le_iff₀ htwo]
    linarith only [ht, mul_le_mul_of_nonneg_left log_growth_le (Nat.cast_nonneg (α:=ℝ) h)]
  have hlogpos : 0 ≤ Real.log (p:ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p from hp))) htwo.le
  have hgeom : 117/200 * geom h ≤ D := by
    unfold D
    rw [geom_formula]
    linarith
  have hlin : 117/200 * x ≤ 101 + 76 * (Real.log (p:ℝ) / Real.log 2) := by
    unfold x
    rw [← mul_div_assoc, div_le_iff₀ hD, mul_comm _ D]
    calc
      _ ≤ 117/200 * (geom h * (101 + 76 * (Real.log (p:ℝ) / Real.log 2))) :=
        mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hgeom (by positivity)
  change (p:ℝ) < _ * D
  rw [← div_lt_iff₀ hD]
  change x < _
  linarith only [hlin, hlog, Nat.cast_nonneg (α:=ℝ) h]

/-- From two hundred runs on, the increase of `(5/3)^h` covers the full linear factor. -/
theorem envelope_large {h : ℕ} (hh : 200 ≤ h) :
    (1700 + 91 * (h:ℝ)) * (317/200:ℝ)^h ≤ (5/3:ℝ)^h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h hh ih =>
    have hx : (200:ℝ) ≤ h := by exact_mod_cast hh
    have hstep : (1700 + 91 * ((h:ℝ) + 1)) * (317/200:ℝ) ≤
        (1700 + 91 * (h:ℝ)) * (5/3:ℝ) := by linarith only [hx]
    rw [pow_succ, pow_succ, Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right hstep
      (show 0 ≤ (317/200:ℝ)^h by positivity), mul_le_mul_of_nonneg_right ih
      (show (0:ℝ) ≤ 5/3 by norm_num)]

/-- In a bounded range it suffices to check the envelope at the upper endpoint. -/
theorem period_at_most {p h k m : ℕ} (hh : h ≤ k)
    (hbound : (p:ℝ) < (1700 + 91 * (h:ℝ)) * (317/200:ℝ)^h)
    (hnum : (1700 + 91 * (k:ℝ)) * (317/200:ℝ)^k ≤ m) :
    p < m := by
  have hr : (h:ℝ) ≤ k := by exact_mod_cast hh
  have hle := mul_le_mul (show 1700 + 91 * (h:ℝ) ≤ 1700 + 91 * (k:ℝ) by gcongr)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 317/200) hh) (by positivity) (by positivity)
  exact_mod_cast hbound.trans_le (hle.trans hnum)

end SyracuseCapacity

/-!
# Logarithmic excess at larger period scales

Two ratios close to one give short Taylor enclosures with narrow error bounds.
The enclosing pairs of rational slopes then bound positive excess at each scale.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A rational enclosure of the logarithm of `256/243`. -/
private theorem log_ratio_two_three :
    (0.052116001139014018361630787052784021366548285768294774291968407759677509664512890478827841902689 : ℝ) <
      Real.log (256 / 243) ∧
    Real.log (256 / 243) < 0.052116001139014018361630787052784021366548285768294774291968407759677509664512890478827841902690 := by
  have h := Real.sum_range_sub_log_div_le (x := (13 / 499 : ℝ)) (by norm_num) 31
  have harg : (1 + (13 / 499 : ℝ)) / (1 - 13 / 499) = 256 / 243 := by norm_num
  rw [harg, abs_of_pos (by norm_num : (0 : ℝ) < 13 / 499)] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- A rational enclosure of the logarithm of `531441/524288`. -/
private theorem log_ratio_three_two :
    (0.013551033378355417815532535364953662335384141028143592523411823275452701199108005971985844832830 : ℝ) <
      Real.log (531441 / 524288) ∧
    Real.log (531441 / 524288) < 0.013551033378355417815532535364953662335384141028143592523411823275452701199108005971985844832831 := by
  have h := Real.sum_range_sub_log_div_le (x := (7153 / 1055729 : ℝ)) (by norm_num) 23
  have harg : (1 + (7153 / 1055729 : ℝ)) / (1 - 7153 / 1055729) = 531441 / 524288 := by norm_num
  rw [harg, abs_of_pos (by norm_num : (0 : ℝ) < 7153 / 1055729)] at h
  norm_num [Finset.sum_range_succ] at h
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Combine two logarithms of ratios to enclose the logarithms of two and three. -/
private theorem log_bounds_refined :
    ((0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996 : ℝ) < Real.log 2 ∧
      Real.log 2 < 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326997) ∧
    ((1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754813 : ℝ) < Real.log 3 ∧
      Real.log 3 < 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754814) := by
  have hB : Real.log (256 / 243) = 8 * Real.log 2 - 5 * Real.log 3 := by
    rw [show (256 : ℝ) / 243 = (2 : ℝ)^8 / 3^5 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hC : Real.log (531441 / 524288) = 12 * Real.log 3 - 19 * Real.log 2 := by
    rw [show (531441 : ℝ) / 524288 = (3 : ℝ)^12 / 2^19 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  obtain ⟨hBlo, hBhi⟩ := log_ratio_two_three
  obtain ⟨hClo, hChi⟩ := log_ratio_three_two
  constructor
  · exact ⟨by linarith only [hB, hC, hBlo, hClo], by linarith only [hB, hC, hBhi, hChi]⟩
  · exact ⟨by linarith only [hB, hC, hBlo, hClo], by linarith only [hB, hC, hBhi, hChi]⟩

/-- An adjacent pair of slopes gives a uniform lower bound using the refined logarithm intervals. -/
private theorem excess_above_refined {H p : ℕ} (hpos : 0 < excess H p)
    (a b c d : ℕ) (hb : 0 < b) (hdet : c * b = a * d + 1)
    (hp : p < b + d) (bound : ℝ) (hbound : 0 < bound)
    (ha : (a : ℝ) * 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326997 <
      (b : ℝ) * 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754813)
    (hd : bound < (c : ℝ) * 0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996 -
      (d : ℝ) * 1.098612288668109691395245236922525704647490557822749451734694333637494293218608966873615754814) :
    bound < excess H p := by
  obtain ⟨⟨l₂, u₂⟩, ⟨l₃, u₃⟩⟩ := log_bounds_refined
  have hneg : excess a b < 0 := by
    unfold excess
    exact sub_neg.mpr ((mul_le_mul_of_nonneg_left u₂.le (Nat.cast_nonneg _)).trans_lt
      (ha.trans_le (mul_le_mul_of_nonneg_left l₃.le (Nat.cast_nonneg _))))
  have hlarge : bound < excess c d :=
    hd.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left l₂.le (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left u₃.le (Nat.cast_nonneg _)))
  exact hlarge.trans_le (excess_lower_of_neighbors a b c d H p hb hdet hneg
    (hbound.trans hlarge) hp hpos)

/-- Positive excess for periods below `2^147` is greater than `2⁻¹⁵⁰`. -/
theorem excess_wide {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 147) :
    (1 : ℝ) / 2 ^ 150 < excess H p := by
  exact excess_above_refined hpos 400150092122719341414742538102872703744992097
    252466599014583305866715048411999465710443694 49640751450516424688384944890954638315952916
    31319827079776296150692564373472726097745399 (by decide) (by decide)
    (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

/-- Positive excess for periods below `2^69` is greater than `2⁻⁷⁵`. -/
theorem excess_medium {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 69) :
    (1 : ℝ) / 2 ^ 75 < excess H p := by
  exact excess_above_refined hpos 12261796429850908150604 7736332199829210068325
    325919355854421968365 205632218873398596256 (by decide) (by decide)
    (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

/-- Positive excess for periods below `2^39` is greater than `2⁻⁴¹`. -/
theorem excess_close {H p : ℕ} (hpos : 0 < excess H p) (hp : p < 2 ^ 39) :
    (1 : ℝ) / 2 ^ 41 < excess H p := by
  exact excess_above_refined hpos 1193652440098 753110839881 217976794617 137528045312
    (by decide) (by decide) (hp.trans_le (by decide)) _ (by positivity) (by norm_num) (by norm_num)

end SyracuseCapacity

/-!
# Entry heights and an exponential period bound

For a bounded number of runs, a first bound for the period yields a sharper
lower bound for its logarithmic excess. This forces a low entry. A suitable
prefix of runs then improves the estimate for the period. The same paired
bounds serve several initial heights.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- Data supplied by a positive cyclic word with an integral affine quotient. -/
structure Cycle (n a b q : ℕ → ℕ) (h H p : ℕ) : Prop where
  link : Linked n a b q
  total : ∀ i, (∑ j ∈ Finset.range h, a (i+j)) = p
  pos : 0 < h
  count : h ≤ p
  mass : excess H p < ∑ i ∈ Finset.range h, 1 / (n i:ℝ)
  separation : (1:ℝ) / (2^100 * (p:ℝ)^75) < excess H p

namespace Cycle

variable {n a b q : ℕ → ℕ} {h H p : ℕ}

/-- Separation puts the cycle on the positive side of the logarithmic slope. -/
lemma drift (r : Cycle n a b q h H p) : 0 < excess H p :=
  lt_trans (by have hp := r.pos.trans_le r.count; positivity) r.separation

/-- An upper estimate that applies regardless of the run count. -/
lemma envelope (r : Cycle n a b q h H p) :
    (p:ℝ) < (1700 + 91 * (h:ℝ)) * (317/200:ℝ)^h := by
  have hp := r.pos.trans_le r.count
  exact explicit_envelope hp (geometric_period r.link r.total hp r.pos r.count r.mass r.separation)

/-- Convert an excess threshold into an integral bound for some shifted entry. -/
lemma entry {m : ℕ} {t : ℝ} (r : Cycle n a b q h H p) (ht : t < excess H p)
    (hdiv : (h:ℝ) / 2^m ≤ t) : ∃ i, n i + 1 ≤ 2^m := by
  obtain ⟨i, hi⟩ := exists_entry_lt_of_reciprocal_mass
    (by positivity) ((hdiv.trans_lt ht).trans r.mass)
  exact ⟨i, Nat.succ_le_of_lt (by exact_mod_cast hi)⟩

/-- At fewer than two hundred runs the wide clock estimate applies. -/
lemma entry235 (r : Cycle n a b q h H p) (hh : h ≤ 199) : ∃ i, n i + 1 ≤ 2^235 := by
  have hp : p < 2^147 := period_at_most hh r.envelope (by norm_num)
  apply r.entry (excess_wide r.drift hp)
  linarith only [show (h:ℝ) ≤ 199 by exact_mod_cast hh]

/-- The intermediate clock bound forces a height of at most 86. -/
lemma entry86 (r : Cycle n a b q h H p) (hh : h ≤ 83) : ∃ i, n i + 1 ≤ 2^86 := by
  have hp : p < 2^69 := period_at_most hh r.envelope (by norm_num)
  apply r.entry (excess_medium r.drift hp)
  linarith only [show (h:ℝ) ≤ 83 by exact_mod_cast hh]

/-- One geometric estimate starting at height 86 allows a second, closer clock bound. -/
lemma entry51 (r : Cycle n a b q h H p) (hh : h ≤ 47) : ∃ i, n i + 1 ≤ 2^51 := by
  obtain ⟨i, hi⟩ := r.entry86 (by omega)
  have hblock := r.link.block i h
  rw [rows_period r.total] at hblock
  have hp : p < 2^39 := by
    have hfirst := hblock.trans (mul_le_mul_of_nonneg_left
      ((height_le_iff _ _).mpr hi) (geom_nonneg h))
    have hnext := hfirst.trans (mul_le_mul_of_nonneg_right (geom_mono hh) (by positivity))
    have hnum : geom 47 * ((86:ℕ):ℝ) < 2^39 := by
      have hc := geom_formula 47
      norm_num at hc ⊢
      linarith only [hc]
    exact_mod_cast hnext.trans_lt hnum
  apply r.entry (excess_close r.drift hp)
  linarith only [show (h:ℝ) ≤ 47 by exact_mod_cast hh]

/-- The fourteen-run prefix reaches the small-period clock for up to thirty runs. -/
lemma entry29 (r : Cycle n a b q h H p) (hh : h ≤ 30) : ∃ i, n i + 1 ≤ 2^29 := by
  obtain ⟨i, hi⟩ := r.entry51 (by omega)
  have hp : p < 10590737 := by
    have hprefix := r.link.from51 hi
    have hbound := (rows_mono a i hh).trans (hprefix.tail r.link 16)
    rw [rows_period r.total] at hbound
    have hnum : ((2600:ℕ):ℝ) + geom 16 * ((1561:ℕ):ℝ) < 10590737 := by
      have hc := geom_formula 16
      norm_num at hc ⊢
      linarith only [hc]
    exact_mod_cast hbound.trans_lt hnum
  apply r.entry (excess_second r.drift hp)
  linarith only [show (h:ℝ) ≤ 30 by exact_mod_cast hh]

/-- If a prefix yields the desired exponential estimate at one endpoint,
the smaller growth rate of the geometric tail preserves it at all larger counts. -/
lemma exponential_of_prefix {i t C N k : ℕ} (r : Cycle n a b q h H p)
    (u : Prefix n a i t C N) (hc : 117*C ≤ 200*N) (ht : t ≤ k) (hk : k ≤ h)
    (hnum : (N:ℝ) * (317/200:ℝ)^(k-t) < 117/200 * (5/3:ℝ)^k) :
    (p:ℝ) < (5/3:ℝ)^h := by
  have hscalar : ∀ j : ℕ, k ≤ j →
      (N:ℝ) * (317/200:ℝ)^(j-t) < 117/200 * (5/3:ℝ)^j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hnum
    | succ j hj ih =>
      rw [show j+1-t = j-t+1 by omega, pow_succ, pow_succ]
      linarith only [mul_lt_mul_of_pos_right ih (show (0:ℝ) < 317/200 by norm_num),
        show (0:ℝ) < (5/3:ℝ)^j by positivity]
  have htail := u.tail r.link (h-t)
  rw [Nat.add_sub_of_le (ht.trans hk), rows_period r.total] at htail
  have hcR : 117 * (C:ℝ) ≤ 200 * (N:ℝ) := by exact_mod_cast hc
  have hformula := congrArg (fun x : ℝ => x * (N:ℝ)) (geom_formula (h-t))
  linarith only [htail, hcR, hformula, hscalar h hk]

/-- A uniform exponential bound independent of a cutoff on the period or run count. -/
theorem exponential (r : Cycle n a b q h H p) (hh : 29 ≤ h) :
    (p:ℝ) < (5/3:ℝ)^h := by
  by_cases h₁ : h ≤ 47
  · obtain ⟨i, hi⟩ := r.entry51 h₁
    exact r.exponential_of_prefix (k := 29) (r.link.from51 hi)
      (by decide) (by decide) hh (by norm_num)
  by_cases h₂ : h ≤ 83
  · obtain ⟨i, hi⟩ := r.entry86 h₂
    exact r.exponential_of_prefix (k := 48) (r.link.from86 hi)
      (by decide) (by decide) (by omega) (by norm_num)
  by_cases h₃ : h ≤ 199
  · obtain ⟨i, hi⟩ := r.entry235 h₃
    exact r.exponential_of_prefix (k := 84) (r.link.from235 hi)
      (by decide) (by decide) (by omega) (by norm_num)
  exact r.envelope.trans_le (envelope_large (by omega))

end Cycle

end SyracuseCapacity

/-!
# Capacities at a low entry

A short continuation of the paired prefix gives uniform bounds for
the full lap and both stages of the two-cut argument.
-/

set_option autoImplicit false

namespace SyracuseCapacity

variable {n a b q : ℕ → ℕ} {i : ℕ}

/-- The final three pairs are shared by two estimates with different starting heights. -/
theorem Linked.from1561 (r : Linked n a b q) (h : n i + 1 ≤ 2^1561) :
    Prefix n a i 6 8092 6306 := by
  have u := empty_prefix a h
  have v : Prefix n a i 2 1583 2490 := u.extend (s := 22) r (by decide +kernel) (by decide)
  have w : Prefix n a i 4 4097 3970 := v.extend (s := 24) r (by decide +kernel) (by decide)
  exact w.extend (s := 25) r (by decide +kernel) (by decide)

/-- Twenty runs suffice for a sharp estimate at a starting height of at most 51. -/
theorem Linked.twenty (r : Linked n a b q) (h : n i + 1 ≤ 2^51) :
    Prefix n a i 20 10692 6306 := by
  have u := r.from51 h
  exact u.append (r.from1561 u.entry)

/-- Append three pairs for a total of twenty-two runs. -/
theorem Linked.twenty_two (r : Linked n a b q) (h : n i + 1 ≤ 2^29) :
    Prefix n a i 22 10732 6306 := by
  have u := r.sixteen h
  exact u.append (r.from1561 u.entry)

/-- Capacities for three block lengths at every low starting position.
Each block may wrap around the word. -/
theorem Linked.low_blocks (r : Linked n a b q) (h : n i + 1 ≤ 2^29) :
    rows a i 28 < 170865 ∧ rows a i 24 < 27034 ∧ rows a i 16 ≤ 2640 := by
  have hprefix := r.twenty_two h
  refine ⟨(hprefix.tail r 6).trans_lt ?_, (hprefix.tail r 2).trans_lt ?_, ?_⟩
  · have hgeom := geom_formula 6
    norm_num at hgeom ⊢
    linarith only [hgeom]
  · have hgeom := geom_formula 2
    norm_num at hgeom ⊢
    linarith only [hgeom]
  · exact_mod_cast (r.sixteen h).size

end SyracuseCapacity

/-!
# Separated low entries of a Syracuse run cycle

A reciprocal sum bound forces many low entries. The indices close to the
first low entry in either cyclic direction occupy two short intervals.
-/

set_option autoImplicit false

namespace SyracuseCapacity
open scoped BigOperators

/-- If the reciprocal mass exceeds that of `2*d-1` entries at the floor plus
`H` entries at the threshold, two low entries have cyclic distance at least
`d` in both directions. -/
theorem separated_entries_of_mass {n : ℕ → ℕ} {h d F M H : ℕ}
    (hd : 0 < d) (hF : 0 < F) (hM : 0 < M) (hcount : h ≤ H)
    (hf : ∀ i, F ≤ n i)
    (hmass : ((2 * d - 1 : ℕ) : ℝ) / (F : ℝ) + (H : ℝ) / (M : ℝ) <
      ∑ i ∈ Finset.range h, 1 / (n i : ℝ)) :
    ∃ i j : ℕ, i + d ≤ j ∧ j + d ≤ i + h ∧ n i + 1 ≤ M ∧ n j + 1 ≤ M := by
  let S := (Finset.range h).filter (fun i => n i + 1 ≤ M)
  have hsub : S ⊆ Finset.range h := Finset.filter_subset _ _
  have hmany : 2 * d - 1 < S.card := by
    by_contra! hsmall
    let T := Finset.range h \ S
    have hTsub : T ⊆ Finset.range h := by
      intro i hi
      exact (Finset.mem_sdiff.mp hi).1
    have hTcard : T.card ≤ H := by
      calc
        _ ≤ (Finset.range h).card := Finset.card_le_card hTsub
        _ = h := Finset.card_range h
        _ ≤ H := hcount
    have hSsum : (∑ i ∈ S, 1 / (n i : ℝ)) ≤ ((2 * d - 1 : ℕ) : ℝ) / (F : ℝ) := by
      calc
        _ ≤ ∑ _i ∈ S, 1 / (F : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          exact one_div_le_one_div_of_le (by exact_mod_cast hF) (by exact_mod_cast hf i)
        _ = (S.card : ℝ) / (F : ℝ) := by simp [nsmul_eq_mul, div_eq_mul_inv]
        _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hsmall) (by positivity)
    have hTsum : (∑ i ∈ T, 1 / (n i : ℝ)) ≤ (H : ℝ) / (M : ℝ) := by
      calc
        _ ≤ ∑ _i ∈ T, 1 / (M : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          obtain ⟨hirange, hinot⟩ := Finset.mem_sdiff.mp hi
          have hilarge : M ≤ n i := by
            have hinotlow : ¬ n i + 1 ≤ M :=
              fun hilow => hinot (Finset.mem_filter.mpr ⟨hirange, hilow⟩)
            omega
          exact one_div_le_one_div_of_le (by exact_mod_cast hM) (by exact_mod_cast hilarge)
        _ = (T.card : ℝ) / (M : ℝ) := by simp [nsmul_eq_mul, div_eq_mul_inv]
        _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hTcard) (by positivity)
    have hsplit : (∑ i ∈ T, 1 / (n i : ℝ)) + (∑ i ∈ S, 1 / (n i : ℝ)) =
        ∑ i ∈ Finset.range h, 1 / (n i : ℝ) := Finset.sum_sdiff hsub
    apply (not_lt_of_ge ?_) hmass
    rw [← hsplit, add_comm (∑ i ∈ T, 1 / (n i : ℝ))]
    exact add_le_add hSsum hTsum

  have hnonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  let i := S.min' hnonempty
  have hi : i ∈ S := Finset.min'_mem S hnonempty
  by_cases hpair : ∃ j ∈ S, i + d ≤ j ∧ j + d ≤ i + h
  · obtain ⟨j, hj, hforward, hback⟩ := hpair
    exact ⟨i, j, hforward, hback, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩
  · -- Without a separated partner, only the short arcs at either end can contain a low entry.
    have hcover : S ⊆ Finset.Ico i (i + d) ∪ Finset.Ico (i + h - (d - 1)) (i + h) := by
      intro j hj
      have hmin : i ≤ j := Finset.min'_le S j hj
      have hlt : j < h := Finset.mem_range.mp (hsub hj)
      apply Finset.mem_union.mpr
      by_cases hforward : i + d ≤ j
      · have hback : ¬ j + d ≤ i + h := fun hback => hpair ⟨j, hj, hforward, hback⟩
        exact Or.inr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      · exact Or.inl (Finset.mem_Ico.mpr ⟨hmin, by omega⟩)
    have hcard : S.card ≤ 2 * d - 1 := by
      calc
        _ ≤ (Finset.Ico i (i + d) ∪ Finset.Ico (i + h - (d - 1)) (i + h)).card :=
          Finset.card_le_card hcover
        _ ≤ (Finset.Ico i (i + d)).card + (Finset.Ico (i + h - (d - 1)) (i + h)).card :=
          Finset.card_union_le _ _
        _ ≤ _ := by rw [Nat.card_Ico, Nat.card_Ico]; omega
    omega

/-- The reciprocal mass above `1 / 280000` forces two low entries at
distance at least four in each cyclic direction for at most thirty entries. -/
theorem separated_four {n : ℕ → ℕ} {h : ℕ} (hcount : h ≤ 30)
    (hf : ∀ i, 2310000 ≤ n i)
    (hmass : (1 : ℝ) / 280000 < ∑ i ∈ Finset.range h, 1 / (n i : ℝ)) :
    ∃ i j : ℕ, i + 4 ≤ j ∧ j + 4 ≤ i + h ∧ n i + 1 ≤ 2 ^ 29 ∧ n j + 1 ≤ 2 ^ 29 := by
  apply separated_entries_of_mass (d := 4) (F := 2310000) (M := 2 ^ 29)
    (by decide) (by decide) (by positivity) hcount hf
  exact lt_trans (by norm_num) hmass

/-- The higher reciprocal mass forces two low entries at distance at least
twelve in each cyclic direction for at most thirty entries. -/
theorem separated_twelve {n : ℕ → ℕ} {h : ℕ} (hcount : h ≤ 30)
    (hf : ∀ i, 2310000 ≤ n i)
    (hmass : (25 : ℝ) / 2310000 < ∑ i ∈ Finset.range h, 1 / (n i : ℝ)) :
    ∃ i j : ℕ, i + 12 ≤ j ∧ j + 12 ≤ i + h ∧ n i + 1 ≤ 2 ^ 29 ∧ n j + 1 ≤ 2 ^ 29 := by
  apply separated_entries_of_mass (d := 12) (F := 2310000) (M := 2 ^ 29)
    (by decide) (by decide) (by positivity) hcount hf
  exact lt_trans (by norm_num) hmass

end SyracuseCapacity

/-!
# Two successive cuts of a full lap

A low entry first bounds the full period. The resulting excess forces two
separated low entries, and the shorter period then forces two entries with
an even larger separation. At each step we bound the two arcs independently.
-/

set_option autoImplicit false

namespace SyracuseCapacity.Cycle

variable {n a b q : ℕ → ℕ} {h H p : ℕ}

/-- Split at two low entries and add the lengths of the original arcs.
Their extensions to the common length `k` may overlap. -/
theorem split_period {d k M : ℕ} {T : ℝ} (r : Cycle n a b q h H p) (hk : h ≤ d+k)
    (hcuts : ∃ i j : ℕ, i+d ≤ j ∧ j+d ≤ i+h ∧ n i+1 ≤ M ∧ n j+1 ≤ M)
    (hcap : ∀ i, n i+1 ≤ M → rows a i k ≤ T) : (p:ℝ) ≤ T+T := by
  obtain ⟨i, j, hi, hj, hlo, hhi⟩ := hcuts
  let s := j-i
  let t := i+h-j
  have hs : s ≤ k := by dsimp [s]; omega
  have ht : t ≤ k := by dsimp [t]; omega
  have hlen : s+t = h := by dsimp [s, t]; omega
  have he : i+s = j := by dsimp [s]; omega
  have hadd := rows_add a i s t
  rw [hlen, he, rows_period r.total] at hadd
  rw [hadd]
  exact add_le_add ((rows_mono a i hs).trans (hcap i hlo))
    ((rows_mono a j ht).trans (hcap j hhi))

/-- The first cut estimate supplies a second pair of cuts separated by twelve runs. -/
lemma short_period (r : Cycle n a b q h H p) (hh : h ≤ 28) : p < 47468 := by
  obtain ⟨i, hi⟩ := r.entry29 (by omega)
  have hfirst : p < 170865 := by
    have hbound := (rows_mono a i hh).trans_lt (r.link.low_blocks hi).1
    rw [rows_period r.total] at hbound
    exact_mod_cast hbound
  have hfour := separated_four (n := n) (h := h) (by omega) (fun l => (r.link l).1)
    ((excess_short r.drift (by omega)).trans r.mass)
  have hsecond : p < 79335 := by
    have hcap := r.split_period (k := 24) (T := 27034) (by omega) hfour
      (fun _ hl => (r.link.low_blocks hl).2.1.le)
    have htotal : (p:ℝ) < 79335 := by linarith only [hcap]
    exact_mod_cast htotal
  have htwelve := separated_twelve (n := n) (h := h) (by omega) (fun l => (r.link l).1)
    ((excess_small r.drift hsecond).trans r.mass)
  have hcap := r.split_period (k := 16) (T := 2640) (by omega) htwelve
    (fun _ hl => (r.link.low_blocks hl).2.2)
  have htotal : (p:ℝ) < 47468 := by linarith only [hcap]
  exact_mod_cast htotal

/-- The baseline and the separation estimate require at least twenty-nine runs. -/
theorem many_runs (r : Cycle n a b q h H p) : 29 ≤ h := by
  by_contra! hfew
  have hsmall := excess_tiny r.drift (r.short_period (by omega))
  have hupper : (∑ j ∈ Finset.range h, 1 / (n j:ℝ)) ≤ 30 / 2310000 := by
    calc
      _ ≤ ∑ _j ∈ Finset.range h, (1:ℝ) / 2310000 :=
        Finset.sum_le_sum fun j _ =>
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (r.link j).1)
      _ = (h:ℝ) / 2310000 := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast (show h ≤ 30 by omega)) (by norm_num)
  exact (not_lt_of_ge hupper) (hsmall.trans r.mass)

end SyracuseCapacity.Cycle

/-!
# Returning to a small entry in at most two runs

A large first exponent constrains the dyadic divisibility of its entry.
At the maximal exponent the exact exit equation either gives the entry
bound immediately or forces the next exponent to be one.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- An entry plus one at most `10500000000` reaches the 51-bit bound within two
runs while using at most one hundred odd steps. -/
theorem Linked.reentry {n a b q : ℕ → ℕ} (r : Linked n a b q) (i : ℕ)
    (hi : n i + 1 ≤ 10500000000) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ 2 ∧ rows a i s ≤ 100 ∧ n (i + s) + 1 ≤ 2 ^ 51 := by
  have h34 : height (n i) ≤ (34 : ℝ) :=
    (height_le_iff (n i) 34).mpr (hi.trans (by norm_num))
  have hrows (s : ℕ) (hs : s ≤ 2) : rows a i s ≤ 100 := by
    have hgeom : geom 2 = (517 / 200 : ℝ) := by norm_num [geom]
    refine ((rows_mono a i hs).trans (r.block i 2)).trans ?_
    rw [hgeom]
    linarith only [h34]
  by_cases ha30 : a i ≤ 30
  · have h51 : height (n (i + 1)) ≤ (51 : ℝ) := by
      have ha30R : (a i : ℝ) ≤ 30 := by exact_mod_cast ha30
      linarith only [r.step i, h34, ha30R]
    exact ⟨1, le_rfl, by decide, hrows 1 (by decide), (height_le_iff _ 51).mp h51⟩

  obtain ⟨_, _, hb, hq, hn, he⟩ := r i
  have hdvd : (2 : ℕ) ^ 31 ∣ n i + 1 :=
    (pow_dvd_pow 2 (show 31 ≤ a i by omega)).trans ⟨q i, hn⟩
  obtain ⟨k, hk⟩ := hdvd
  have h33N : n i + 1 ≤ (2 : ℕ) ^ 33 := by
    norm_num at hk ⊢
    omega
  have h33 : height (n i) ≤ (33 : ℝ) := (height_le_iff _ 33).mpr h33N
  by_cases ha32 : a i ≤ 32
  · have h51 : height (n (i + 1)) ≤ (51 : ℝ) := by
      have ha32R : (a i : ℝ) ≤ 32 := by exact_mod_cast ha32
      linarith only [r.step i, h33, ha32R]
    exact ⟨1, le_rfl, by decide, hrows 1 (by decide), (height_le_iff _ 51).mp h51⟩

  have ha33le : a i ≤ 33 := by
    have hle := (r.length_le i).trans h33
    exact_mod_cast hle
  have ha33 : a i = 33 := by omega
  have hqOne : q i = 1 := by
    rw [ha33] at hn
    norm_num at hn h33N
    omega
  rw [ha33, hqOne, Nat.mul_one] at he
  by_cases hbOne : b i = 1
  · rw [hbOne, pow_one] at he
    have hnext : a (i + 1) = 1 := by
      have hapo : 0 < a (i + 1) := (r (i + 1)).2.1
      by_contra hne
      have hdvd' : (2 : ℕ) ^ 2 ∣ n (i + 1) + 1 :=
        (pow_dvd_pow 2 (show 2 ≤ a (i + 1) by omega)).trans
          ⟨q (i + 1), (r (i + 1)).2.2.2.2.1⟩
      obtain ⟨j, hj⟩ := hdvd'
      norm_num at he hj
      omega
    have h51 : height (n (i + 2)) ≤ (51 : ℝ) := by
      have hstep := r.step i
      have hstep' := r.step (i + 1)
      rw [ha33] at hstep
      rw [hnext, Nat.add_assoc] at hstep'
      norm_num at hstep hstep'
      linarith only [h33, hstep, hstep']
    exact ⟨2, by decide, le_rfl, hrows 2 le_rfl, (height_le_iff _ 51).mp h51⟩
  · have h4 : 4 ≤ (2 : ℕ) ^ b i := by
      have hp : (2 : ℕ) ^ 2 ≤ 2 ^ b i := pow_le_pow_right₀ (by decide) (by omega)
      norm_num at hp
      exact hp
    have hmul := Nat.mul_le_mul_right (n (i + 1)) h4
    refine ⟨1, le_rfl, by decide, hrows 1 (by decide), ?_⟩
    norm_num at he ⊢
    omega

end SyracuseCapacity

/-!
# A stronger lower bound on the number of runs at a higher baseline

For at most forty-three runs, a lightly constrained prefix already bounds
the period. At the first refined clock, either two entries are low or one
is so low that another is reached within two runs. The next clock forces
two widely separated entries. The final clock exceeds the entire budget.
-/

set_option autoImplicit false

namespace SyracuseCapacity

variable {n a b q : ℕ → ℕ} {i h H p : ℕ}

/-- Four upper bounds, all obtained from the same twenty-run prefix. -/
theorem Linked.medium_blocks (r : Linked n a b q) (hi : n i+1 ≤ 2^51) :
    rows a i 43 < 430000000 ∧ rows a i 42 < 272000000 ∧
    rows a i 38 < 43000000 ∧ rows a i 22 < 27000 := by
  have u := r.twenty hi
  refine ⟨(u.tail r 23).trans_lt ?_, (u.tail r 22).trans_lt ?_,
    (u.tail r 18).trans_lt ?_, (u.tail r 2).trans_lt ?_⟩
  · have hc := geom_formula 23
    norm_num at hc ⊢
    linarith only [hc]
  · have hc := geom_formula 22
    norm_num at hc ⊢
    linarith only [hc]
  · have hc := geom_formula 18
    norm_num at hc ⊢
    linarith only [hc]
  · have hc := geom_formula 2
    norm_num at hc ⊢
    linarith only [hc]

namespace Cycle

/-- At least one of the two arcs has length at most twenty-two. -/
private lemma two_medium (r : Cycle n a b q h H p) (hh : h ≤ 43)
    (hcuts : ∃ i j : ℕ, i+1 ≤ j ∧ j+1 ≤ i+h ∧ n i+1 ≤ 2^51 ∧ n j+1 ≤ 2^51) :
    p < 397573379 := by
  obtain ⟨u, v, hu, hv, hlo, hhi⟩ := hcuts
  let s := v-u
  let t := u+h-v
  have hs : s ≤ 42 := by dsimp [s]; omega
  have ht : t ≤ 42 := by dsimp [t]; omega
  have hlen : s+t = h := by dsimp [s, t]; omega
  have he : u+s = v := by dsimp [s]; omega
  have hadd := rows_add a u s t
  rw [hlen, he, rows_period r.total] at hadd
  have hleft := r.link.medium_blocks hlo
  have hright := r.link.medium_blocks hhi
  have htotal : (p:ℝ) < 397573379 := by
    rcases (show s ≤ 22 ∨ t ≤ 22 by omega) with h | h
    · linarith only [hadd, rows_mono a u h, rows_mono a v ht, hleft.2.2.2, hright.2.1]
    · linarith only [hadd, rows_mono a u hs, rows_mono a v h, hleft.2.1, hright.2.2.2]
  exact_mod_cast htotal

/-- A very low entry provides its own second cut, possibly across the end of the lap. -/
private lemma very_low (r : Cycle n a b q h H p) (hh : h ≤ 43)
    (hi : n i+1 ≤ 10500000000) : p < 397573379 := by
  obtain ⟨s, hs, ht, hsize, hnext⟩ := r.link.reentry i hi
  have hcount := r.many_runs
  have hadd := rows_add a i s (h-s)
  rw [Nat.add_sub_of_le (by omega), rows_period r.total] at hadd
  have htail := (rows_mono a (i+s) (show h-s ≤ 42 by omega)).trans_lt
    (r.link.medium_blocks hnext).2.1
  have htotal : (p:ℝ) < 397573379 := by linarith only [hadd, hsize, htail]
  exact_mod_cast htotal

/-- Starting from height 51, a mass dichotomy excludes the next long period. -/
lemma medium_period (r : Cycle n a b q h H p) (hh : h ≤ 43) : p < 397573379 := by
  obtain ⟨j, hj⟩ := r.entry51 (by omega)
  have hfirst : p < 430000000 := by
    have hp := (rows_mono a j hh).trans_lt (r.link.medium_blocks hj).1
    rw [rows_period r.total] at hp
    exact_mod_cast hp
  have hlow : 1/10300000000 < excess H p :=
    excess_above r.drift 357638239 225644606 630138897 397573379
      (by decide) (by decide) (by omega) _ (by norm_num) (by norm_num) (by norm_num)
  by_cases hv : ∃ i, n i+1 ≤ 10500000000
  · obtain ⟨i, hi⟩ := hv
    exact r.very_low hh hi
  push Not at hv
  exact r.two_medium hh (separated_entries_of_mass (d := 1) (F := 10500000000) (M := 2^51)
    (by decide) (by decide) (by positivity) hh (fun i => by have := hv i; omega)
    (lt_trans (by norm_num) (hlow.trans r.mass)))

/-- The stronger baseline pays for at most a fixed sum of reciprocal charges. -/
lemma charge_bound {F : ℕ} (r : Cycle n a b q h H p)
    (hF : 0 < F) (hf : ∀ i, F ≤ n i) : (F:ℝ) * excess H p < (h:ℝ) := by
  have hpos : (0:ℝ) < F := by exact_mod_cast hF
  have hupper : (∑ j ∈ Finset.range h, 1 / (n j:ℝ)) ≤ (h:ℝ) / F := by
    calc
      _ ≤ ∑ _j ∈ Finset.range h, (1:ℝ) / F :=
        Finset.sum_le_sum fun j _ =>
          one_div_le_one_div_of_le hpos (by exact_mod_cast hf j)
      _ = (h:ℝ) / F := by simp [div_eq_mul_inv]
  rw [mul_comm]
  exact (lt_div_iff₀ hpos).mp (r.mass.trans_le hupper)

/-- At the higher floor, the first refined period requires enough mass for
two entries at distance at least five, making the next period too short. -/
theorem high_floor_runs (r : Cycle n a b q h H p) (hf : ∀ i, 6148849664 ≤ n i) :
    44 ≤ h := by
  by_contra! hfew
  have hh : h ≤ 43 := by omega
  have hp := r.medium_period hh
  have hlow : 1/560000000 < excess H p :=
    excess_above r.drift 357638239 225644606 272500658 171928773
      (by decide) (by decide) (by omega) _ (by norm_num) (by norm_num) (by norm_num)
  have hcuts := separated_entries_of_mass (d := 5) (M := 2^51)
    (by decide) (by decide) (by positivity) hh hf (lt_trans (by norm_num) (hlow.trans r.mass))
  have hbound := r.split_period (k := 38) (T := 43000000) (by omega) hcuts
    (fun _ hlo => (r.link.medium_blocks hlo).2.2.1.le)
  have hshort : p < 118212940 := by
    have htotal : (p:ℝ) < 118212940 := by linarith only [hbound]
    exact_mod_cast htotal
  have hlarge : 50/6148849664 < excess H p :=
    excess_above r.drift 85137581 53715833 102225496 64497107
      (by decide) (by decide) (by omega) _ (by norm_num) (by norm_num) (by norm_num)
  have hupper := r.charge_bound (by decide) hf
  norm_num at hupper
  linarith only [hlarge, hupper, show (h:ℝ) ≤ 43 by exact_mod_cast hh]

end Cycle

end SyracuseCapacity

/-!
# Necessary period and run bounds for integral Syracuse words

The affine word supplies all the run data. Positivity of the logarithmic gap
chooses the sign in the absolute two-logarithm separation estimate.
-/

set_option autoImplicit false

open SyracuseCapacity

/-- A divisible positive word above a rotated baseline has a minimum run count,
an exponential period bound and a reciprocal budget. At the higher baseline
the run count increases to at least forty-four. -/
theorem syracuse_cycle_run_capacity (w : List ℕ) (B : ℕ)
    (hB : 2310000 ≤ B)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i : ℕ, i < w.length →
      B * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    let h := (w.filter (fun a => 2 ≤ a)).length
    29 ≤ h ∧ w.length * 3^h < 5^h ∧
    (B:ℝ) * ((w.sum:ℝ) * Real.log 2 - (w.length:ℝ) * Real.log 3) < h ∧
    (6148849664 ≤ B → 44 ≤ h) := by
  let h := (w.filter (fun a => 2 ≤ a)).length
  have hp : 0 < w.length := List.length_pos_iff.mpr (by
    intro hw
    simp [hw] at hgap)
  have hH : 0 < w.sum := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, pow_zero] at hgap
    exact (not_lt_of_ge (show 1 ≤ (3:ℕ)^w.length from Nat.succ_le_of_lt (by positivity))) hgap
  have hpos : 0 < excess w.sum w.length := by
    have hreal : (3:ℝ)^w.length < 2^w.sum := by exact_mod_cast hgap
    have hlog := Real.log_lt_log (by positivity) hreal
    rw [Real.log_pow, Real.log_pow] at hlog
    exact sub_pos.mpr hlog
  have hsep := CollatzPade.log_two_log_three_separation w.sum w.length hH hp
  change (1:ℝ) / (2^100 * (w.length:ℝ)^75) < |excess w.sum w.length| at hsep
  rw [abs_of_pos hpos] at hsep
  obtain ⟨n, a, b, q, hlink, hsum, hmass⟩ :=
    runs_of_divisibility w (show 0 < B by omega) hpositive hgap hrotated hdiv
  have hcount : 0 < h := by
    by_contra! hzero
    have hlt : 0 < ∑ i ∈ Finset.range h, 1 / (n i:ℝ) := hpos.trans hmass
    simp [Nat.eq_zero_of_le_zero hzero] at hlt
  have r : SyracuseCapacity.Cycle n a b q h w.sum w.length :=
    ⟨fun i => ⟨hB.trans (hlink i).1, (hlink i).2⟩,
      hsum, hcount, List.length_filter_le _ _, hmass, hsep⟩
  have hf : ∀ i, B ≤ n i := fun i => (hlink i).1
  refine ⟨r.many_runs, ?_, r.charge_bound (show 0 < B by omega) hf,
    fun hhigh => r.high_floor_runs fun i => hhigh.trans (hf i)⟩
  have hbound := r.exponential r.many_runs
  rw [div_pow, lt_div_iff₀ (by positivity)] at hbound
  change w.length * 3^h < 5^h
  exact_mod_cast hbound

theorem solution (w : List ℕ) (B : ℕ)
    (hB : 2310000 ≤ B)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i : ℕ, i < w.length →
      B * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    let h := (w.filter (fun a => 2 ≤ a)).length
    29 ≤ h ∧ w.length * 3^h < 5^h ∧
    (B:ℝ) * ((w.sum:ℝ) * Real.log 2 - (w.length:ℝ) * Real.log 3) < h ∧
    (6148849664 ≤ B → 44 ≤ h) :=
  syracuse_cycle_run_capacity w B hB hpositive hgap hrotated hdiv
