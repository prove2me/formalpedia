-- Prove2me | solution 1 for syracuse_rotated_baseline_nondivisibility_at_least_21_minima_dense_or_short
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T00:01:22.404169+00:00
-- url     : https://prove2.me/submissions/0593e342-a336-4c68-8363-91df4b9fda42
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Theorems.hex_51.hex_12.Thm_syracuse_no_cycle_below_6148849664
import Theorems.hex_83.hex_3b.Thm_syracuse_cycle_run_capacity
import Theorems.hex_4f.hex_a9.Thm_syracuse_primitive_cycle_clock_strip
import Theorems.hex_de.hex_74.Thm_syracuse_cycle_mechanical_distance
import Theorems.hex_78.hex_b0.Thm_syracuse_positive_affine_word_realization
import Theorems.hex_f8.hex_c7.Thm_syracuse_nontrivial_period_coordinates_at_6148849664
import Theorems.hex_45.hex_2d.Thm_syracuse_primitive_word_residual_after_square_root_distance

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
# Transferring a cycle floor to affine words

The affine rows of a divisible word give exact Syracuse steps because the
following row forces the successor to be odd. The resulting orbit transfers
a lower bound for nontrivial periodic states to all rotated affine constants.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- Advancing through the length of the word leaves its state unchanged. -/
private theorem stateAt_add_length (w : List ℕ) (i : ℕ) :
    stateAt w (i + w.length) = stateAt w i := by
  have hrotation : w.rotate (i + w.length) = w.rotate i := by
    rw [← List.rotate_rotate, ← List.length_rotate w i, List.rotate_length]
  simp only [stateAt, hrotation]

/-- A divisible word with positive letters produces a positive Syracuse orbit at every cut. -/
private theorem stateAt_orbit (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    (∀ i, 0 < stateAt w i) ∧
      ∀ i k, syracuseStep^[k] (stateAt w i) = stateAt w (i + k) := by
  have hw : w ≠ [] := by
    rintro rfl
    simp at hgap
  have hp := List.length_pos_iff.mpr hw
  have hmod (i : ℕ) : stateAt w (i % w.length) = stateAt w i := by
    simp only [stateAt, List.rotate_mod]
  have hletter (i : ℕ) : 0 < w.getD (i % w.length) 0 := by
    rw [List.getD_eq_getElem w 0 (Nat.mod_lt i hp)]
    exact hpositive _ (List.getElem_mem (Nat.mod_lt i hp))
  have hrow (i : ℕ) :
      2 ^ (w.getD (i % w.length) 0) * stateAt w (i + 1) = 3 * stateAt w i + 1 := by
    have hs : stateAt w (i % w.length + 1) = stateAt w (i + 1) := by
      rw [← hmod (i % w.length + 1), Nat.mod_add_mod, hmod]
    have hr := stateAt_step w hw hgap hdiv (i % w.length) (Nat.mod_lt i hp)
    rwa [hs, hmod i] at hr
  have hodd (i : ℕ) : ¬ 2 ∣ stateAt w i := by
    have hpow : 2 ∣ (2 : ℕ) ^ (w.getD (i % w.length) 0) := by
      simpa only [pow_one] using pow_dvd_pow 2 (Nat.succ_le_of_lt (hletter i))
    have heven : 2 ∣ 3 * stateAt w i + 1 := by
      rw [← hrow i]
      exact dvd_mul_of_dvd_left hpow _
    intro hn
    have h₁ := Nat.mod_eq_zero_of_dvd heven
    have h₂ := Nat.mod_eq_zero_of_dvd hn
    omega
  have hstep (i : ℕ) : syracuseStep (stateAt w i) = stateAt w (i + 1) := by
    unfold syracuseStep
    rw [← hrow i]
    exact Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two (hodd (i + 1))
  constructor
  · intro i
    apply Nat.pos_of_ne_zero
    intro hz
    exact hodd i (hz ▸ dvd_zero 2)
  · intro i k
    induction k with
    | zero => simp only [Function.iterate_zero_apply, Nat.add_zero]
    | succ k ih => rw [Function.iterate_succ_apply', ih, hstep, Nat.add_assoc]

/-- A periodic state distinct from one inherits the stronger floor. -/
private theorem improve_floor_of_no_one {F : ℕ}
    (noSmall : ∀ m p : ℕ, 0 < m → 0 < p → m < F → syracuseStep^[p] m = m → m = 1)
    (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a) (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w)
    (hunit : ∀ i : ℕ, i < w.length → stateAt w i ≠ 1) :
    ∀ i : ℕ, i < w.length → F * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i) := by
  intro i hi
  obtain ⟨hpos, hiterate⟩ := stateAt_orbit w hpositive hgap hdiv
  have hperiod := (hiterate i w.length).trans (stateAt_add_length w i)
  have hfloor : F ≤ stateAt w i := by
    by_contra! hsmall
    exact hunit i hi (noSmall _ _ (hpos i) (by omega) hsmall hperiod)
  calc
    _ ≤ stateAt w i * (2 ^ w.sum - 3 ^ w.length) := Nat.mul_le_mul_right _ hfloor
    _ ≤ _ := Nat.div_mul_le_self _ _

/-- A stronger floor for nontrivial periodic Syracuse states improves the rotated baseline. -/
theorem improve_floor {F : ℕ}
    (noSmall : ∀ m p : ℕ, 0 < m → 0 < p → m < F → syracuseStep^[p] m = m → m = 1)
    (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a) (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i : ℕ, i < w.length →
      2310000 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    ∀ i : ℕ, i < w.length → F * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i) := by
  refine improve_floor_of_no_one noSmall w hpositive hgap hdiv ?_
  intro i hi
  have hw : w ≠ [] := List.length_pos_iff.mp (by omega)
  have hbase := stateAt_lower_bound w 2310000 hw hgap hdiv hrotated i
  omega

/-- A word with average exponent less than two already excludes the fixed point at one. -/
theorem improve_floor_of_nontrivial {F : ℕ}
    (noSmall : ∀ m p : ℕ, 0 < m → 0 < p → m < F → syracuseStep^[p] m = m → m = 1)
    (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a) (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hmean : w.sum < 2 * w.length)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    ∀ i : ℕ, i < w.length → F * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i) := by
  refine improve_floor_of_no_one noSmall w hpositive hgap hdiv ?_
  intro i hi hunit
  have hone : syracuseStep 1 = 1 := by
    unfold syracuseStep
    rw [show 3 * (1 : ℕ) + 1 = 2 ^ 2 * 1 by decide]
    exact Nat.ordCompl_pow_mul_of_not_dvd 2 Nat.prime_two (by decide)
  have hfixed (k : ℕ) : syracuseStep^[k] 1 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hone]
  have hall (j : ℕ) : stateAt w j = 1 := by
    let k := j + w.length - i
    have he : i + k = j + w.length := by dsimp [k]; omega
    have h := (stateAt_orbit w hpositive hgap hdiv).2 i k
    rwa [hunit, hfixed, he, stateAt_add_length, eq_comm] at h
  have hletter (a : ℕ) (ha : a ∈ w) : a = 2 := by
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem ha
    have hw : w ≠ [] := List.length_pos_iff.mp (by omega)
    have hrow := stateAt_step w hw hgap hdiv j hj
    rw [List.getD_eq_getElem w 0 hj, he, hall (j + 1), hall j, mul_one] at hrow
    exact (Nat.pow_right_injective (by decide : (1 : ℕ) < 2)) hrow
  have hsum (u : List ℕ) (hu : ∀ a ∈ u, a = 2) : u.sum = 2 * u.length := by
    induction u with
    | nil => simp
    | cons x xs ih =>
      have hx := hu x (by simp)
      have hxs := ih (fun a ha => hu a (List.mem_cons_of_mem x ha))
      simp only [List.sum_cons, List.length_cons, hx, hxs]
      omega
  exact (ne_of_lt hmean) (hsum w hletter)

end SyracuseCapacity

/-!
# Period coordinates and numerical guards

Positive coordinates in the narrow period cone imply the older slope,
quotient, and coordinate guards. The affine realization of a divisible word
identifies its letter sum with the valuation sum of the associated orbit.
-/

set_option autoImplicit false

namespace SyracuseCapacity

/-- A positive slope margin at the generators of the period cone persists in its interior. -/
private theorem clock_linear_lt {p H a b c d u v : ℕ} (ha : 0 < a)
    (hp : p = 111202 * a + 79335 * b) (hH : H = 176251 * a + 125743 * b)
    (hu : 0 < u) (h₁ : c * 176251 + u = d * 111202) (h₂ : c * 125743 + v = d * 79335) :
    c * H < d * p := by
  have hmargin : c * H + (u * a + v * b) = d * p := by
    rw [hp, hH]
    calc
      _ = (c * 176251 + u) * a + (c * 125743 + v) * b := by ring
      _ = _ := by rw [h₁, h₂]; ring
  rw [← hmargin]
  exact Nat.lt_add_of_pos_right (by positivity)

/-- The positive coordinates imply the earlier numerical guards on the same period and sum. -/
theorem earlier_guards {p H : ℕ}
    (hcoords6148 : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      p = 111202 * a + 79335 * b ∧ H = 176251 * a + 125743 * b) :
    190537 ≤ p ∧ 200 * H < 317 * p ∧ 306 * H < 485 * p ∧
    92011 * (50508 * p / 31867 + 1) < 145834 * p ∧
    99991 * (50508 * p / 31867 + 1) < 158482 * p ∧
    69866 * (50508 * p / 31867 + 1) < 110735 * p ∧
    73297 * (50508 * p / 31867 + 1) < 116173 * p ∧
    (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = 665 * a + 10946 * b ∧ H = 1054 * a + 17349 * b ∧
      2 * a < 15 * b ∧ 10 * b < 3 * a) ∧
    (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = 31867 * a + 15601 * b ∧ H = 50508 * a + 24727 * b) ∧
    (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = 31867 * a + 47468 * b ∧ H = 50508 * a + 75235 * b) := by
  obtain ⟨a, b, ha, hb, hp, hH⟩ := hcoords6148
  have hmin : 190537 ≤ p := by
    rw [hp]
    exact add_le_add (Nat.le_mul_of_pos_right 111202 ha) (Nat.le_mul_of_pos_right 79335 hb)
  have hcoords : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ p = 665 * x + 10946 * y ∧
      H = 1054 * x + 17349 * y ∧ 2 * x < 15 * y ∧ 10 * y < 3 * x := by
    refine ⟨52 * a + 37 * b, 7 * a + 5 * b, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
    · rw [hp]; ring
    · rw [hH]; ring
    · clear hp hH hmin; omega
    · clear hp hH hmin; omega
  have hcoords247 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ p = 31867 * x + 15601 * y ∧
      H = 50508 * x + 24727 * y := by
    refine ⟨3 * a + 2 * b, a + b, by positivity, by positivity, ?_, ?_⟩
    · rw [hp]; ring
    · rw [hH]; ring
  have hcoords1241 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ p = 31867 * x + 47468 * y ∧
      H = 50508 * x + 75235 * y := by
    refine ⟨2 * a + b, a + b, by positivity, by positivity, ?_, ?_⟩
    · rw [hp]; ring
    · rw [hH]; ring
  -- Both generators have determinant one against the lower slope 50508/31867.
  have hdelta : 50508 * p + (a + b) = H * 31867 := by rw [hp, hH]; ring
  have hquot : 50508 * p / 31867 + 1 ≤ H := by
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    rw [← hdelta]
    exact Nat.lt_add_of_pos_right (by positivity)
  have hguard (c d : ℕ) (h : c * H < d * p) : c * (50508 * p / 31867 + 1) < d * p :=
    (Nat.mul_le_mul_left c hquot).trans_lt h
  exact ⟨hmin,
    clock_linear_lt (u := 834) (v := 595) ha hp hH (by decide) (by decide) (by decide),
    clock_linear_lt (u := 164) (v := 117) ha hp hH (by decide) (by decide) (by decide),
    hguard _ _ (clock_linear_lt (u := 1707) (v := 1217) ha hp hH (by decide) (by decide) (by decide)),
    hguard _ _ (clock_linear_lt (u := 1623) (v := 1157) ha hp hH (by decide) (by decide) (by decide)),
    hguard _ _ (clock_linear_lt (u := 1104) (v := 787) ha hp hH (by decide) (by decide) (by decide)),
    hguard _ _ (clock_linear_lt (u := 399) (v := 284) ha hp hH (by decide) (by decide) (by decide)),
    hcoords, hcoords247, hcoords1241⟩

/-- Convert the period coordinates of a realized orbit into coordinates for the original word. -/
theorem coordinates_of_word
    (realize : ∀ (w : List ℕ), (∀ a : ℕ, a ∈ w → 0 < a) →
      3 ^ w.length < 2 ^ w.sum →
      (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w →
      ∃ m : ℕ, 0 < m ∧ syracuseStep^[w.length] m = m ∧
        List.ofFn (fun i : Fin w.length => (3 * syracuseStep^[i.val] m + 1).factorization 2) = w)
    (periodCoordinates : ∀ m p : ℕ, 0 < m → 0 < p → syracuseStep^[p] m = m → m ≠ 1 →
      let K := ∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2
      190537 ≤ p ∧ (∃ a b : ℕ, 0 < a ∧ 0 < b ∧
        p = 111202 * a + 79335 * b ∧ K = 176251 * a + 125743 * b))
    (w : List ℕ) (hpositive : ∀ a ∈ w, 0 < a) (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hmean : w.sum < 2 * w.length)
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 111202 * a + 79335 * b ∧ w.sum = 176251 * a + 125743 * b := by
  obtain ⟨m, hm, hcycle, hword⟩ := realize w hpositive hgap hdiv
  have hp : 0 < w.length := by
    apply List.length_pos_iff.mpr
    rintro rfl
    simp at hgap
  have hsum := congrArg List.sum hword
  rw [List.sum_ofFn, Fin.sum_univ_eq_sum_range
    (fun i : ℕ => (3 * syracuseStep^[i] m + 1).factorization 2) w.length] at hsum
  have hnontrivial : m ≠ 1 := by
    rintro rfl
    have hone : syracuseStep 1 = 1 := by
      unfold syracuseStep
      rw [show 3 * (1 : ℕ) + 1 = 2 ^ 2 * 1 by decide]
      exact Nat.ordCompl_pow_mul_of_not_dvd 2 Nat.prime_two (by decide)
    have hval : (3 * (1 : ℕ) + 1).factorization 2 = 2 := by
      rw [show 3 * (1 : ℕ) + 1 = 2 ^ 2 by decide, Nat.factorization_pow_self Nat.prime_two]
    have hones (i : ℕ) : syracuseStep^[i] 1 = 1 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, hone]
    simp only [hones, hval, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum
    change w.length * 2 = w.sum at hsum
    omega
  have hc := periodCoordinates m w.length hm hp hcycle hnontrivial
  dsimp only at hc
  rw [hsum] at hc
  exact hc.2

end SyracuseCapacity

/-!
# A single residual for the two primitive-word reductions

All theorem inputs are explicit. The last one is the open nondivisibility
claim. Divisibility supplies the improved floor and all three necessary
conditions at that floor.
-/

set_option autoImplicit false

namespace SyracuseJunction

/-- Exclude an integral primitive word in the high-floor period coordinates,
assuming the refined nondivisibility claim and the four proved inputs. -/
theorem exclude_word
    (noSmall : ∀ m p : ℕ, 0 < m → 0 < p → m < 6148849664 → syracuseStep^[p] m = m → m = 1)
    (capacity : ∀ (w : List ℕ) (B : ℕ)
        (_hB : 2310000 ≤ B)
        (_hpositive : ∀ a ∈ w, 0 < a)
        (_hgap : 3 ^ w.length < 2 ^ w.sum)
        (_hrotated : ∀ i : ℕ, i < w.length →
          B * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
        (_hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w),
        let h := (w.filter (fun a => 2 ≤ a)).length
        29 ≤ h ∧ w.length * 3^h < 5^h ∧
        (B:ℝ) * ((w.sum:ℝ) * Real.log 2 - (w.length:ℝ) * Real.log 3) < h ∧
        (6148849664 ≤ B → 44 ≤ h))
    (strip : ∀ (w : List ℕ)
        (_hpositive : ∀ a ∈ w, 0 < a)
        (_hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
        (_hgap : 3 ^ w.length < 2 ^ w.sum)
        (_hrotated : ∀ i : ℕ, i < w.length →
          6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
        (_hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w),
        (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 < 2/3 ∧
          2 ^ w.sum < 2 * 3 ^ w.length)
    (distance : ∀ (w : List ℕ)
        (_hpositive : ∀ a ∈ w, 0 < a)
        (_hlength : 190537 ≤ w.length)
        (_hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
        (_hgap : 3 ^ w.length < 2 ^ w.sum)
        (_hmean : w.sum < 2 * w.length)
        (_hrotated : ∀ i : ℕ, i < w.length →
          6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
        (_hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w),
        ∀ d : ℕ, 36 * w.length < 25 *
          ((Finset.range w.length).filter (fun i =>
            (w.rotate d).getD i 0 ≠ (i+1)*w.sum/w.length - i*w.sum/w.length)).card ^ 2)
    (residual : ∀ (w : List ℕ)
        (_hpositive : ∀ a ∈ w, 0 < a)
        (_hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
        (_hgap : 3 ^ w.length < 2 ^ w.sum)
        (_hrotated : ∀ i : ℕ, i < w.length →
          6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
        (_hcoords : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
          w.length = 111202*a + 79335*b ∧ w.sum = 176251*a + 125743*b)
        (_hruns : 44 ≤ (w.filter (fun a => 2 ≤ a)).length)
        (_hperiod : w.length * 3^(w.filter (fun a => 2 ≤ a)).length <
          5^(w.filter (fun a => 2 ≤ a)).length)
        (_hcharge : (6148849664 : ℝ) * ((w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3) <
          (w.filter (fun a => 2 ≤ a)).length)
        (_hstrip : (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 < 2/3)
        (_hedits : ∀ d : ℕ, 36 * w.length < 25 *
          ((Finset.range w.length).filter (fun i =>
            (w.rotate d).getD i 0 ≠ (i+1)*w.sum/w.length - i*w.sum/w.length)).card ^ 2),
        ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    ∀ (w : List ℕ)
        (_hpositive : ∀ a ∈ w, 0 < a)
        (_hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
        (_hgap : 3 ^ w.length < 2 ^ w.sum)
        (_hmean : w.sum < 2 * w.length)
        (_hcoords : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
          w.length = 111202*a + 79335*b ∧ w.sum = 176251*a + 125743*b),
        ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by
  intro w hpositive hprimitive hgap hmean hcoords hdiv
  have hlength : 190537 ≤ w.length := by
    obtain ⟨a, b, ha, hb, hp, _⟩ := hcoords
    omega
  have hbase := SyracuseCapacity.improve_floor_of_nontrivial noSmall w hpositive hgap hmean hdiv
  obtain ⟨_, hp, hc, hr⟩ := capacity w 6148849664 (by decide) hpositive hgap hbase hdiv
  have hs := (strip w hpositive hprimitive hgap hbase hdiv).1
  have he := distance w hpositive hlength hprimitive hgap hmean hbase hdiv
  exact residual w hpositive hprimitive hgap hbase hcoords (hr le_rfl) hp hc hs he hdiv

end SyracuseJunction

/-!
# The run-count branch

A positive divisible word realizes an ordinary orbit. Transfer the
coordinates of that orbit before applying the common exclusion.
-/

set_option autoImplicit false

namespace SyracuseJunction

/-- The period of the realized orbit puts the word in the required coordinate cone. -/
theorem from_runs
    (realize : ∀ (w : List ℕ)
        (_hpos : ∀ a : ℕ, a ∈ w → 0 < a)
        (_hgap : 3 ^ w.length < 2 ^ w.sum)
        (_hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w),
        ∃ m : ℕ, 0 < m ∧ syracuseStep^[w.length] m = m ∧
          List.ofFn (fun i : Fin w.length =>
            (3 * syracuseStep^[i.val] m + 1).factorization 2) = w)
    (coordinates : ∀ (m p : ℕ) (_hm : 0 < m) (_hp : 0 < p)
        (_hcycle : syracuseStep^[p] m = m) (_hne : m ≠ 1),
        let K := ∑ i ∈ Finset.range p, (3*syracuseStep^[i] m+1).factorization 2
        190537 ≤ p ∧ (∃ a b : ℕ, 0 < a ∧ 0 < b ∧
          p = 111202*a + 79335*b ∧ K = 176251*a + 125743*b))
    (excluded : ∀ (w : List ℕ)
        (_hpositive : ∀ a ∈ w, 0 < a)
        (_hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
        (_hgap : 3 ^ w.length < 2 ^ w.sum)
        (_hmean : w.sum < 2 * w.length)
        (_hcoords : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
          w.length = 111202*a + 79335*b ∧ w.sum = 176251*a + 125743*b),
        ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    ∀ (w : List ℕ)
        (_hpositive : ∀ a ∈ w, 0 < a) (_hlength : 6291 ≤ w.length)
        (_hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
        (_hgap : 3 ^ w.length < 2 ^ w.sum)
        (_hlow : 200 * w.sum < 317 * w.length) (_hlowSharp : 306 * w.sum < 485 * w.length)
        (_hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
          (3 * 2310000 + 1 : ℕ) ^ w.length)
        (_hrotatedBaseline : ∀ d : ℕ, d < w.length →
          (2310000 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate d))
        (_hMany : 21 ≤ (w.filter (fun a => 2 ≤ a)).length)
        (_hdense : w.length < 2 ^ 56 ∨ w.length < 2 ^ (w.filter (fun a => 2 ≤ a)).length),
        ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by
  intro w hpositive _ hprimitive hgap hlow _ _ _ _ _ hdiv
  have hmean : w.sum < 2 * w.length := by clear *- hlow; omega
  have hcoordinates := SyracuseCapacity.coordinates_of_word realize coordinates
    w hpositive hgap hmean hdiv
  exact excluded w hpositive hprimitive hgap hmean hcoordinates hdiv

end SyracuseJunction

theorem solution (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a) (hlength : 6291 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length) (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2310000 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate d))
    (hMany : 21 ≤ (w.filter (fun a => 2 ≤ a)).length)
    (hdense : w.length < 2 ^ 56 ∨ w.length < 2 ^ (w.filter (fun a => 2 ≤ a)).length) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w :=
  SyracuseJunction.from_runs syracuse_positive_affine_word_realization
    syracuse_nontrivial_period_coordinates_at_6148849664
    (SyracuseJunction.exclude_word syracuse_no_cycle_below_6148849664
      syracuse_cycle_run_capacity syracuse_primitive_cycle_clock_strip
      syracuse_cycle_mechanical_distance syracuse_primitive_word_residual_after_square_root_distance)
    w hpositive hlength hprimitive hgap hlow hlowSharp hbaselineBudget hrotatedBaseline
    hMany hdense
