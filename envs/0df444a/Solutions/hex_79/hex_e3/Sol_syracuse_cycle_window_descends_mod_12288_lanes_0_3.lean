-- Prove2me | solution 1 for syracuse_cycle_window_descends_mod_12288_lanes_0_3
-- status  : ACCEPTED   (prove)
-- author  : @dschobel
-- created : 2026-12-02T13:49:35.965326+00:00
-- url     : https://prove2.me/submissions/98996574-8580-4442-860e-9c9635e1bf0c


import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Logic.Function.Iterate
import Definitions.hex_2d.hex_5f.Def_syracuseStep

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 16000

/- Packed shortcut checker and correctness lemmas adapted from Jie Luo's
   Prove2Me submission 28a3dca0-0ab1-437f-9f85-d34943998432.
   Here each 72-bit lane retains the original guard and first-descent test.
   Independent batches of 8192 starts bound kernel memory during verification. -/

/- Kernel-verified packed Collatz certificate. Every arithmetic lane is separated by 72 bits;
   the proof below relates the guard bit and active mask to the individual trajectories. -/

private abbrev base : ℕ := 2^72

private def pack : List ℕ → ℕ
  | [] => 0
  | u::us => u + base * pack us

private theorem land_cons {a b A B : ℕ} (ha : a < base) (hb : b < base) :
    (a+base*A) &&& (b+base*B) = (a&&&b)+base*(A&&&B) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h : a &&& b < base := Nat.and_le_left.trans_lt ha
  rw [Nat.testBit_and]
  simp only [Nat.add_comm _ (base*_), Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ h]
  split <;> rw [Nat.testBit_and]

private theorem pack_and_map {α : Type*} (xs : List α) (f v : α → ℕ)
    (hf : ∀ x ∈ xs, f x < base) (hv : ∀ x ∈ xs, v x < base) :
    pack (xs.map f) &&& pack (xs.map v) = pack (xs.map fun x => f x &&& v x) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [List.map_cons, pack]
    rw [land_cons (hf x List.mem_cons_self) (hv x List.mem_cons_self),
      ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
         (fun y hy => hv y (List.mem_cons_of_mem _ hy))]

private theorem pack_add_map {α : Type*} (xs : List α) (f v : α → ℕ) :
    pack (xs.map f) + pack (xs.map v) = pack (xs.map fun x => f x + v x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,pack,← ih]
    ring1

private theorem pack_mul_map {α : Type*} (xs : List α) (f : α → ℕ) (c : ℕ) :
    c * pack (xs.map f) = pack (xs.map fun x => c * f x) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [List.map_cons,pack,← ih]
    ring1

private def step (x : ℕ) : ℕ := if x%2=0 then x/2 else (3*x+1)/2

theorem packed_shortcut_step_sound (xs : List ℕ) (hs : ∀ x ∈ xs, x < base) :
    let one := pack (xs.map fun _ => 1)
    let p := pack xs
    let odd := p &&& one
    (p+2*(p &&& (odd*(base-1)))+odd) >>> 1 = pack (xs.map step) := by
  dsimp only
  have hOdd : pack xs &&& pack (xs.map fun _ => 1) = pack (xs.map fun x => x%2) := by
    simpa using pack_and_map xs (fun x => x) (fun _ => 1) hs (fun _ _ => by decide)
  have hSelect (x : ℕ) (hx : x < base) : x &&& ((base-1)*(x%2)) =
      (if x%2=0 then 0 else x) := by
    by_cases h : x%2=0
    · simp [h]
    · have h1 : x%2=1 := by omega
      rw [h1]
      simp only [mul_one, one_ne_zero, if_false]
      change x &&& (2^72-1) = x
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  rw [hOdd, Nat.mul_comm _ (base-1), pack_mul_map]
  have hBound (x : ℕ) : (base-1)*(x%2) < base := by
    rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h] <;> decide
  have hGate : pack xs &&& pack (xs.map fun x => (base-1)*(x%2)) =
       pack (xs.map fun x => if x%2=0 then 0 else x) := by
    calc
      _ = pack (xs.map fun x => x &&& ((base-1)*(x%2))) := by
        simpa using pack_and_map xs (fun x => x) (fun x => (base-1)*(x%2)) hs (fun x _ => hBound x)
      _ = _ := by congr 1; exact List.map_congr_left (fun x hx => hSelect x (hs x hx))
  rw [hGate,pack_mul_map]
  have hSum : pack xs+pack (xs.map fun x => 2*(if x%2=0 then 0 else x)) =
      pack (xs.map fun x => x+2*(if x%2=0 then 0 else x)) := by
    simpa using pack_add_map xs (fun x => x) (fun x => 2*(if x%2=0 then 0 else x))
  rw [hSum,pack_add_map, Nat.shiftRight_eq_div_pow, pow_one]
  have hNum : pack (xs.map fun x => x+2*(if x%2=0 then 0 else x)+x%2) = 2*pack (xs.map step) := by
    rw [pack_mul_map]
    congr 1
    apply List.map_congr_left
    intro x _
    by_cases h : x%2=0
    · simp [h,step]; omega
    · have h1 : x%2=1 := by omega
      simp [h1,step]
      omega
  rw [hNum,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]


private abbrev guardBit : ℕ := 2^70

private theorem guard_extract {v : ℕ} (hv : v < 2*guardBit) :
    v &&& guardBit = if guardBit ≤ v then guardBit else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i = 70
  · subst i
    have hb : guardBit.testBit 70 = true := by decide
    rw [Nat.testBit_and, hb, Bool.and_true]
    by_cases h : guardBit ≤ v
    · rw [if_pos h, hb]
      exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h
        (show v < 2*guardBit from hv)
    · rw [if_neg h, Nat.zero_testBit]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_not_ge h)
  · have hb : guardBit.testBit i = false := by
      change (2^70 : ℕ).testBit i = false
      rw [Nat.testBit_two_pow,decide_eq_false_iff_not]; exact Ne.symm hi
    rw [Nat.testBit_and,hb,Bool.and_false]
    split <;> simp [hb]

theorem packed_comparison_sound {α : Type*} (xs : List α) (u v : α → ℕ)
    (hu : ∀ x ∈ xs, u x < guardBit) (hv : ∀ x ∈ xs, v x ≤ guardBit) :
    let y := pack (xs.map u)
    let start := pack (xs.map v)
    let guard := guardBit*pack (xs.map fun _ => 1)
    ((y+guard-start) &&& guard) >>> 70 =
      pack (xs.map fun x => if v x ≤ u x then 1 else 0) := by
  dsimp only
  let d (x : α) := u x + guardBit - v x
  have hd : pack (xs.map d) =
      pack (xs.map u) + guardBit*pack (xs.map fun _ => 1) - pack (xs.map v) := by
    apply Nat.eq_sub_of_add_eq
    rw [pack_mul_map, pack_add_map, pack_add_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    have hxv := hv x hx
    simp [d]
    omega
  rw [← hd,pack_mul_map]
  have hd2 (x : α) (hx : x ∈ xs) : d x < 2*guardBit := by
    have h := hu x hx
    dsimp [d]
    omega
  have hGuard (x : α) : guardBit*1 < base := by decide
  have hB (x : α) (hx : x ∈ xs) : d x < base :=
    (hd2 x hx).trans (by decide)
  rw [pack_and_map xs d (fun _ => guardBit*1) hB (fun x _ => hGuard x)]
  have hm :
      pack (xs.map fun x => d x &&& (guardBit*1)) =
        pack (xs.map fun x => guardBit * (if v x ≤ u x then 1 else 0)) := by
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [mul_one,guard_extract (hd2 x hx)]
    have hxv := hv x hx
    have heq : guardBit ≤ d x ↔ v x ≤ u x := by dsimp [d]; omega
    by_cases h : v x ≤ u x <;> simp [heq,h]
  rw [hm,← pack_mul_map,Nat.shiftRight_eq_div_pow]
  exact Nat.mul_div_cancel_left _ (by decide : 0 < guardBit)


private theorem pack_zero_all {α : Type*} (xs : List α) (f : α → ℕ)
    (hz : pack (xs.map f) = 0) : ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change f x + base * pack (xs.map f) = 0 at hz
    have ha : f x = 0 := by omega
    have hzero : base * pack (xs.map f) = 0 := by omega
    have hrest : pack (xs.map f) = 0 := (Nat.mul_eq_zero.mp hzero).resolve_left (by decide)
    intro y hy
    rcases List.mem_cons.mp hy with he | htail
    · rwa [he]
    · exact ih hrest y htail

theorem packed_guard_sound {α : Type*} (xs : List α) (u : α → ℕ)
    (hu : ∀ x ∈ xs, u x < 2*guardBit)
    (check : pack (xs.map u) &&& (guardBit*pack (xs.map fun _ => 1)) = 0) :
    ∀ x ∈ xs, u x < guardBit := by
  rw [pack_mul_map, pack_and_map xs u (fun _ => guardBit*1)] at check
  · intro x hx
    have hbit := pack_zero_all xs _ check x hx
    rw [mul_one,guard_extract (hu x hx)] at hbit
    by_contra hn
    have hge : guardBit ≤ u x := Nat.le_of_not_gt hn
    rw [if_pos hge] at hbit
    exact (by decide : guardBit ≠ 0) hbit
  · intro x hx
    exact (hu x hx).trans (by decide)
  · intro _ _
    decide


private def gate (x one : ℕ) : ℕ :=
  let odd := x &&& one
  (x+2*(x &&& (odd*(base-1)))+odd) >>> 1

private def checker (one start guard : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, active => active == 0
  | n+1, x, active =>
    let y := gate x one
    if y &&& guard != 0 then false else
      let keep := active &&& (((y+guard-start) &&& guard) >>> 70)
      if keep == 0 then true else checker one start guard n (y &&& (keep*(base-1))) keep

private def flag (b : Bool) : ℕ := if b then 1 else 0

private theorem flag_lt (b : Bool) : flag b < base := by cases b <;> decide

private theorem flag_and (p q : Bool) : flag p &&& flag q = flag (p && q) := by
  cases p <;> cases q <;> decide

private theorem mask_when {α : Type*} (xs : List α) (v : α → ℕ) (p : α → Bool)
    (hv : ∀ x ∈ xs, v x < base) :
    pack (xs.map v) &&& (pack (xs.map fun x => flag (p x))*(base-1)) =
      pack (xs.map fun x => if p x then v x else 0) := by
  rw [Nat.mul_comm _ (base-1), pack_mul_map]
  have hflag (x : α) : (base-1)*flag (p x) < base := by cases p x <;> decide
  rw [pack_and_map _ _ _ hv (fun x _ => hflag x)]
  congr 1
  apply List.map_congr_left
  intro x hx
  cases p x
  · simp [flag]
  · simp only [flag,if_true,mul_one]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (hv x hx)

private theorem step_lt_guardDouble (x : ℕ) (hx : x < guardBit) :
    step x < 2 * guardBit := by
  unfold step
  split <;> omega

private theorem no_active_drops {xs : List ℕ} (a : ℕ → Bool) (v : ℕ → ℕ)
    (h0 : pack (xs.map fun s => flag (a s)) = 0)
    (h : ∀ s ∈ xs, if a s then ∃ j : ℕ, step^[j] s = v s else ∃ j : ℕ, step^[j] s < s) :
    ∀ s ∈ xs, ∃ j : ℕ, step^[j] s < s := by
  intro s hs
  have ha := pack_zero_all xs _ h0 s hs
  have hb : a s = false := by
    cases hcase : a s <;> simp [flag,hcase] at ha ⊢
  simpa [hb] using h s hs

private theorem checker_sound_aux (xs : List ℕ) (k : ℕ)
    (hs : ∀ s ∈ xs, s < guardBit)
    (a : ℕ → Bool) (v : ℕ → ℕ)
    (hv : ∀ s ∈ xs, v s < guardBit)
    (reach : ∀ s ∈ xs, if a s then ∃ j : ℕ, step^[j] s = v s else ∃ j : ℕ, step^[j] s < s)
    (hCheck : checker (pack (xs.map fun _ => 1)) (pack xs) (guardBit*pack (xs.map fun _ => 1))
        k (pack (xs.map v)) (pack (xs.map fun s => flag (a s))) = true) :
    ∀ s ∈ xs, ∃ j : ℕ, step^[j] s < s := by
  induction k generalizing a v with
  | zero =>
    change (pack (xs.map fun s => flag (a s)) == 0) = true at hCheck
    exact no_active_drops a v (beq_iff_eq.mp hCheck) reach
  | succ k ih =>
    let u (s : ℕ) := step (v s)
    have hu : ∀ s ∈ xs, u s < 2*guardBit := fun s hs => step_lt_guardDouble _ (hv s hs)
    have hGate : gate (pack (xs.map v)) (pack (xs.map fun _ => 1)) = pack (xs.map u) := by
      have h := packed_shortcut_step_sound (xs.map v) (by
        intro x hx
        obtain ⟨s,hm,rfl⟩ := List.mem_map.mp hx
        exact (hv s hm).trans (by decide))
      simpa only [gate,List.map_map,Function.comp_def,u] using h
    have hU (s : ℕ) (hs : s ∈ xs) : u s < base := (hu s hs).trans (by decide)
    simp only [checker] at hCheck
    rw [hGate] at hCheck
    split at hCheck
    next h => contradiction
    next h =>
      have hNo : pack (xs.map u) &&& (guardBit*pack (xs.map fun _ => 1)) = 0 := by
        by_contra hn
        exact h (bne_iff_ne.mpr hn)
      have hu' := packed_guard_sound xs u hu hNo
      have hCompare := packed_comparison_sound xs u (fun s => s) hu' (fun s h => (hs s h).le)
      have hCompare' :
          ((pack (xs.map u)+guardBit*pack (xs.map fun _ => 1)-pack xs) &&&
            (guardBit*pack (xs.map fun _ => 1))) >>> 70 =
            pack (xs.map fun s => flag (decide (s ≤ u s))) := by
        simpa [flag] using hCompare
      rw [hCompare'] at hCheck
      let a' (s : ℕ) := a s && decide (s ≤ u s)
      have hKeep :
          pack (xs.map fun s => flag (a s)) &&& pack (xs.map fun s => flag (decide (s ≤ u s))) =
            pack (xs.map fun s => flag (a' s)) := by
        rw [pack_and_map _ _ _ (fun s _ => flag_lt _) (fun s _ => flag_lt _)]
        congr 1
        apply List.map_congr_left
        intro s _
        exact flag_and _ _
      rw [hKeep] at hCheck
      let v' (s : ℕ) := if a' s then u s else 0
      have hv' : ∀ s ∈ xs, v' s < guardBit := by
        intro s hs
        dsimp [v']
        split
        · exact hu' s hs
        · decide
      have hReach : ∀ s ∈ xs,
          if a' s then ∃ j : ℕ, step^[j] s = v' s else ∃ j : ℕ, step^[j] s < s := by
        intro s hs
        cases hb : a s
        · simpa [a',hb] using reach s hs
        · have hOld : ∃ j : ℕ, step^[j] s = v s := by simpa [hb] using reach s hs
          obtain ⟨j,hj⟩ := hOld
          have huEq : step^[j+1] s = u s := by rw [Function.iterate_succ_apply',hj]
          by_cases h : s ≤ u s
          · exact (by simpa [a',hb,h,v'] using (show ∃ j, step^[j] s = u s from ⟨j+1,huEq⟩))
          · exact (by simpa [a',hb,h,v'] using (show ∃ j, step^[j] s < s from ⟨j+1,huEq.trans_lt (by omega)⟩))
      split at hCheck
      next h0 =>
        exact no_active_drops a' v' (beq_iff_eq.mp h0) hReach
      next _ =>
        rw [mask_when xs u a' hU] at hCheck
        exact ih a' v' hv' hReach hCheck

theorem packed_checker_sound (xs : List ℕ) (k : ℕ)
    (hs : ∀ s ∈ xs, s < guardBit)
    (hCheck : let one := pack (xs.map fun _ => 1)
              let start := pack xs
              checker one start (guardBit*one) k start one = true) :
    ∀ s ∈ xs, ∃ j : ℕ, step^[j] s < s := by
  apply checker_sound_aux xs k hs (fun _ => true) (fun s => s) hs
  · intro s h
    exact ⟨0,rfl⟩
  · simpa [flag] using hCheck


private theorem pack_append (as bs : List ℕ) :
    pack (as ++ bs) = pack as + base^as.length*pack bs := by
  induction as with
  | nil => simp [pack]
  | cons a as ih =>
    simp only [List.cons_append,pack,ih,List.length_cons,pow_succ]
    ring1

private def squareProgression (a t : ℕ) : ℕ → List ℕ
  | 0 => [a]
  | k+1 =>
    let begin := squareProgression a t k
    begin ++ begin.map (fun x => x + (2^k)*t)

private theorem square_length (a t k : ℕ) : (squareProgression a t k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [squareProgression,List.length_append,List.length_map,ih,pow_succ]; omega

private theorem square_mem (a t k x : ℕ) :
    x ∈ squareProgression a t k ↔ ∃ i < 2^k, x = a+t*i := by
  induction k generalizing x with
  | zero =>
    simp only [squareProgression,List.mem_singleton,pow_zero]
    constructor
    · intro h; exact ⟨0, by decide, by simpa using h⟩
    · rintro ⟨i,hi,h⟩
      have he : i=0 := by omega
      simpa [he] using h
  | succ k ih =>
    simp only [squareProgression,List.mem_append,List.mem_map]
    constructor
    · intro h
      rcases h with h|⟨y,hy,hx⟩
      · obtain ⟨i,hi,h⟩ := (ih x).mp h
        exact ⟨i,by rw [pow_succ]; omega,h⟩
      · obtain ⟨i,hi,he⟩ := (ih y).mp hy
        refine ⟨i+2^k,by rw [pow_succ]; omega,?_⟩
        rw [←hx,he]
        ring1
    · rintro ⟨i,hi,rfl⟩
      by_cases h : i < 2^k
      · exact Or.inl ((ih _).mpr ⟨i,h,rfl⟩)
      · have he : i-2^k < 2^k := by rw [pow_succ] at hi; omega
        refine Or.inr ⟨a+t*(i-2^k),(ih _).mpr ⟨i-2^k,he,rfl⟩,?_⟩
        calc
          _ = a+t*((i-2^k)+2^k) := by ring1
          _ = _ := by rw [Nat.sub_add_cancel (Nat.le_of_not_gt h)]

private def fastProgression (a t : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a,1)
  | k+1 =>
    let p := fastProgression a t k
    let sh := 1 <<< (72*2^k)
    (p.1+sh*(p.1+(2^k*t)*p.2), p.2+sh*p.2)

private theorem fastProgression_eq (a t k : ℕ) :
    fastProgression a t k =
      (pack (squareProgression a t k), pack ((squareProgression a t k).map fun _ => 1)) := by
  induction k with
  | zero => simp [fastProgression,squareProgression,pack]
  | succ k ih =>
    simp only [fastProgression,ih,squareProgression,List.map_append,List.map_map,
      Function.comp_def,pack_append,List.length_map,square_length,Nat.shiftLeft_eq,one_mul]
    rw [pow_mul]
    congr 2
    have ha : pack (squareProgression a t k) + (2^k*t) * pack ((squareProgression a t k).map fun _ => 1) =
        pack ((squareProgression a t k).map fun x => x+2^k*t) := by
      rw [pack_mul_map]
      simpa only [List.map_id',mul_one] using (pack_add_map (squareProgression a t k) (fun x => x) (fun _ => 2^k*t))
    rw [ha]

private def certifyProgression (a t k steps : ℕ) : Bool :=
  let p := fastProgression a t k
  checker p.2 p.1 (guardBit*p.2) steps p.1 p.2

theorem packed_progression_checker_sound (a t k steps i : ℕ) (hi : i < 2^k)
    (hbound : a + t*(2^k) ≤ guardBit)
    (positive : 0 < t)
    (hcheck : certifyProgression a t k steps = true) :
    ∃ j : ℕ, step^[j] (a+t*i) < a+t*i := by
  rw [certifyProgression,fastProgression_eq] at hcheck
  have hx (x : ℕ) (hx : x ∈ squareProgression a t k) : x < guardBit := by
    obtain ⟨i,hi,rfl⟩ := (square_mem a t k x).mp hx
    exact (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hi positive) a).trans_le hbound
  exact packed_checker_sound _ _ hx hcheck _ ((square_mem a t k _).mpr ⟨i,hi,rfl⟩)

private def oddPart (n : ℕ) : ℕ := ordCompl[2] n

private theorem oddPart_half (n : ℕ) :
    ∃ k : ℕ, syracuseStep^[k] (oddPart n) = oddPart (step n) := by
  by_cases he : n % 2 = 0
  · refine ⟨0, ?_⟩
    simpa [oddPart, step, he] using
      (Nat.ordCompl_div_of_dvd Nat.prime_two (Nat.dvd_of_mod_eq_zero he)).symm
  · have ho : oddPart n = n :=
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd n Nat.prime_two).mpr (Or.inr (by omega))
    refine ⟨1, ?_⟩
    rw [ho, Function.iterate_one]
    simpa [syracuseStep, oddPart, step, he] using
      (Nat.ordCompl_div_of_dvd Nat.prime_two (show 2 ∣ 3*n+1 by omega)).symm

private theorem liftHalf (n j : ℕ) :
    ∃ k : ℕ, syracuseStep^[k] (oddPart n) = oddPart (step^[j] n) := by
  induction j with
  | zero => exact ⟨0,rfl⟩
  | succ j ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := oddPart_half (step^[j] n)
    exact ⟨l+k, by rw [Function.iterate_add_apply, hk, Function.iterate_succ_apply', hl]⟩



private theorem batchLaneSound (a x : ℕ) (hl : a ≤ x) (hu : x < a+12288*360448)
    (ha : a ≤ 1300000000) (hr : x%12288 = a%12288) (ho : x%2=1)
    (hc : ∀ j : Fin 44,
      certifyProgression (a+12288*(8192*j.val)) 12288 13 768 = true) :
    ∃ t : ℕ, syracuseStep^[t] x < x := by
  let q := (x-a)/12288
  let g := q/8192
  let i := q%8192
  have hq : x = a+12288*q := by dsimp [q]; omega
  have hg : g < 44 := by dsimp [g]; omega
  have hi : i < 2^13 := by dsimp [i]; omega
  have hx : x = (a+12288*(8192*g)) + 12288*i := by dsimp [g,i]; omega
  have hb : (a+12288*(8192*g))+12288*2^13 ≤ guardBit := by dsimp [guardBit]; omega
  obtain ⟨j,hj⟩ := packed_progression_checker_sound _ _ _ _ i hi hb (by decide) (hc ⟨g,hg⟩)
  rw [← hx] at hj
  obtain ⟨t,ht⟩ := liftHalf x j
  have he : oddPart x = x :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by omega))
  rw [he] at ht
  exact ⟨t,(ht.trans_le (Nat.div_le_self _ _)).trans_lt hj⟩

private theorem checked31_0 : certifyProgression (1291849759+12288*(8192*0)) 12288 13 768 = true := by decide +kernel

private theorem checked31_1 : certifyProgression (1291849759+12288*(8192*1)) 12288 13 768 = true := by decide +kernel

private theorem checked31_2 : certifyProgression (1291849759+12288*(8192*2)) 12288 13 768 = true := by decide +kernel

private theorem checked31_3 : certifyProgression (1291849759+12288*(8192*3)) 12288 13 768 = true := by decide +kernel

private theorem checked31_4 : certifyProgression (1291849759+12288*(8192*4)) 12288 13 768 = true := by decide +kernel

private theorem checked31_5 : certifyProgression (1291849759+12288*(8192*5)) 12288 13 768 = true := by decide +kernel

private theorem checked31_6 : certifyProgression (1291849759+12288*(8192*6)) 12288 13 768 = true := by decide +kernel

private theorem checked31_7 : certifyProgression (1291849759+12288*(8192*7)) 12288 13 768 = true := by decide +kernel

private theorem checked31_8 : certifyProgression (1291849759+12288*(8192*8)) 12288 13 768 = true := by decide +kernel

private theorem checked31_9 : certifyProgression (1291849759+12288*(8192*9)) 12288 13 768 = true := by decide +kernel

private theorem checked31_10 : certifyProgression (1291849759+12288*(8192*10)) 12288 13 768 = true := by decide +kernel

private theorem checked31_11 : certifyProgression (1291849759+12288*(8192*11)) 12288 13 768 = true := by decide +kernel

private theorem checked31_12 : certifyProgression (1291849759+12288*(8192*12)) 12288 13 768 = true := by decide +kernel

private theorem checked31_13 : certifyProgression (1291849759+12288*(8192*13)) 12288 13 768 = true := by decide +kernel

private theorem checked31_14 : certifyProgression (1291849759+12288*(8192*14)) 12288 13 768 = true := by decide +kernel

private theorem checked31_15 : certifyProgression (1291849759+12288*(8192*15)) 12288 13 768 = true := by decide +kernel

private theorem checked31_16 : certifyProgression (1291849759+12288*(8192*16)) 12288 13 768 = true := by decide +kernel

private theorem checked31_17 : certifyProgression (1291849759+12288*(8192*17)) 12288 13 768 = true := by decide +kernel

private theorem checked31_18 : certifyProgression (1291849759+12288*(8192*18)) 12288 13 768 = true := by decide +kernel

private theorem checked31_19 : certifyProgression (1291849759+12288*(8192*19)) 12288 13 768 = true := by decide +kernel

private theorem checked31_20 : certifyProgression (1291849759+12288*(8192*20)) 12288 13 768 = true := by decide +kernel

private theorem checked31_21 : certifyProgression (1291849759+12288*(8192*21)) 12288 13 768 = true := by decide +kernel

private theorem checked31_22 : certifyProgression (1291849759+12288*(8192*22)) 12288 13 768 = true := by decide +kernel

private theorem checked31_23 : certifyProgression (1291849759+12288*(8192*23)) 12288 13 768 = true := by decide +kernel

private theorem checked31_24 : certifyProgression (1291849759+12288*(8192*24)) 12288 13 768 = true := by decide +kernel

private theorem checked31_25 : certifyProgression (1291849759+12288*(8192*25)) 12288 13 768 = true := by decide +kernel

private theorem checked31_26 : certifyProgression (1291849759+12288*(8192*26)) 12288 13 768 = true := by decide +kernel

private theorem checked31_27 : certifyProgression (1291849759+12288*(8192*27)) 12288 13 768 = true := by decide +kernel

private theorem checked31_28 : certifyProgression (1291849759+12288*(8192*28)) 12288 13 768 = true := by decide +kernel

private theorem checked31_29 : certifyProgression (1291849759+12288*(8192*29)) 12288 13 768 = true := by decide +kernel

private theorem checked31_30 : certifyProgression (1291849759+12288*(8192*30)) 12288 13 768 = true := by decide +kernel

private theorem checked31_31 : certifyProgression (1291849759+12288*(8192*31)) 12288 13 768 = true := by decide +kernel

private theorem checked31_32 : certifyProgression (1291849759+12288*(8192*32)) 12288 13 768 = true := by decide +kernel

private theorem checked31_33 : certifyProgression (1291849759+12288*(8192*33)) 12288 13 768 = true := by decide +kernel

private theorem checked31_34 : certifyProgression (1291849759+12288*(8192*34)) 12288 13 768 = true := by decide +kernel

private theorem checked31_35 : certifyProgression (1291849759+12288*(8192*35)) 12288 13 768 = true := by decide +kernel

private theorem checked31_36 : certifyProgression (1291849759+12288*(8192*36)) 12288 13 768 = true := by decide +kernel

private theorem checked31_37 : certifyProgression (1291849759+12288*(8192*37)) 12288 13 768 = true := by decide +kernel

private theorem checked31_38 : certifyProgression (1291849759+12288*(8192*38)) 12288 13 768 = true := by decide +kernel

private theorem checked31_39 : certifyProgression (1291849759+12288*(8192*39)) 12288 13 768 = true := by decide +kernel

private theorem checked31_40 : certifyProgression (1291849759+12288*(8192*40)) 12288 13 768 = true := by decide +kernel

private theorem checked31_41 : certifyProgression (1291849759+12288*(8192*41)) 12288 13 768 = true := by decide +kernel

private theorem checked31_42 : certifyProgression (1291849759+12288*(8192*42)) 12288 13 768 = true := by decide +kernel

private theorem checked31_43 : certifyProgression (1291849759+12288*(8192*43)) 12288 13 768 = true := by decide +kernel

private theorem lane31 (j : Fin 44) : certifyProgression (1291849759+12288*(8192*j.val)) 12288 13 768 = true := by
  rcases j with ⟨m,hm⟩
  have he : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 ∨ m = 34 ∨ m = 35 ∨ m = 36 ∨ m = 37 ∨ m = 38 ∨ m = 39 ∨ m = 40 ∨ m = 41 ∨ m = 42 ∨ m = 43 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checked31_0
  · exact checked31_1
  · exact checked31_2
  · exact checked31_3
  · exact checked31_4
  · exact checked31_5
  · exact checked31_6
  · exact checked31_7
  · exact checked31_8
  · exact checked31_9
  · exact checked31_10
  · exact checked31_11
  · exact checked31_12
  · exact checked31_13
  · exact checked31_14
  · exact checked31_15
  · exact checked31_16
  · exact checked31_17
  · exact checked31_18
  · exact checked31_19
  · exact checked31_20
  · exact checked31_21
  · exact checked31_22
  · exact checked31_23
  · exact checked31_24
  · exact checked31_25
  · exact checked31_26
  · exact checked31_27
  · exact checked31_28
  · exact checked31_29
  · exact checked31_30
  · exact checked31_31
  · exact checked31_32
  · exact checked31_33
  · exact checked31_34
  · exact checked31_35
  · exact checked31_36
  · exact checked31_37
  · exact checked31_38
  · exact checked31_39
  · exact checked31_40
  · exact checked31_41
  · exact checked31_42
  · exact checked31_43

private theorem checked47_0 : certifyProgression (1291849775+12288*(8192*0)) 12288 13 768 = true := by decide +kernel

private theorem checked47_1 : certifyProgression (1291849775+12288*(8192*1)) 12288 13 768 = true := by decide +kernel

private theorem checked47_2 : certifyProgression (1291849775+12288*(8192*2)) 12288 13 768 = true := by decide +kernel

private theorem checked47_3 : certifyProgression (1291849775+12288*(8192*3)) 12288 13 768 = true := by decide +kernel

private theorem checked47_4 : certifyProgression (1291849775+12288*(8192*4)) 12288 13 768 = true := by decide +kernel

private theorem checked47_5 : certifyProgression (1291849775+12288*(8192*5)) 12288 13 768 = true := by decide +kernel

private theorem checked47_6 : certifyProgression (1291849775+12288*(8192*6)) 12288 13 768 = true := by decide +kernel

private theorem checked47_7 : certifyProgression (1291849775+12288*(8192*7)) 12288 13 768 = true := by decide +kernel

private theorem checked47_8 : certifyProgression (1291849775+12288*(8192*8)) 12288 13 768 = true := by decide +kernel

private theorem checked47_9 : certifyProgression (1291849775+12288*(8192*9)) 12288 13 768 = true := by decide +kernel

private theorem checked47_10 : certifyProgression (1291849775+12288*(8192*10)) 12288 13 768 = true := by decide +kernel

private theorem checked47_11 : certifyProgression (1291849775+12288*(8192*11)) 12288 13 768 = true := by decide +kernel

private theorem checked47_12 : certifyProgression (1291849775+12288*(8192*12)) 12288 13 768 = true := by decide +kernel

private theorem checked47_13 : certifyProgression (1291849775+12288*(8192*13)) 12288 13 768 = true := by decide +kernel

private theorem checked47_14 : certifyProgression (1291849775+12288*(8192*14)) 12288 13 768 = true := by decide +kernel

private theorem checked47_15 : certifyProgression (1291849775+12288*(8192*15)) 12288 13 768 = true := by decide +kernel

private theorem checked47_16 : certifyProgression (1291849775+12288*(8192*16)) 12288 13 768 = true := by decide +kernel

private theorem checked47_17 : certifyProgression (1291849775+12288*(8192*17)) 12288 13 768 = true := by decide +kernel

private theorem checked47_18 : certifyProgression (1291849775+12288*(8192*18)) 12288 13 768 = true := by decide +kernel

private theorem checked47_19 : certifyProgression (1291849775+12288*(8192*19)) 12288 13 768 = true := by decide +kernel

private theorem checked47_20 : certifyProgression (1291849775+12288*(8192*20)) 12288 13 768 = true := by decide +kernel

private theorem checked47_21 : certifyProgression (1291849775+12288*(8192*21)) 12288 13 768 = true := by decide +kernel

private theorem checked47_22 : certifyProgression (1291849775+12288*(8192*22)) 12288 13 768 = true := by decide +kernel

private theorem checked47_23 : certifyProgression (1291849775+12288*(8192*23)) 12288 13 768 = true := by decide +kernel

private theorem checked47_24 : certifyProgression (1291849775+12288*(8192*24)) 12288 13 768 = true := by decide +kernel

private theorem checked47_25 : certifyProgression (1291849775+12288*(8192*25)) 12288 13 768 = true := by decide +kernel

private theorem checked47_26 : certifyProgression (1291849775+12288*(8192*26)) 12288 13 768 = true := by decide +kernel

private theorem checked47_27 : certifyProgression (1291849775+12288*(8192*27)) 12288 13 768 = true := by decide +kernel

private theorem checked47_28 : certifyProgression (1291849775+12288*(8192*28)) 12288 13 768 = true := by decide +kernel

private theorem checked47_29 : certifyProgression (1291849775+12288*(8192*29)) 12288 13 768 = true := by decide +kernel

private theorem checked47_30 : certifyProgression (1291849775+12288*(8192*30)) 12288 13 768 = true := by decide +kernel

private theorem checked47_31 : certifyProgression (1291849775+12288*(8192*31)) 12288 13 768 = true := by decide +kernel

private theorem checked47_32 : certifyProgression (1291849775+12288*(8192*32)) 12288 13 768 = true := by decide +kernel

private theorem checked47_33 : certifyProgression (1291849775+12288*(8192*33)) 12288 13 768 = true := by decide +kernel

private theorem checked47_34 : certifyProgression (1291849775+12288*(8192*34)) 12288 13 768 = true := by decide +kernel

private theorem checked47_35 : certifyProgression (1291849775+12288*(8192*35)) 12288 13 768 = true := by decide +kernel

private theorem checked47_36 : certifyProgression (1291849775+12288*(8192*36)) 12288 13 768 = true := by decide +kernel

private theorem checked47_37 : certifyProgression (1291849775+12288*(8192*37)) 12288 13 768 = true := by decide +kernel

private theorem checked47_38 : certifyProgression (1291849775+12288*(8192*38)) 12288 13 768 = true := by decide +kernel

private theorem checked47_39 : certifyProgression (1291849775+12288*(8192*39)) 12288 13 768 = true := by decide +kernel

private theorem checked47_40 : certifyProgression (1291849775+12288*(8192*40)) 12288 13 768 = true := by decide +kernel

private theorem checked47_41 : certifyProgression (1291849775+12288*(8192*41)) 12288 13 768 = true := by decide +kernel

private theorem checked47_42 : certifyProgression (1291849775+12288*(8192*42)) 12288 13 768 = true := by decide +kernel

private theorem checked47_43 : certifyProgression (1291849775+12288*(8192*43)) 12288 13 768 = true := by decide +kernel

private theorem lane47 (j : Fin 44) : certifyProgression (1291849775+12288*(8192*j.val)) 12288 13 768 = true := by
  rcases j with ⟨m,hm⟩
  have he : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 ∨ m = 34 ∨ m = 35 ∨ m = 36 ∨ m = 37 ∨ m = 38 ∨ m = 39 ∨ m = 40 ∨ m = 41 ∨ m = 42 ∨ m = 43 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checked47_0
  · exact checked47_1
  · exact checked47_2
  · exact checked47_3
  · exact checked47_4
  · exact checked47_5
  · exact checked47_6
  · exact checked47_7
  · exact checked47_8
  · exact checked47_9
  · exact checked47_10
  · exact checked47_11
  · exact checked47_12
  · exact checked47_13
  · exact checked47_14
  · exact checked47_15
  · exact checked47_16
  · exact checked47_17
  · exact checked47_18
  · exact checked47_19
  · exact checked47_20
  · exact checked47_21
  · exact checked47_22
  · exact checked47_23
  · exact checked47_24
  · exact checked47_25
  · exact checked47_26
  · exact checked47_27
  · exact checked47_28
  · exact checked47_29
  · exact checked47_30
  · exact checked47_31
  · exact checked47_32
  · exact checked47_33
  · exact checked47_34
  · exact checked47_35
  · exact checked47_36
  · exact checked47_37
  · exact checked47_38
  · exact checked47_39
  · exact checked47_40
  · exact checked47_41
  · exact checked47_42
  · exact checked47_43

private theorem checked71_0 : certifyProgression (1291849799+12288*(8192*0)) 12288 13 768 = true := by decide +kernel

private theorem checked71_1 : certifyProgression (1291849799+12288*(8192*1)) 12288 13 768 = true := by decide +kernel

private theorem checked71_2 : certifyProgression (1291849799+12288*(8192*2)) 12288 13 768 = true := by decide +kernel

private theorem checked71_3 : certifyProgression (1291849799+12288*(8192*3)) 12288 13 768 = true := by decide +kernel

private theorem checked71_4 : certifyProgression (1291849799+12288*(8192*4)) 12288 13 768 = true := by decide +kernel

private theorem checked71_5 : certifyProgression (1291849799+12288*(8192*5)) 12288 13 768 = true := by decide +kernel

private theorem checked71_6 : certifyProgression (1291849799+12288*(8192*6)) 12288 13 768 = true := by decide +kernel

private theorem checked71_7 : certifyProgression (1291849799+12288*(8192*7)) 12288 13 768 = true := by decide +kernel

private theorem checked71_8 : certifyProgression (1291849799+12288*(8192*8)) 12288 13 768 = true := by decide +kernel

private theorem checked71_9 : certifyProgression (1291849799+12288*(8192*9)) 12288 13 768 = true := by decide +kernel

private theorem checked71_10 : certifyProgression (1291849799+12288*(8192*10)) 12288 13 768 = true := by decide +kernel

private theorem checked71_11 : certifyProgression (1291849799+12288*(8192*11)) 12288 13 768 = true := by decide +kernel

private theorem checked71_12 : certifyProgression (1291849799+12288*(8192*12)) 12288 13 768 = true := by decide +kernel

private theorem checked71_13 : certifyProgression (1291849799+12288*(8192*13)) 12288 13 768 = true := by decide +kernel

private theorem checked71_14 : certifyProgression (1291849799+12288*(8192*14)) 12288 13 768 = true := by decide +kernel

private theorem checked71_15 : certifyProgression (1291849799+12288*(8192*15)) 12288 13 768 = true := by decide +kernel

private theorem checked71_16 : certifyProgression (1291849799+12288*(8192*16)) 12288 13 768 = true := by decide +kernel

private theorem checked71_17 : certifyProgression (1291849799+12288*(8192*17)) 12288 13 768 = true := by decide +kernel

private theorem checked71_18 : certifyProgression (1291849799+12288*(8192*18)) 12288 13 768 = true := by decide +kernel

private theorem checked71_19 : certifyProgression (1291849799+12288*(8192*19)) 12288 13 768 = true := by decide +kernel

private theorem checked71_20 : certifyProgression (1291849799+12288*(8192*20)) 12288 13 768 = true := by decide +kernel

private theorem checked71_21 : certifyProgression (1291849799+12288*(8192*21)) 12288 13 768 = true := by decide +kernel

private theorem checked71_22 : certifyProgression (1291849799+12288*(8192*22)) 12288 13 768 = true := by decide +kernel

private theorem checked71_23 : certifyProgression (1291849799+12288*(8192*23)) 12288 13 768 = true := by decide +kernel

private theorem checked71_24 : certifyProgression (1291849799+12288*(8192*24)) 12288 13 768 = true := by decide +kernel

private theorem checked71_25 : certifyProgression (1291849799+12288*(8192*25)) 12288 13 768 = true := by decide +kernel

private theorem checked71_26 : certifyProgression (1291849799+12288*(8192*26)) 12288 13 768 = true := by decide +kernel

private theorem checked71_27 : certifyProgression (1291849799+12288*(8192*27)) 12288 13 768 = true := by decide +kernel

private theorem checked71_28 : certifyProgression (1291849799+12288*(8192*28)) 12288 13 768 = true := by decide +kernel

private theorem checked71_29 : certifyProgression (1291849799+12288*(8192*29)) 12288 13 768 = true := by decide +kernel

private theorem checked71_30 : certifyProgression (1291849799+12288*(8192*30)) 12288 13 768 = true := by decide +kernel

private theorem checked71_31 : certifyProgression (1291849799+12288*(8192*31)) 12288 13 768 = true := by decide +kernel

private theorem checked71_32 : certifyProgression (1291849799+12288*(8192*32)) 12288 13 768 = true := by decide +kernel

private theorem checked71_33 : certifyProgression (1291849799+12288*(8192*33)) 12288 13 768 = true := by decide +kernel

private theorem checked71_34 : certifyProgression (1291849799+12288*(8192*34)) 12288 13 768 = true := by decide +kernel

private theorem checked71_35 : certifyProgression (1291849799+12288*(8192*35)) 12288 13 768 = true := by decide +kernel

private theorem checked71_36 : certifyProgression (1291849799+12288*(8192*36)) 12288 13 768 = true := by decide +kernel

private theorem checked71_37 : certifyProgression (1291849799+12288*(8192*37)) 12288 13 768 = true := by decide +kernel

private theorem checked71_38 : certifyProgression (1291849799+12288*(8192*38)) 12288 13 768 = true := by decide +kernel

private theorem checked71_39 : certifyProgression (1291849799+12288*(8192*39)) 12288 13 768 = true := by decide +kernel

private theorem checked71_40 : certifyProgression (1291849799+12288*(8192*40)) 12288 13 768 = true := by decide +kernel

private theorem checked71_41 : certifyProgression (1291849799+12288*(8192*41)) 12288 13 768 = true := by decide +kernel

private theorem checked71_42 : certifyProgression (1291849799+12288*(8192*42)) 12288 13 768 = true := by decide +kernel

private theorem checked71_43 : certifyProgression (1291849799+12288*(8192*43)) 12288 13 768 = true := by decide +kernel

private theorem lane71 (j : Fin 44) : certifyProgression (1291849799+12288*(8192*j.val)) 12288 13 768 = true := by
  rcases j with ⟨m,hm⟩
  have he : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 ∨ m = 34 ∨ m = 35 ∨ m = 36 ∨ m = 37 ∨ m = 38 ∨ m = 39 ∨ m = 40 ∨ m = 41 ∨ m = 42 ∨ m = 43 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checked71_0
  · exact checked71_1
  · exact checked71_2
  · exact checked71_3
  · exact checked71_4
  · exact checked71_5
  · exact checked71_6
  · exact checked71_7
  · exact checked71_8
  · exact checked71_9
  · exact checked71_10
  · exact checked71_11
  · exact checked71_12
  · exact checked71_13
  · exact checked71_14
  · exact checked71_15
  · exact checked71_16
  · exact checked71_17
  · exact checked71_18
  · exact checked71_19
  · exact checked71_20
  · exact checked71_21
  · exact checked71_22
  · exact checked71_23
  · exact checked71_24
  · exact checked71_25
  · exact checked71_26
  · exact checked71_27
  · exact checked71_28
  · exact checked71_29
  · exact checked71_30
  · exact checked71_31
  · exact checked71_32
  · exact checked71_33
  · exact checked71_34
  · exact checked71_35
  · exact checked71_36
  · exact checked71_37
  · exact checked71_38
  · exact checked71_39
  · exact checked71_40
  · exact checked71_41
  · exact checked71_42
  · exact checked71_43

theorem solution (x : ℕ) (hlo : 1291845632 ≤ x) (hhi : x < 5710000000)
    (ho : x%2=1) (hlane : x%12288 ∈ ([31,47,71] : List ℕ)) :
    ∃ t : ℕ, syracuseStep^[t] x < x := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hlane
  rcases hlane with h|h|h
  · exact batchLaneSound 1291849759 x (by omega) (by omega) (by decide) (by simpa using h) ho lane31
  · exact batchLaneSound 1291849775 x (by omega) (by omega) (by decide) (by simpa using h) ho lane47
  · exact batchLaneSound 1291849799 x (by omega) (by omega) (by decide) (by simpa using h) ho lane71

