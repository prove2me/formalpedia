-- Prove2me | solution 1 for TCS500.Atlas.pratt_threshold_branch_checker_polytime
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:30:18.694642+00:00
-- url     : https://prove2.me/submissions/5d3ff90a-4266-49b1-b5a7-c61350ea8b4d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6c.hex_bf.Def_AtlasPrattFactorThreshold
import Theorems.hex_a8.hex_c4.Thm_TCS500_Atlas_pratt_quadratic_guess_transducer
import Theorems.hex_27.hex_c2.Thm_TCS500_Atlas_choice_branch_output_tape_simulation
import Theorems.hex_8f.hex_37.Thm_TCS500_Atlas_pratt_paired_checker_polytime

open AtlasA AtlasPratt

/-- More fuel never changes a halting answer. -/
private theorem exec_mono {M : TM} (x : Bits) (o : Nat → Bool) :
    ∀ (fuel : ℕ) (s : Config M) (r : Result), M.exec x o fuel s = some r →
      M.exec x o (fuel + 1) s = some r := by
  intro fuel
  induction fuel with
  | zero => intro s r h; rw [TM.exec] at h; exact absurd h.symm (Option.some_ne_none r)
  | succ n ih =>
    intro s r h
    rw [TM.exec] at h ⊢
    cases hsel : M.table s.q (symbolAt x s.p) (fun i => s.tape i (s.head i)) with
    | one op =>
      rw [hsel] at h
      cases op with
      | halt b => simpa using h
      | step q idir write move emit => dsimp only; exact ih _ _ h
    | two a b =>
      rw [hsel] at h
      by_cases hp : o s.trail.length
      · simp only [hp, if_pos] at h ⊢
        cases b with
        | halt c => simpa using h
        | step q idir write move emit => dsimp only; exact ih _ _ h
      · simp only [hp, Bool.false_eq_true, if_false] at h ⊢
        cases a with
        | halt c => simpa using h
        | step q idir write move emit => dsimp only; exact ih _ _ h

private theorem exec_mono_le {M : TM} (x : Bits) (o : Nat → Bool) {s : Config M} {r : Result}
    {t t' : ℕ} (hle : t ≤ t') (h : M.exec x o t s = some r) : M.exec x o t' s = some r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simpa using h
  | succ m ih => rw [← Nat.add_assoc]; exact exec_mono x o _ _ _ ih

private theorem guess_size (k : Nat) (ch : Nat → Bool) : (guess k ch).length ≤ k := by
  induction k generalizing ch with
  | zero => simp [guess]
  | succ k ih => rw [guess]; split <;> simp [ih]

private theorem clock_bound (a c d n m : Nat) (hm : m ≤ budget n) :
    a * (poly 63 1 n + poly c d (n + 1 + n + m) + 1) ≤
    poly (a * (65 + (c+1)*10^(d+1))) (2*(d+1)) n := by
  let v := (n+1)^(2*(d+1)+1)
  have hl : n+1+n+m+1 ≤ 10*(n+1)^2 := by
    unfold budget at hm
    nlinarith
  have hc := Nat.pow_le_pow_left hl (d+1)
  rw [mul_pow, ← pow_mul] at hc
  have h1 : 1 ≤ n+1 := by omega
  have hq : (n+1)^2 ≤ v := Nat.pow_le_pow_right h1 (by omega)
  have hp : (n+1)^(2*(d+1)) ≤ v := Nat.pow_le_pow_right h1 (by omega)
  have hv : 1 ≤ v := Nat.one_le_pow _ _ h1
  have hcheck := Nat.mul_le_mul_left (c+1)
    (hc.trans (Nat.mul_le_mul_left (10^(d+1)) hp))
  change a * (64*(n+1)^2 + (c+1)*(n+1+n+m+1)^(d+1) + 1) ≤
    (a*(65+(c+1)*10^(d+1))+1)*v
  calc
    _ ≤ a * ((65+(c+1)*10^(d+1))*v) := Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem solution :
    ∀ side : Bool, ∃ (M : TM) (c d : Nat), ∀ (x : Bits) (ch : Nat → Bool),
      ∃ r : Result, M.exec x ch (poly c d x.length) (initial M) = some r ∧
        (r.yes = true ↔ check x (guess (budget x.length) ch) = some side) := by
  intro side
  obtain ⟨G, _, _, produce⟩ := TCS500.Atlas.pratt_quadratic_guess_transducer
  obtain ⟨V, c, d, hdet, verify⟩ := TCS500.Atlas.pratt_paired_checker_polytime side
  obtain ⟨C, a, compose⟩ := TCS500.Atlas.choice_branch_output_tape_simulation G V hdet
  refine ⟨C, a*(65+(c+1)*10^(d+1)), 2*(d+1), ?_⟩
  intro x ch
  let w := guess (budget x.length) ch
  obtain ⟨r,hr,hw⟩ := produce x ch
  obtain ⟨s,hs,hy⟩ := verify x w
  rw [show pair x w = r.output from hw.symm] at hs
  obtain ⟨k,h,hk,run,yes⟩ := compose x ch _ _ _ _ hr hs
  have hsize := clock_bound a c d x.length w.length (guess_size _ _)
  have hlen : (pair x w).length = x.length + 1 + x.length + w.length := by
    simp [pair,pack]; omega
  rw [hw, hlen] at hk
  exact ⟨h, exec_mono_le x ch (hk.trans hsize) run, by rw [yes]; exact hy⟩
