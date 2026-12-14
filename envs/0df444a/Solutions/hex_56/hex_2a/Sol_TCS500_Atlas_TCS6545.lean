-- Prove2me | solution 1 for TCS500.Atlas.TCS6545
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T05:44:55.70489+00:00
-- url     : https://prove2.me/submissions/376c713b-921d-41e0-a027-f0cba2fec871
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_df.hex_a3.Thm_AtlasBitEncapsulation_fromOneWay

open Atlas500.B AtlasBitEncapsulation

private theorem encrypt_expectation (m : Mechanism) (n : ℕ) (pk : Word)
    (b : Bool) (F : Word → ℝ) :
    mean (encrypt m) enc3 (n, pk, b) F =
      mean m.send sendInput (n, pk) (fun z => F ((b ^^ z.2) :: z.1)) := by
  let avg := fun (l : ℕ) => dollars l fun r =>
    let z := m.send.sample (n, pk) (List.ofFn r)
    F ((b ^^ z.2) :: z.1)
  apply congrArg avg (a₁ := randLen (encrypt m) enc3 (n, pk, b))
    (a₂ := randLen m.send sendInput (n, pk))
  simp [randLen, encrypt, sendInput, enc3, tuple, List.flatMap_cons, frame]

private theorem decoding_error (m : Mechanism) (n : ℕ) (sk c : Word) (b k : Bool) :
    (decrypt m (n, sk, (b ^^ k) :: c) ≠ some b) ↔
      (m.recover (n, sk, c) ≠ some k) := by
  cases h : m.recover (n, sk, c) with
  | none => simp [decrypt, h]
  | some r => cases b <;> cases k <;> cases r <;> simp [decrypt, h]

private theorem via_common_experiment {p q u : ℕ → ℝ}
    (hp : negligible (fun n => |p n - u n|))
    (hq : negligible (fun n => |q n - u n|)) :
    negligible (fun n => |p n - q n|) := by
  intro d hd
  obtain ⟨A, hA⟩ := hp (d+1) (by omega)
  obtain ⟨B, hB⟩ := hq (d+1) (by omega)
  refine ⟨max 2 (max A B), ?_⟩
  intro n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  calc
    |p n - q n| ≤ |p n - u n| + |q n - u n| := by
      simpa [abs_sub_comm (u n) (q n)] using abs_sub_le (p n) (u n) (q n)
    _ ≤ 1 / (n : ℝ)^(d+1) + 1 / (n : ℝ)^(d+1) :=
      add_le_add (hA n (by omega)) (hB n (by omega))
    _ ≤ 1 / (n : ℝ)^d := by
      rw [pow_succ]
      have hn0 : (0 : ℝ) < n := by linarith
      field_simp
      linarith

theorem solution : Atlas500.B.tcs6545 := by
  intro how
  obtain ⟨m, hgen, henc, hdec, hagree, hsecret⟩ := AtlasBitEncapsulation.fromOneWay how
  let p : PKE := ⟨m.gen, encrypt m, decrypt m⟩
  refine ⟨p, hgen, henc, hdec, ?_, ?_⟩
  · intro b
    simpa only [p, encrypt_expectation, decoding_error, experiment] using hagree
  · intro D hD ad _ had
    have hempty : ad = fun _ => [] := funext (had rfl)
    subst ad
    apply via_common_experiment (u := idealView m D)
    · simpa only [p, pkeLaw, encrypt_expectation, realView, experiment, observe] using
        hsecret D hD true
    · simpa only [p, pkeLaw, encrypt_expectation, realView, experiment, observe] using
        hsecret D hD false
