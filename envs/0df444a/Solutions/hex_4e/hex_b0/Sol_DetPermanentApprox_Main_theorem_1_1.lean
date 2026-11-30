-- Prove2me | solution 1 for DetPermanentApprox.Main.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:45:45.641189+00:00
-- url     : https://prove2.me/submissions/6aec324b-bf8e-4f10-a134-d75b09d4e3e2

import Definitions.hex_b4.hex_ce.Def_DetPermanentApprox_P_15_topB
import Theorems.hex_af.hex_a0.Thm_DetPermanentApprox_Alg_algOut_correct

/-!
RAMTOP (final assembly): Theorem 1.1 of Jain–Dong, from
* `topS_exec` (correctness and step count of the top-level RAM program `topS s`),
* `time_bound` (the step count is `≤ max(2,n)^(c ε⁻² log(2/ε)³)`),
* `rationalProgram_top` (the program only uses rational constants),
* `trace_exec` + `Bt_poly` (rational trace of polynomial length),
* `DetPermanentApprox.Alg.algOut_correct` (accuracy of the computed value).
-/

namespace DetPermanentApprox.RAM.FIN

open SmaleNinth Stmt DetPermanentApprox.Main DetPermanentApprox.RAM

theorem input_map {n : ℕ} (Aq : Matrix (Fin n) (Fin n) ℚ) :
    List.map (fun q : ℚ => (q : ℝ)) (rationalMatrixInput Aq) = matrixInput (SC.Ar Aq) := by
  simp [rationalMatrixInput, matrixInput, SC.Ar, List.map_flatten, List.map_ofFn,
    Function.comp_def]

/-- The two elaborations of the cast of a rational input list agree. -/
theorem lift_map (l : List ℚ) : l.map (fun q => (q : ℝ)) = List.map (fun q : ℚ => (q : ℝ)) l := by
  simp only [List.map_id']
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons] at ih ⊢; exact ih

theorem input_length {n : ℕ} (Aq : Matrix (Fin n) (Fin n) ℚ) :
    (rationalMatrixInput Aq).length = n * n + 1 := by
  simp [rationalMatrixInput, List.length_flatten, Function.comp_def]

theorem mem_input {n : ℕ} (Aq : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    Aq i j ∈ rationalMatrixInput Aq := by
  simp [rationalMatrixInput, List.mem_flatten, List.mem_ofFn]
  exact Or.inr ⟨i, j, rfl⟩

theorem n_le_inputLength {n : ℕ} (Aq : Matrix (Fin n) (Fin n) ℚ) :
    n ≤ inputLength (rationalMatrixInput Aq) ∧ 1 ≤ inputLength (rationalMatrixInput Aq) := by
  unfold inputLength; rw [input_length]
  constructor <;> nlinarith [Nat.zero_le (List.map rationalLength (rationalMatrixInput Aq)).sum]

theorem entry_le_inputLength {n : ℕ} (Aq : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    rationalLength (Aq i j) ≤ inputLength (rationalMatrixInput Aq) := by
  unfold inputLength
  have : rationalLength (Aq i j) ≤ (List.map rationalLength (rationalMatrixInput Aq)).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨_, mem_input Aq i j, rfl⟩)
  omega

theorem traceBound_mono {P : Program} {input : List ℚ} {T B B' : ℕ} (h : traceBound P input T B)
    (hB : B ≤ B') : traceBound P input T B' := by
  intro k hk
  obtain ⟨h1, h2, h3, h4⟩ := h k hk
  exact ⟨fun r => let ⟨q, hq, hl⟩ := h1 r; ⟨q, hq, hl.trans hB⟩,
    fun a => let ⟨q, hq, hl⟩ := h2 a; ⟨q, hq, hl.trans hB⟩, fun p => (h3 p).trans hB, h4.trans hB⟩

theorem traceOK_mono {B B' : ℕ} (hB : B ≤ B') (σ : St) (h : TraceOK B σ) : TraceOK B' σ := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun r => let ⟨q, hq, hl⟩ := h1 r; ⟨q, hq, hl.trans hB⟩,
    fun a => let ⟨q, hq, hl⟩ := h2 a; ⟨q, hq, hl.trans hB⟩, fun p => (h3 p).trans hB⟩

theorem permanent_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ A.permanent := by
  unfold Matrix.permanent
  exact Finset.sum_nonneg fun σ _ => Finset.prod_nonneg fun i _ => hA _ _

end DetPermanentApprox.RAM.FIN

open DetPermanentApprox.Main DetPermanentApprox.RAM DetPermanentApprox.RAM.FIN

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ P : Program, RationalProgram P ∧
        (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
          (∀ i j, 0 ≤ A i j) →
          ∃ T : ℕ, validRun P (matrixInput A) T ∧
            (T : ℝ) ≤ (max 2 (n : ℝ)) ^ (c * ε⁻¹ ^ 2 * Real.log (2 / ε) ^ 3) ∧
            0 ≤ output P (matrixInput A) T ∧
            A.permanent ≤ output P (matrixInput A) T ∧
            output P (matrixInput A) T ≤ (1 + ε) ^ n * A.permanent) ∧
        (∃ b d : ℕ, 0 < b ∧
          ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ),
            (∀ i j, 0 ≤ A i j) →
            ∃ T : ℕ,
              validRun P (matrixInput (fun i j => (A i j : ℝ))) T ∧
              traceBound P (rationalMatrixInput A) T
                (b * (inputLength (rationalMatrixInput A) + 1) ^ d)) := by
  refine ⟨TM.cT, by norm_num [TM.cT], fun ε hε hε1 => ?_⟩
  have hs : 2 ≤ DetPermanentApprox.Alg.sOf ε := (DetPermanentApprox.Alg.TOP.sOf_spec hε).1
  refine ⟨mainProgram (topS (DetPermanentApprox.Alg.sOf ε)), rationalProgram_top _, fun n A hA => ?_, ?_⟩
  · obtain ⟨σ', t, e, hout, ht⟩ := topS_exec (DetPermanentApprox.Alg.sOf ε) hs A hA
    obtain ⟨hv, ho, -⟩ := exec_main e
    obtain ⟨hc1, hc2⟩ := DetPermanentApprox.Alg.algOut_correct hε hε1 A hA
    refine ⟨t, hv, TM.time_bound hε hε1 n t ht, ?_, ?_, ?_⟩ <;> rw [ho, hout]
    · exact (permanent_nonneg A hA).trans hc1
    · exact hc1
    · exact hc2
  · set s := DetPermanentApprox.Alg.sOf ε
    obtain ⟨b, d, hb, hB⟩ := TT.Bt_poly s
    refine ⟨b + (topS s).len, d, by omega, fun n Aq hA0 => ?_⟩
    set N := inputLength (rationalMatrixInput Aq) with hN
    obtain ⟨hnN, hN1⟩ := n_le_inputLength Aq
    obtain ⟨σ', t, e⟩ := TT.trace_exec (N := N) s hs Aq hA0 hN1 (entry_le_inputLength Aq)
    have e' := Exec.mono (traceOK_mono (B' := TT.Bt n N s + (topS s).len) (by omega)) e
    rw [← input_map, ← lift_map] at e'
    have htb := traceBound_of_exec (s := topS s) (B := TT.Bt n N s + (topS s).len) e' (by omega)
    obtain ⟨hv, -⟩ := exec_main e
    refine ⟨t, hv, traceBound_mono htb ?_⟩
    have h1 : 1 ≤ (N + 1) ^ d := Nat.one_le_pow _ _ (by omega)
    have := hB n N hnN hN1
    nlinarith
