-- Prove2me | solution 1 for NodeStableProj.Main.prog_size_stage
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:10:40.845636+00:00
-- url     : https://prove2.me/submissions/ecf1c0dd-ea4b-4a42-9225-c1ac7176be0a

import Mathlib
import Definitions.hex_5a.hex_84.Def_NodeStableProj_Main_ReleaseProgWrap
section
/-! A Hoare-style kit for the machine: `To P t k s Q` says that from `s` a state satisfying `Q`
is reached within `k` steps. -/

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main SmaleNinth

variable {P : Program} {t : ℕ → unitInterval} {Q Q' : State → Prop} {k : ℕ} {s : State}
  {pc : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ} {M : ℤ → ℝ} {I : ℤ → ℤ} {cur : ℕ}

lemma To.done (h : Q s) : To P t k s Q := ⟨0, Nat.zero_le _, h⟩

lemma To.trans {k1 k2 : ℕ} (h : To P t k1 s Q) (h' : ∀ s', Q s' → To P t k2 s' Q')
    (hk : k1 + k2 ≤ k) : To P t k s Q' := by
  obtain ⟨n, hn, hq⟩ := h
  obtain ⟨m, hm, hq'⟩ := h' _ hq
  refine ⟨m + n, by omega, ?_⟩
  rw [Function.iterate_add_apply]; exact hq'

lemma To.mono {k' : ℕ} (h : To P t k s Q) (hk : k ≤ k') : To P t k' s Q := by
  obtain ⟨n, hn, hq⟩ := h; exact ⟨n, hn.trans hk, hq⟩

lemma To.step1 {s' : State} (hs : step P t s = s') (h : To P t k s' Q) : To P t (k + 1) s Q := by
  obtain ⟨n, hn, hq⟩ := h
  refine ⟨n + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply, hs]; exact hq

lemma At.left {a b : List Instr} (h : At P pc (a ++ b)) : At P pc a := by
  intro i hi
  rw [h i (by rw [List.length_append]; omega), List.getElem_append_left hi]

lemma At.right {a b : List Instr} (h : At P pc (a ++ b)) {pc' : ℕ} (e : pc' = pc + a.length) :
    At P pc' b := by
  intro i hi
  have := h (a.length + i) (by rw [List.length_append]; omega)
  rw [e, Nat.add_assoc, this, List.getElem_append_right (Nat.le_add_right _ _)]
  simp

lemma core_at {i : RAMInstr} (h : P[pc]? = some (.core i)) :
    (coreProgram P)[pc]? = some i := by
  simp [coreProgram, h]

section
variable {d a b q i : ℕ} {tg : ℕ}

lemma i_iload (h : P[pc]? = some (.iload d a))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (I (Pt a))) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_padd (h : P[pc]? = some (.padd d a b))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (Pt a + Pt b)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_psub (h : P[pc]? = some (.psub d a b))
    (H : To P t k (mk (pc + 1) R (Function.update Pt d (Pt a - Pt b)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_toReal (h : P[pc]? = some (.toReal d q))
    (H : To P t k (mk (pc + 1) (Function.update R d (Pt q : ℝ)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_exp (h : P[pc]? = some (.exp d a))
    (H : To P t k (mk (pc + 1) (Function.update R d (Real.exp (R a))) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_log (h : P[pc]? = some (.log d a))
    (H : To P t k (mk (pc + 1) (Function.update R d (Real.log (R a))) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_draw (h : P[pc]? = some (.draw d))
    (H : To P t k (mk (pc + 1) (Function.update R d (t cur)) Pt M I (cur + 1)) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

lemma i_const {v : ℝ} (h : P[pc]? = some (.core (.const d v)))
    (H : To P t k (mk (pc + 1) (Function.update R d v) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_add (h : P[pc]? = some (.core (.add d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a + R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_sub (h : P[pc]? = some (.core (.sub d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a - R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_mul (h : P[pc]? = some (.core (.mul d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a * R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_div (h : P[pc]? = some (.core (.div d a b)))
    (H : To P t k (mk (pc + 1) (Function.update R d (R a / R b)) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_load (h : P[pc]? = some (.core (.load d q)))
    (H : To P t k (mk (pc + 1) (Function.update R d (M (Pt q))) Pt M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pset {c : ℤ} (h : P[pc]? = some (.core (.pset q c)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q c) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_pinc (h : P[pc]? = some (.core (.pinc q)))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q (Pt q + 1)) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h])

lemma i_jle_t (h : P[pc]? = some (.core (.jle i tg))) (hc : R i ≤ 0)
    (H : To P t k (mk tg R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

lemma i_jle_f (h : P[pc]? = some (.core (.jle i tg))) (hc : ¬ R i ≤ 0)
    (H : To P t k (mk (pc + 1) R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

lemma i_pjle_t (h : P[pc]? = some (.core (.pjle q i tg))) (hc : Pt q ≤ Pt i)
    (H : To P t k (mk tg R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

lemma i_pjle_f (h : P[pc]? = some (.core (.pjle q i tg))) (hc : ¬ Pt q ≤ Pt i)
    (H : To P t k (mk (pc + 1) R Pt M I cur) Q) : To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h, RAMStep, core_at h, hc])

end

end NodeStableProj.ReleaseProg
end

section
/-! The output law: the tape-driven abstract algorithm against Algorithm 5. -/

set_option linter.unusedSimpArgs false

open MeasureTheory Set
open scoped ENNReal

namespace NodeStableProj.ReleaseProg
open NodeStableProj.Main PrivLearn.Generic

/-! ### The probability of a raised flag -/

instance : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩

/-! ### Measurability -/

instance : MeasurableSpace (List (ℕ × ℕ)) := ⊤
instance : DiscreteMeasurableSpace (List (ℕ × ℕ)) := ⟨fun _ => trivial⟩

def AS.tup (σ : AS) := (σ.e, σ.c, σ.f, σ.s, σ.H, σ.a, σ.bad)

instance : MeasurableSpace AS := MeasurableSpace.comap AS.tup inferInstance

variable {α : Type*} [MeasurableSpace α]

/-! ### The noise-driven version of the abstract algorithm -/

variable (D Dh : ℕ) (τ ε : ℝ)

/-! ### Lazy sampling on both sides -/


/-! The noise side. -/

section
variable {V : Finset ℕ} {M : ℕ} (u0 : ↥V) (hM : 0 < M)

end

end NodeStableProj.ReleaseProg
end

section
/-! The abstract random choices of the release program: inversion sampling of the truncated
discrete Laplace law and the Fisher–Yates shuffle. -/

namespace NodeStableProj.ReleaseProg5

/-! ### Inversion sampling -/

lemma sampK_eq (εs : ℝ) (B : ℕ) (U : ℝ) (k : ℕ) (h : sampP εs B U k)
    (h' : ∀ j < k, ¬ sampP εs B U j) : sampK εs B U = k := by
  classical
  unfold sampK
  rw [Nat.find_eq_iff]
  exact ⟨h, h'⟩

end NodeStableProj.ReleaseProg5
end

section
/-! Specifications of the blocks of the release program's preamble. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

variable {P : Program} {t : ℕ → unitInterval} {pc cur k : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {Q : State → Prop}

lemma i_floor {q a : ℕ} (h : P[pc]? = some (.floor q a))
    (H : To P t k (mk (pc + 1) R (Function.update Pt q ⌊R a⌋) M I cur) Q) :
    To P t (k + 1) (mk pc R Pt M I cur) Q :=
  H.step1 (by simp [step, h])

/-! ### The weight of the truncated discrete Laplace law -/

lemma weight_spec (hP : At P pc (weightB pc)) (B j : ℕ) (εs : ℝ) (h16 : Pt 16 = j)
    (h14 : Pt 14 = B) (h0 : Pt 0 = 0) (r0 : R 0 = 0) (r3 : R 3 = εs) :
    To P t 8 (mk pc R Pt M I cur) (fun st => ∃ R' Pt', st = mk (pc + 8) R' Pt' M I cur ∧
      R' 8 = wt εs B j ∧ (∀ r, r ≠ 7 → r ≠ 8 → R' r = R r) ∧ (∀ q, q ≠ 17 → Pt' q = Pt q)) := by
  have key : ∀ (d : ℤ) (Pt1 : ℕ → ℤ), (d : ℝ) = |(j : ℝ) - B| → Pt1 17 = d →
      (∀ q, q ≠ 17 → Pt1 q = Pt q) →
      To P t 4 (mk (pc + 4) R Pt1 M I cur) (fun st => ∃ R' Pt',
        st = mk (pc + 8) R' Pt' M I cur ∧ R' 8 = wt εs B j ∧
        (∀ r, r ≠ 7 → r ≠ 8 → R' r = R r) ∧ (∀ q, q ≠ 17 → Pt' q = Pt q)) := by
    intro d Pt1 hd h17 hf
    refine i_toReal (hP 4 (by simp [weightB])) ?_
    refine i_mul (hP 5 (by simp [weightB])) ?_
    refine i_sub (hP 6 (by simp [weightB])) ?_
    refine i_exp (hP 7 (by simp [weightB])) (To.done ?_)
    refine ⟨_, _, rfl, ?_, fun r a b => ?_, hf⟩
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, r0, r3, h17, hd, wt,
        zero_sub]
    · simp only [Function.update_apply, a, b, if_false]
  have h1 : Function.update Pt 17 (Pt 16 - Pt 14) 17 = (j : ℤ) - B := by
    rw [Function.update_self, h16, h14]
  have h2 : Function.update Pt 17 (Pt 16 - Pt 14) 0 = 0 := by
    rw [Function.update_of_ne (by omega), h0]
  refine i_psub (k := 7) (hP 0 (by simp [weightB])) ?_
  by_cases h : (j : ℤ) - B ≤ 0
  · refine i_pjle_t (k := 6) (hP 1 (by simp [weightB])) (by rw [h1, h2]; exact h) ?_
    refine i_psub (k := 5) (hP 3 (by simp [weightB])) ?_
    refine (key (-((j : ℤ) - B)) _ ?_ ?_ ?_).mono (by omega)
    · have : (j : ℝ) - B ≤ 0 := by exact_mod_cast h
      rw [abs_of_nonpos this]; push_cast; ring
    · rw [Function.update_self, h1, h2]; ring
    · intro q hq; rw [Function.update_of_ne hq, Function.update_of_ne hq]
  · refine i_pjle_f (k := 6) (hP 1 (by simp [weightB])) (by rw [h1, h2]; exact h) ?_
    refine i_pjle_t (k := 5) (hP 2 (by simp [weightB])) le_rfl ?_
    refine (key ((j : ℤ) - B) _ ?_ h1 ?_).mono (by omega)
    · have : (0 : ℝ) ≤ (j : ℝ) - B := by
        have : (0 : ℤ) ≤ (j : ℤ) - B := by omega
        exact_mod_cast this
      rw [abs_of_nonneg this]; push_cast; ring
    · intro q hq; rw [Function.update_of_ne hq]

lemma sum_spec (hP : At P pc (sumB pc)) (B : ℕ) (εs : ℝ) (K : ℕ) :
    ∀ (j : ℕ) (R : ℕ → ℝ) (Pt : ℕ → ℤ), j + K = 2 * B + 1 → Pt 16 = j → Pt 14 = B →
      Pt 15 = 2 * B → Pt 0 = 0 → R 0 = 0 → R 3 = εs →
      R 4 = ∑ i ∈ Finset.range j, wt εs B i →
      To P t (13 * K + 2) (mk pc R Pt M I cur) (fun st => ∃ R' Pt',
        st = mk (pc + 13) R' Pt' M I cur ∧ R' 4 = cum εs B (2 * B) ∧
        (∀ r, r ≠ 4 → r ≠ 7 → r ≠ 8 → R' r = R r) ∧
        (∀ q, q ≠ 16 → q ≠ 17 → Pt' q = Pt q)) := by
  have p0 : At P pc [ c_ (.pjle 16 15 (pc + 2)), c_ (.pjle 0 0 (pc + 13)) ] := At.left hP
  have r1 := At.right (pc' := pc + 2) hP rfl
  have pw : At P (pc + 2) (weightB (pc + 2)) := At.left r1
  have pt : At P (pc + 10) [ c_ (.add 4 4 8), c_ (.pinc 16), c_ (.pjle 0 0 pc) ] :=
    At.right (pc' := pc + 10) r1 (by simp [weightB])
  induction K with
  | zero =>
    intro j R Pt hj h16 h14 h15 h0 r0 r3 r4
    refine i_pjle_f (k := 1) (p0 0 (by simp)) (by rw [h16, h15]; omega) ?_
    refine i_pjle_t (k := 0) (p0 1 (by simp)) le_rfl (To.done ?_)
    refine ⟨R, Pt, rfl, ?_, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
    rw [r4, cum]
    congr 2
  | succ K ih =>
    intro j R Pt hj h16 h14 h15 h0 r0 r3 r4
    refine To.mono (k := (8 + ((13 * K + 2) + 1 + 1 + 1)) + 1) ?_ (by omega)
    refine i_pjle_t (p0 0 (by simp)) (by rw [h16, h15]; omega) ?_
    refine (weight_spec pw B j εs h16 h14 h0 r0 r3).trans
      (k2 := (13 * K + 2) + 1 + 1 + 1) (fun st h => ?_) le_rfl
    obtain ⟨R1, Pt1, rfl, w, fr, fp⟩ := h
    have e : pc + 2 + 8 = pc + 10 := by omega
    rw [e]
    refine i_add (pt 0 (by simp)) ?_
    refine i_pinc (pt 1 (by simp)) ?_
    refine i_pjle_t (pt 2 (by simp)) le_rfl ?_
    have f1 : ∀ q, q ≠ 16 → q ≠ 17 → Function.update Pt1 16 (Pt1 16 + 1) q = Pt q := by
      intro q a b; rw [Function.update_of_ne a, fp q b]
    refine (ih (j + 1) _ _ (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans
      (k2 := 0) (fun st h => To.done ?_) (by omega)
    · rw [Function.update_self, fp 16 (by omega), h16]; push_cast; ring
    · rw [f1 14 (by omega) (by omega), h14]
    · rw [f1 15 (by omega) (by omega), h15]
    · rw [f1 0 (by omega) (by omega), h0]
    · rw [Function.update_of_ne (by omega), fr 0 (by omega) (by omega), r0]
    · rw [Function.update_of_ne (by omega), fr 3 (by omega) (by omega), r3]
    · rw [Function.update_self, fr 4 (by omega) (by omega), w, r4, Finset.sum_range_succ]
    obtain ⟨R2, Pt2, rfl, c, fr2, fp2⟩ := h
    refine ⟨R2, Pt2, rfl, c, fun r a b d => ?_, fun q a b => ?_⟩
    · rw [fr2 r a b d, Function.update_of_ne a, fr r b d]
    · rw [fp2 q a b, f1 q a b]

lemma drawLoop_spec (hP : At P pc (drawLoopB pc)) (B : ℕ) (εs U : ℝ) (K : ℕ) :
    ∀ (j : ℕ) (R : ℕ → ℝ) (Pt : ℕ → ℤ), j + K = 2 * B → Pt 16 = j → Pt 14 = B →
      Pt 15 = 2 * B → Pt 0 = 0 → R 0 = 0 → R 3 = εs →
      R 6 = U * cum εs B (2 * B) →
      R 5 = ∑ i ∈ Finset.range j, wt εs B i → (∀ i < j, ¬ sampP εs B U i) →
      To P t (14 * K + 14) (mk pc R Pt M I cur) (fun st => ∃ R' Pt',
        st = mk (pc + 14) R' Pt' M I cur ∧ Pt' 16 = sampK εs B U ∧
        (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 8 → r ≠ 9 → R' r = R r) ∧
        (∀ q, q ≠ 16 → q ≠ 17 → Pt' q = Pt q)) := by
  have pw : At P pc (weightB pc) := At.left hP
  have pt : At P (pc + 8) [ c_ (.add 5 5 8), c_ (.sub 9 6 5), c_ (.jle 9 (pc + 14)),
      c_ (.pjle 15 16 (pc + 14)), c_ (.pinc 16), c_ (.pjle 0 0 pc) ] :=
    At.right (pc' := pc + 8) hP (by simp [weightB])
  induction K with
  | zero =>
    intro j R Pt hj h16 h14 h15 h0 r0 r3 r6 r5 hno
    have hj2 : j = 2 * B := by omega
    have hsk : sampK εs B U = j := sampK_eq _ _ _ _ (Or.inr hj2) hno
    refine (weight_spec pw B j εs h16 h14 h0 r0 r3).trans
      (k2 := 6) (fun st h => ?_) (by omega)
    obtain ⟨R1, Pt1, rfl, w, fr, fp⟩ := h
    refine i_add (k := 5) (pt 0 (by simp)) ?_
    refine i_sub (k := 4) (pt 1 (by simp)) ?_
    have done : ∀ (R' : ℕ → ℝ), (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 8 → r ≠ 9 → R' r = R r) →
        ∃ R'' Pt', mk (pc + 14) R' Pt1 M I cur = mk (pc + 14) R'' Pt' M I cur ∧
          Pt' 16 = sampK εs B U ∧
          (∀ r, r ≠ 5 → r ≠ 7 → r ≠ 8 → r ≠ 9 → R'' r = R r) ∧
          (∀ q, q ≠ 16 → q ≠ 17 → Pt' q = Pt q) := by
      intro R' h
      exact ⟨R', Pt1, rfl, by rw [fp 16 (by omega), h16, hsk], h, fun q _ b => fp q b⟩
    have frame : ∀ (a b : ℝ) r, r ≠ 5 → r ≠ 7 → r ≠ 8 → r ≠ 9 →
        Function.update (Function.update R1 5 a) 9 b r = R r := by
      intro a b r h5 h7 h8 h9
      rw [Function.update_of_ne h9, Function.update_of_ne h5, fr r h7 h8]
    by_cases hc : Function.update (Function.update R1 5 (R1 5 + R1 8)) 9
        (Function.update R1 5 (R1 5 + R1 8) 6 - Function.update R1 5 (R1 5 + R1 8) 5) 9 ≤ 0
    · refine To.mono (k := 0 + 1) ?_ (by omega)
      exact i_jle_t (pt 2 (by simp)) hc (To.done (done _ (frame _ _)))
    · refine To.mono (k := 0 + 1 + 1) ?_ (by omega)
      refine i_jle_f (pt 2 (by simp)) hc ?_
      refine i_pjle_t (pt 3 (by simp)) ?_ (To.done (done _ (frame _ _)))
      rw [fp 15 (by omega), fp 16 (by omega), h15, h16]; omega
  | succ K ih =>
    intro j R Pt hj h16 h14 h15 h0 r0 r3 r6 r5 hno
    refine (weight_spec pw B j εs h16 h14 h0 r0 r3).trans
      (k2 := 14 * K + 20) (fun st h => ?_) (by omega)
    obtain ⟨R1, Pt1, rfl, w, fr, fp⟩ := h
    refine To.mono (k := (14 * K + 14) + 1 + 1 + 1 + 1 + 1 + 1) ?_ (by omega)
    refine i_add (pt 0 (by simp)) ?_
    refine i_sub (pt 1 (by simp)) ?_
    have e5 : R1 5 + R1 8 = cum εs B j := by
      rw [fr 5 (by omega) (by omega), w, r5, cum, Finset.sum_range_succ]
    have e6 : R1 6 = U * cum εs B (2 * B) := by rw [fr 6 (by omega) (by omega), r6]
    simp only [Function.update_apply R1 5, Nat.reduceEqDiff, if_true, if_false, e5, e6]
    have frame : ∀ (b : ℝ) r, r ≠ 5 → r ≠ 7 → r ≠ 8 → r ≠ 9 →
        Function.update (Function.update R1 5 (cum εs B j)) 9 b r = R r := by
      intro b r h5 h7 h8 h9
      rw [Function.update_of_ne h9, Function.update_of_ne h5, fr r h7 h8]
    by_cases hc : U * cum εs B (2 * B) ≤ cum εs B j
    · have hsk : sampK εs B U = j := sampK_eq _ _ _ _ (Or.inl hc) hno
      refine i_jle_t (pt 2 (by simp)) (by rw [Function.update_self]; linarith) (To.done ?_)
      exact ⟨_, Pt1, rfl, by rw [fp 16 (by omega), h16, hsk], frame _, fun q _ b => fp q b⟩
    · refine i_jle_f (pt 2 (by simp)) (by rw [Function.update_self]; linarith) ?_
      refine i_pjle_f (pt 3 (by simp)) ?_ ?_
      · rw [fp 15 (by omega), fp 16 (by omega), h15, h16]; omega
      refine i_pinc (pt 4 (by simp)) ?_
      refine i_pjle_t (pt 5 (by simp)) le_rfl ?_
      have f1 : ∀ q, q ≠ 16 → q ≠ 17 → Function.update Pt1 16 (Pt1 16 + 1) q = Pt q := by
        intro q a b; rw [Function.update_of_ne a, fp q b]
      refine (ih (j + 1) _ _ (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans
        (k2 := 0) (fun st h => To.done ?_) (by omega)
      · rw [Function.update_self, fp 16 (by omega), h16]; push_cast; ring
      · rw [f1 14 (by omega) (by omega), h14]
      · rw [f1 15 (by omega) (by omega), h15]
      · rw [f1 0 (by omega) (by omega), h0]
      · rw [frame _ 0 (by omega) (by omega) (by omega) (by omega), r0]
      · rw [frame _ 3 (by omega) (by omega) (by omega) (by omega), r3]
      · rw [frame _ 6 (by omega) (by omega) (by omega) (by omega), r6]
      · rw [Function.update_of_ne (by omega), Function.update_self, cum]
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact hno i h
        · subst h
          rintro (h | h)
          · exact hc h
          · omega
      obtain ⟨R2, Pt2, rfl, c, fr2, fp2⟩ := h
      refine ⟨R2, Pt2, rfl, c, fun r a b d e => ?_, fun q a b => ?_⟩
      · rw [fr2 r a b d e, frame _ r a b d e]
      · rw [fp2 q a b, f1 q a b]

end NodeStableProj.ReleaseProg5
end

section
/-! Shared facts for the preamble of the release program. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main NodeStableProj.Release SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

variable {P : Program} {t : ℕ → unitInterval} {pc cur k : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {Q : State → Prop}

/-! ### The input -/

lemma release_init (D : ℕ) (ε δ : ℝ) (vs : List ℕ) (es : List (ℕ × ℕ)) :
    releaseInit D ε δ vs es
      = mk 0 (fun _ => 0) (fun _ => 0) (M2 ε δ) (I0f (inL D vs es)) 0 := rfl

end NodeStableProj.ReleaseProg5
end

section
/-! Preamble, first part: the size estimate. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main NodeStableProj.Release SmaleNinth
open NodeStableProj.ReleaseProg NodeStableProj.ReleaseProgG NodeStableProj.ReleaseProgE

variable {P : Program} {t : ℕ → unitInterval} {pc cur k : ℕ} {R : ℕ → ℝ} {Pt : ℕ → ℤ}
  {M : ℤ → ℝ} {I : ℤ → ℤ} {Q : State → Prop}

lemma size_part (hP : Parts P) (D : ℕ) (ε δ : ℝ) (vs : List ℕ) (es : List (ℕ × ℕ))
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ < 1) (B n m N : ℕ) (hn : vs.length = n)
    (hm : es.length = m) (hB : B = sizeB (ε / 2) (δ / 2))
    (hN : N = max 1 (n + sampK (ε / 2) B (t 0))) :
    To P t (27 * (2 * B + 1) + 50) (releaseInit D ε δ vs es)
      (fun st => ∃ R Pt, st = mk 57 R Pt (M2 ε δ) (I0f (inL D vs es)) 1 ∧ Rg ε δ R ∧
        PgA D n m N Pt) := by
  set I0 := I0f (inL D vs es) with hI0
  have c0 : I0 0 = D := by simp [hI0, I0f, inL]
  have c1 : I0 1 = n := by simp [hI0, I0f, inL, graphCells, hn]
  have c2 : I0 2 = m := by simp [hI0, I0f, inL, graphCells, hm]
  have m0 : M2 ε δ 0 = ε := by simp [M2]
  have m1 : M2 ε δ 1 = δ := by simp [M2]
  rw [release_init, ← hI0]
  -- constants and sizes
  have s1 : To P t 7 (mk 0 (fun _ => 0) (fun _ => 0) (M2 ε δ) I0 0) (fun st => ∃ R Pt,
      st = mk 7 R Pt (M2 ε δ) I0 0 ∧ R 1 = ε ∧ R 2 = δ ∧ (∀ r, r ≠ 1 → r ≠ 2 → R r = 0) ∧
      Pt 11 = D ∧ Pt 12 = n ∧ Pt 13 = m ∧ Pt 31 = 1 ∧ Pt 32 = 2 ∧ Pt 0 = 0 ∧
      (∀ r, r ∉ ptrU → Pt r = 0)) := by
    have h := hP.p0
    refine i_pset (h 0 (by simp [initB])) ?_
    refine i_pset (h 1 (by simp [initB])) ?_
    refine i_iload (h 2 (by simp [initB])) ?_
    refine i_iload (h 3 (by simp [initB])) ?_
    refine i_iload (h 4 (by simp [initB])) ?_
    refine i_load (h 5 (by simp [initB])) ?_
    refine i_load (h 6 (by simp [initB])) (To.done ?_)
    refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      try simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, c0, c1, c2, m0,
        m1]
    · intro r a b; simp only [a, b, if_false]
    · intro r hr
      have ne : ∀ x ∈ ptrU, r ≠ x := fun x hx e => hr (by rw [e]; exact hx)
      simp only [ne 31 (by decide), ne 32 (by decide), ne 11 (by decide), ne 12 (by decide),
        ne 13 (by decide), if_false]
  refine s1.trans (k2 := 27 * (2 * B + 1) + 43) (fun st h => ?_) (by omega)
  obtain ⟨R, Pt, rfl, r1, r2, rz, p11, p12, p13, p31, p32, p0, pz⟩ := h
  -- `B`
  set x : ℝ := 1 / (ε / 2) * Real.log (4 / (δ / 2)) with hx
  have hx0 : 0 < x := by
    rw [hx]
    have : 1 < 4 / (δ / 2) := by rw [lt_div_iff₀ (by positivity)]; linarith
    have := Real.log_pos this
    positivity
  have hBx : (B : ℤ) = ⌈x⌉ := by
    have h0 : 0 ≤ ⌈x⌉ := le_of_lt (Int.ceil_pos.2 hx0)
    rw [hB]
    unfold sizeB
    rw [← hx, ← Int.ceil_toNat, Int.toNat_of_nonneg h0]
  have s2 : To P t 13 (mk 7 R Pt (M2 ε δ) I0 0) (fun st => ∃ R' Pt',
      st = mk 20 R' Pt' (M2 ε δ) I0 0 ∧ Rg ε δ R' ∧ Pt' 14 = B ∧ Pt' 15 = 2 * B ∧
      (∀ r, r ≠ 14 → r ≠ 15 → Pt' r = Pt r)) := by
    have h := hP.p7
    have r0 : R 0 = 0 := rz 0 (by omega) (by omega)
    refine i_const (h 0 (by simp [sizeBB])) ?_
    refine i_div (h 1 (by simp [sizeBB])) ?_
    refine i_const (h 2 (by simp [sizeBB])) ?_
    refine i_div (h 3 (by simp [sizeBB])) ?_
    refine i_div (h 4 (by simp [sizeBB])) ?_
    refine i_log (h 5 (by simp [sizeBB])) ?_
    refine i_const (h 6 (by simp [sizeBB])) ?_
    refine i_div (h 7 (by simp [sizeBB])) ?_
    refine i_mul (h 8 (by simp [sizeBB])) ?_
    refine i_sub (h 9 (by simp [sizeBB])) ?_
    refine i_floor (h 10 (by simp [sizeBB])) ?_
    refine i_psub (h 11 (by simp [sizeBB])) ?_
    refine i_padd (h 12 (by simp [sizeBB])) (To.done ?_)
    have eB : -⌊-x⌋ = (B : ℤ) := by rw [hBx, Int.floor_neg, neg_neg]
    refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, r1]
      · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, r2]
      · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, r1]
      · intro r hr
        have ne : ∀ y ∈ regsR, r ≠ y := fun y hy e => hr (by rw [e]; exact hy)
        simp only [Function.update_apply, ne 9 (by decide), ne 3 (by decide),
          ne 10 (by decide), ne 11 (by decide), ne 12 (by decide), ne 13 (by decide), if_false]
        exact rz r (ne 1 (by decide)) (ne 2 (by decide))
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, r0, r1, r2, p0,
        zero_sub, ← hx, eB]
    · simp only [Function.update_apply, Nat.reduceEqDiff, if_true, if_false, r0, r1, r2, p0,
        zero_sub, ← hx, eB]
      ring
    · intro r a b; simp only [Function.update_apply, a, b, if_false]
  refine s2.trans (k2 := 27 * (2 * B + 1) + 30) (fun st h => ?_) (by omega)
  obtain ⟨R1, Pt1, rfl, g1, p14, p15, f1⟩ := h
  have r10 : R1 0 = 0 := g1.out 0 (by decide)
  -- the total weight
  refine To.mono (k := ((13 * (2 * B + 1) + 2) + (4 + ((14 * (2 * B) + 14) + 4))) + 1 + 1) ?_
    (by omega)
  refine i_const (hP.p20 0 (by simp)) ?_
  refine i_pset (hP.p20 1 (by simp)) ?_
  have p10 : Pt1 0 = 0 := by rw [f1 0 (by decide) (by decide), p0]
  refine (sum_spec hP.p22 B (ε / 2) (2 * B + 1) 0 _ _ (by omega) (by simp)
    (by rw [Function.update_of_ne (by omega), p14])
    (by rw [Function.update_of_ne (by omega), p15])
    (by rw [Function.update_of_ne (by omega), p10])
    (by rw [Function.update_of_ne (by omega), r10])
    (by rw [Function.update_of_ne (by omega), g1.r3])
    (by simp)).trans
    (k2 := 4 + ((14 * (2 * B) + 14) + 4)) (fun st h => ?_) le_rfl
  obtain ⟨R2, Pt2, rfl, w, fr2, fp2⟩ := h
  have fp2' : ∀ q, q ≠ 16 → q ≠ 17 → Pt2 q = Pt1 q := fun q a b => by
    rw [fp2 q a b, Function.update_of_ne a]
  have fr2' : ∀ r, r ≠ 4 → r ≠ 7 → r ≠ 8 → R2 r = R1 r := fun r a b c => by
    rw [fr2 r a b c, Function.update_of_ne a]
  -- the draw
  refine To.mono (k := ((14 * (2 * B) + 14) + 4) + 1 + 1 + 1 + 1) ?_ (by omega)
  refine i_draw (hP.p35 0 (by simp)) ?_
  refine i_mul (hP.p35 1 (by simp)) ?_
  refine i_const (hP.p35 2 (by simp)) ?_
  refine i_pset (hP.p35 3 (by simp)) ?_
  have g4 : Function.update R2 6 (t 0 : ℝ) 4 = cum (ε / 2) B (2 * B) := by
    rw [Function.update_of_ne (by omega), w]
  simp only [Function.update_self, g4]
  generalize hR3 : Function.update (Function.update (Function.update R2 6 (t 0 : ℝ)) 6
    ((t 0 : ℝ) * cum (ε / 2) B (2 * B))) 5 0 = R3
  have fr3 : ∀ r, r ≠ 5 → r ≠ 6 → R3 r = R2 r := fun r a b => by
    rw [← hR3, Function.update_of_ne a, Function.update_of_ne b, Function.update_of_ne b]
  have r36 : R3 6 = (t 0 : ℝ) * cum (ε / 2) B (2 * B) := by
    rw [← hR3, Function.update_of_ne (by omega), Function.update_self]
  have r35 : R3 5 = 0 := by rw [← hR3, Function.update_self]
  have p3' : ∀ q, q ≠ 16 → Function.update Pt2 16 0 q = Pt2 q := fun q a =>
    Function.update_of_ne a _ _
  refine (drawLoop_spec hP.p39 B (ε / 2) (t 0) (2 * B) 0 R3 _ (by omega) (by simp)
    (by rw [p3' 14 (by omega), fp2' 14 (by decide) (by decide), p14])
    (by rw [p3' 15 (by omega), fp2' 15 (by decide) (by decide), p15])
    (by rw [p3' 0 (by omega), fp2' 0 (by decide) (by decide), p10])
    (by rw [fr3 0 (by decide) (by decide), fr2' 0 (by decide) (by decide) (by decide), r10])
    (by rw [fr3 3 (by decide) (by decide), fr2' 3 (by decide) (by decide) (by decide), g1.r3])
    r36 (by rw [r35]; simp) (fun i hi => by omega)).trans (k2 := 4) (fun st h => ?_) le_rfl
  obtain ⟨R4, Pt4, rfl, hk, fr4, fp4⟩ := h
  set s := sampK (ε / 2) B (t 0) with hs
  have low : ∀ r, r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → Pt4 r = Pt r := fun r a b c d => by
    rw [fp4 r c d, p3' r c, fp2' r c d, f1 r a b]
  have g5 : Rg ε δ R4 := by
    have key : ∀ r, r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → R4 r = R1 r :=
      fun r a b c d e f => by rw [fr4 r b d e f, fr3 r b c, fr2' r a d e]
    refine ⟨?_, ?_, ?_, fun r hr => ?_⟩
    · rw [key 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g1.r1]
    · rw [key 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g1.r2]
    · rw [key 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g1.r3]
    · have ne : ∀ y ∈ regsR, r ≠ y := fun y hy e => hr (by rw [e]; exact hy)
      rw [key r (ne 4 (by decide)) (ne 5 (by decide)) (ne 6 (by decide)) (ne 7 (by decide))
        (ne 8 (by decide)) (ne 9 (by decide)), g1.out r hr]
  -- `N`
  have h4 : Pt4 12 = n := by rw [low 12 (by decide) (by decide) (by decide) (by decide), p12]
  have h0' : Pt4 0 = 0 := by rw [low 0 (by decide) (by decide) (by decide) (by decide), p0]
  have fin : ∀ Pt5 : ℕ → ℤ, Pt5 18 = N → (∀ r, r ≠ 18 → Pt5 r = Pt4 r) →
      ∃ R Pt', mk 57 R4 Pt5 (M2 ε δ) I0 1 = mk 57 R Pt' (M2 ε δ) I0 1 ∧ Rg ε δ R ∧
        PgA D n m N Pt' := by
    intro Pt5 h18 f5
    have lo : ∀ r, r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → r ≠ 18 → Pt5 r = Pt r :=
      fun r a b c d e => by rw [f5 r e, low r a b c d]
    refine ⟨R4, Pt5, rfl, g5, ?_, ?_, ?_, h18, ?_, ?_, fun r hr => ?_⟩
    · rw [lo 11 (by decide) (by decide) (by decide) (by decide) (by decide), p11]
    · rw [lo 12 (by decide) (by decide) (by decide) (by decide) (by decide), p12]
    · rw [lo 13 (by decide) (by decide) (by decide) (by decide) (by decide), p13]
    · rw [lo 31 (by decide) (by decide) (by decide) (by decide) (by decide), p31]
    · rw [lo 32 (by decide) (by decide) (by decide) (by decide) (by decide), p32]
    · have ne : ∀ y ∈ ptrU, r ≠ y := fun y hy e => hr (by rw [e]; exact hy)
      rw [lo r (ne 14 (by decide)) (ne 15 (by decide)) (ne 16 (by decide)) (ne 17 (by decide))
        (ne 18 (by decide)), pz r hr]
  have h18 : Function.update Pt4 18 (Pt4 12 + Pt4 16) 18 = (n : ℤ) + s := by
    rw [Function.update_self, h4, hk]
  have h180 : Function.update Pt4 18 (Pt4 12 + Pt4 16) 0 = 0 := by
    rw [Function.update_of_ne (by omega), h0']
  refine i_padd (k := 3) (hP.p53 0 (by simp [nB])) ?_
  by_cases h : (n : ℤ) + s ≤ 0
  · refine i_pjle_t (k := 2) (hP.p53 1 (by simp [nB])) (by rw [h18, h180]; exact h) ?_
    refine To.mono (k := 0 + 1) ?_ (by omega)
    refine i_pset (hP.p53 3 (by simp [nB])) (To.done (fin _ ?_ ?_))
    · rw [Function.update_self]; omega
    · intro r a; rw [Function.update_of_ne a, Function.update_of_ne a]
  · refine i_pjle_f (k := 2) (hP.p53 1 (by simp [nB])) (by rw [h18, h180]; exact h) ?_
    refine To.mono (k := 0 + 1) ?_ (by omega)
    refine i_pjle_t (hP.p53 2 (by simp [nB])) le_rfl (To.done (fin _ ?_ ?_))
    · rw [h18]; omega
    · intro r a; rw [Function.update_of_ne a]

end NodeStableProj.ReleaseProg5
end

section
/-! The laws of the random choices read from the tape: the head of the tape, inversion sampling
and the Fisher–Yates indices. -/

set_option linter.unusedSimpArgs false

namespace NodeStableProj.ReleaseProg5
open NodeStableProj.Main MeasureTheory
open scoped ENNReal unitInterval

instance : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance

end NodeStableProj.ReleaseProg5
end

theorem solution : type_of% @NodeStableProj.ReleaseProg5.size_part := @NodeStableProj.ReleaseProg5.size_part
