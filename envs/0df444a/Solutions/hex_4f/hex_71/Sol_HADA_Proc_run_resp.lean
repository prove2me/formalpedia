-- Prove2me | solution 1 for HADA.Proc.run_resp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:22:00.475234+00:00
-- url     : https://prove2.me/submissions/9c4d6483-e17f-4ca1-b8c4-20fd622b25f0

import Definitions.hex_bd.hex_8a.Def_HADA_Defs
set_option autoImplicit false
open MeasureTheory
namespace HADA
namespace Proc
variable {C : Type} {M : ℕ}
theorem proc_runFrom_zero (P : Proc C M) (ω : C → Fin M → ℤ) (h : Hist C) :
    P.runFrom ω 0 h = h := by
  simp [runFrom]
theorem proc_runFrom_none (P : Proc C M) (ω : C → Fin M → ℤ) (F : ℕ) (h : Hist C)
    (hn : P.next h = none) : P.runFrom ω (F + 1) h = h := by
  simp [runFrom, hn]
theorem proc_runFrom_some (P : Proc C M) (ω : C → Fin M → ℤ) (F : ℕ) (h : Hist C) (c : C)
    (hn : P.next h = some c) :
    P.runFrom ω (F + 1) h = P.runFrom ω F (h ++ [(c, P.resp c h (ω c))]) := by
  simp [runFrom, hn]
theorem proc_props (P : Proc C M) (ω : C → Fin M → ℤ) : ∀ (F : ℕ) (h : Hist C),
    h.length ≤ (P.runFrom ω F h).length ∧ (P.runFrom ω F h).take h.length = h ∧
    (P.runFrom ω F h).length ≤ h.length + F ∧
    (∀ i (hi : i < (P.runFrom ω F h).length), h.length ≤ i →
        P.next ((P.runFrom ω F h).take i) = some ((P.runFrom ω F h)[i]'hi).1 ∧
        P.resp ((P.runFrom ω F h)[i]'hi).1 ((P.runFrom ω F h).take i)
          (ω ((P.runFrom ω F h)[i]'hi).1) = ((P.runFrom ω F h)[i]'hi).2) ∧
    ((P.runFrom ω F h).length < h.length + F → P.next (P.runFrom ω F h) = none) := by
  intro F
  induction F with
  | zero =>
    intro h
    simp only [proc_runFrom_zero]
    refine ⟨le_refl _, List.take_length, by omega, fun i hi hi' => by omega, fun h' => by omega⟩
  | succ F ih =>
    intro h
    cases hn : P.next h with
    | none =>
      rw [proc_runFrom_none P ω F h hn]
      refine ⟨le_refl _, List.take_length, by omega, fun i hi hi' => by omega, fun _ => hn⟩
    | some c =>
      rw [proc_runFrom_some P ω F h c hn]
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (h ++ [(c, P.resp c h (ω c))])
      set R := P.runFrom ω F (h ++ [(c, P.resp c h (ω c))]) with hR
      simp only [List.length_append, List.length_singleton] at h1 h2 h3 h4 h5
      have htake : R.take h.length = h := by
        have := congrArg (fun l => l.take h.length) h2
        simp only [List.take_take] at this
        rw [show min h.length (h.length + 1) = h.length by omega] at this
        rw [this]; simp
      have hget : ∀ (hi : h.length < R.length), R[h.length]'hi = (c, P.resp c h (ω c)) := by
        intro hi
        have e1 : R[h.length]? = (R.take (h.length + 1))[h.length]? := by
          rw [List.getElem?_take_of_lt (by omega)]
        rw [h2] at e1
        simp at e1
        rw [List.getElem?_eq_getElem hi] at e1
        exact Option.some.inj e1
      refine ⟨by omega, htake, by omega, ?_, fun hl => h5 (by omega)⟩
      intro i hi hi'
      rcases Nat.eq_or_lt_of_le hi' with heq | hlt
      · subst heq
        rw [hget hi, htake]
        exact ⟨hn, rfl⟩
      · exact h4 i hi (by omega)
theorem proc_unique (P : Proc C M) (ω : C → Fin M → ℤ) : ∀ (F : ℕ) (h T : Hist C),
    h.length ≤ T.length → T.take h.length = h → T.length ≤ h.length + F →
    (∀ i (hi : i < T.length), h.length ≤ i → P.next (T.take i) = some (T[i]'hi).1 ∧
        P.resp (T[i]'hi).1 (T.take i) (ω (T[i]'hi).1) = (T[i]'hi).2) →
    (T.length < h.length + F → P.next T = none) → P.runFrom ω F h = T := by
  intro F
  induction F with
  | zero =>
    intro h T h1 h2 h3 _ _
    rw [proc_runFrom_zero, ← h2, List.take_of_length_le (by omega)]
  | succ F ih =>
    intro h T h1 h2 h3 h4 h5
    have hTeq : T.length = h.length → T = h := by
      intro e; rw [← h2, List.take_of_length_le (by omega)]
    cases hn : P.next h with
    | none =>
      rw [proc_runFrom_none P ω F h hn]
      rcases Nat.eq_or_lt_of_le h1 with e | hlt
      · exact (hTeq e.symm).symm
      · have := (h4 h.length hlt le_rfl).1
        rw [h2, hn] at this
        exact absurd this (by simp)
    | some c =>
      rw [proc_runFrom_some P ω F h c hn]
      rcases Nat.eq_or_lt_of_le h1 with e | hlt
      · have hT := hTeq e.symm
        have := h5 (by omega)
        rw [hT, hn] at this
        exact absurd this (by simp)
      · obtain ⟨s1, s2⟩ := h4 h.length hlt le_rfl
        rw [h2, hn] at s1
        have hc : c = (T[h.length]'hlt).1 := Option.some.inj s1
        rw [h2] at s2
        have hext : h ++ [(c, P.resp c h (ω c))] = T.take (h.length + 1) := by
          rw [List.take_succ_eq_append_getElem hlt, h2]
          congr 2
          subst hc
          rw [s2]
        apply ih
        · simp; omega
        · rw [hext]; simp
        · simp; omega
        · intro i hi hi'
          simp at hi'
          exact h4 i hi (by omega)
        · intro hl; simp at hl; exact h5 (by omega)
theorem run_valid (P : Proc C M) (ω : C → Fin M → ℤ) (F : ℕ) : P.Valid F (P.run ω F) := by
  obtain ⟨_, _, h3, h4, h5⟩ := proc_props P ω F []
  simp only [List.length_nil, zero_add] at h3 h4 h5
  exact ⟨h3, fun i hi => (h4 i hi (Nat.zero_le _)).1, h5⟩
theorem run_resp (P : Proc C M) (ω : C → Fin M → ℤ) (F : ℕ) (i : ℕ)
    (hi : i < (P.run ω F).length) :
    ((P.run ω F)[i]'hi).2 =
      P.resp ((P.run ω F)[i]'hi).1 ((P.run ω F).take i) (ω ((P.run ω F)[i]'hi).1) := by
  obtain ⟨_, _, _, h4, _⟩ := proc_props P ω F []
  exact ((h4 i hi (Nat.zero_le _)).2).symm
theorem proc_run_eq_iff (P : Proc C M) (ω : C → Fin M → ℤ) (F : ℕ) (T : Hist C)
    (hT : P.Valid F T) : P.run ω F = T ↔ ω ∈ Set.univ.pi (fun c => P.cons c T) := by
  constructor
  · rintro rfl
    intro c _ i hi hc
    rw [run_resp P ω F i hi]
    subst hc
    rfl
  · intro hω
    obtain ⟨v1, v2, v3⟩ := hT
    apply proc_unique P ω F [] T (by simp) (by simp) (by simpa using v1)
    · intro i hi _
      refine ⟨v2 i hi, ?_⟩
      exact hω (T[i]'hi).1 (Set.mem_univ _) i hi rfl
    · intro hl; exact v3 (by simpa using hl)
theorem run_law [Fintype C] (σ : ℝ) (P : Proc C M) (F : ℕ) (T : Hist C) (hT : P.Valid F T) :
    noiseMeas C M σ {ω | P.run ω F = T} = ∏ c, vecMeas M σ (P.cons c T) := by
  have : {ω | P.run ω F = T} = Set.univ.pi (fun c => P.cons c T) := by
    ext ω; exact proc_run_eq_iff P ω F T hT
  rw [this]
  have : IsProbabilityMeasure (vecMeas M σ) := by unfold vecMeas; infer_instance
  unfold noiseMeas
  rw [Measure.pi_pi]
end Proc
end HADA

open MeasureTheory IsRandomnessNecessaryADA.Plain
open HADA
theorem solution {C : Type} {M : ℕ} (P : Proc C M) (ω : C → Fin M → ℤ) (F : ℕ) (i : ℕ)
    (hi : i < (P.run ω F).length) :
    ((P.run ω F)[i]'hi).2 =
      P.resp ((P.run ω F)[i]'hi).1 ((P.run ω F).take i) (ω ((P.run ω F)[i]'hi).1) := @HADA.Proc.run_resp C M P ω F i hi
