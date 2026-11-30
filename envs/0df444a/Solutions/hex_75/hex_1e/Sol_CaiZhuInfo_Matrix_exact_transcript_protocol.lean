-- Prove2me | solution 1 for CaiZhuInfo.Matrix.exact_transcript_protocol
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:05:08.66942+00:00
-- url     : https://prove2.me/submissions/c39942c2-1b0c-46c9-8abe-c8d160a93a54

import Mathlib
import Definitions.hex_30.hex_8e.Def_CaiZhuInfo_Matrix_protocolKernel

open MeasureTheory
open scoped Classical ENNReal

namespace CZ_PROTO
open CaiZhuInfo.Matrix

def chainA : ℕ → CommunicationTree → CommunicationTree
  | 0, T => T
  | n + 1, T => .alice (chainA n T) (chainA n T)

def chainB : ℕ → CommunicationTree → CommunicationTree
  | 0, T => T
  | n + 1, T => .bob (chainB n T) (chainB n T)

def msgs (a : List Bool → Bool) : ℕ → List Bool → List Bool
  | 0, _ => []
  | n + 1, h => a h :: msgs a n (h ++ [a h])

theorem execute_chainA (T : CommunicationTree) (a b : List Bool → Bool) :
    ∀ (n : ℕ) (h : List Bool), (chainA n T).execute a b h = T.execute a b (h ++ msgs a n h) := by
  intro n
  induction n with
  | zero => intro h; simp [chainA, msgs]
  | succ n ih =>
    intro h
    simp only [chainA, CommunicationTree.execute, msgs]
    cases hah : a h <;> simp [ih]

theorem execute_chainB (T : CommunicationTree) (a b : List Bool → Bool) :
    ∀ (n : ℕ) (h : List Bool), (chainB n T).execute a b h = T.execute a b (h ++ msgs b n h) := by
  intro n
  induction n with
  | zero => intro h; simp [chainB, msgs]
  | succ n ih =>
    intro h
    simp only [chainB, CommunicationTree.execute, msgs]
    cases hbh : b h <;> simp [ih]

theorem msgs_eq : ∀ (n : ℕ) (a : List Bool → Bool) (A : ℕ → Bool) (h : List Bool),
    (∀ l : List Bool, a (h ++ l) = A l.length) → msgs a n h = List.ofFn (fun j : Fin n => A j) := by
  intro n
  induction n with
  | zero => intro a A h _; simp [msgs]
  | succ n ih =>
    intro a A h hA
    have h0 : a h = A 0 := by simpa using hA []
    rw [msgs, ih a (fun k => A (k + 1)) (h ++ [a h]), List.ofFn_succ, h0]
    · simp
    · intro l
      have := hA ([a h] ++ l)
      rw [← List.append_assoc] at this
      rw [this]; congr 1

def code (N : ℕ) (i : ℕ) : List Bool := List.ofFn (fun j : Fin N => decide (j.val = i))

theorem code_inj {N i i' : ℕ} (hi : i < N) (h : code N i = code N i') : i = i' := by
  unfold code at h
  have := congrFun (List.ofFn_inj.1 h) ⟨i, hi⟩
  simpa using this

theorem code_length (N i : ℕ) : (code N i).length = N := by simp [code]

noncomputable def trivSource : RandomSource := ⟨Unit, inferInstance, Measure.dirac (), inferInstance⟩

end CZ_PROTO

open CZ_PROTO CaiZhuInfo.Matrix in
theorem solution {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty Z] [MeasurableSpace X] [MeasurableSpace Y] (f : X → Y → Z) :
    ∃ P : Protocol X Y Z, P.TranscriptDetermined ∧ ∀ x y, P.pointwiseError f x y = 0 := by
  let NX := Fintype.card X
  let NZ := Fintype.card Z
  let idx : X → ℕ := fun x => (Fintype.equivFin X x).val
  let idz : Z → ℕ := fun z => (Fintype.equivFin Z z).val
  let decX : List Bool → Option X := fun l =>
    if hx : ∃ x, code NX (idx x) = l then some (Classical.choose hx) else none
  let decZ : List Bool → Z := fun l =>
    if hz : ∃ z, code NZ (idz z) = l then Classical.choose hz else Classical.arbitrary Z
  let bobIdx : List Bool → Y → ℕ := fun pre y =>
    match decX pre with
    | some x => idz (f x y)
    | none => 0
  have hdecX : ∀ x, decX (code NX (idx x)) = some x := by
    intro x
    have hx : ∃ x', code NX (idx x') = code NX (idx x) := ⟨x, rfl⟩
    simp only [decX, dif_pos hx]
    have hs := Classical.choose_spec hx
    have := code_inj (Fintype.equivFin X _).isLt hs
    exact congrArg some ((Fintype.equivFin X).injective (Fin.ext this))
  have hdecZ : ∀ z, decZ (code NZ (idz z)) = z := by
    intro z
    have hz : ∃ z', code NZ (idz z') = code NZ (idz z) := ⟨z, rfl⟩
    simp only [decZ, dif_pos hz]
    have hs := Classical.choose_spec hz
    have := code_inj (Fintype.equivFin Z _).isLt hs
    exact (Fintype.equivFin Z).injective (Fin.ext this)
  let P : Protocol X Y Z :=
    { shared := trivSource
      privateA := trivSource
      privateB := trivSource
      tree := chainA NX (chainB NZ .leaf)
      sendA := fun x _ _ h => decide (h.length = idx x)
      sendB := fun y _ _ h => decide (h.length - NX = bobIdx (h.take NX) y)
      out := fun _ _ _ h => decZ (h.drop NX)
      sendA_measurable := fun _ _ => measurable_const
      sendB_measurable := fun _ _ => measurable_const
      out_measurable := fun _ _ => @measurable_const _ _ ⊤ _ _ }
  have hhist : ∀ x y c, P.history x y c = code NX (idx x) ++ code NZ (idz (f x y)) := by
    intro x y c
    simp only [Protocol.history, P]
    rw [execute_chainA, execute_chainB]
    simp only [CommunicationTree.execute, List.nil_append]
    have hA : msgs (fun h => decide (h.length = idx x)) NX [] = code NX (idx x) := by
      exact msgs_eq _ _ (fun k => decide (k = idx x)) _ (by intro l; simp)
    rw [hA]
    have hB : msgs (fun h => decide (h.length - NX = bobIdx (h.take NX) y)) NZ (code NX (idx x)) =
        code NZ (idz (f x y)) := by
      refine msgs_eq _ _ (fun k => decide (k = idz (f x y))) _ ?_
      intro l
      rw [List.take_left' (code_length _ _)]
      simp only [List.length_append, code_length, bobIdx, hdecX]
      congr 1
      simp
    rw [hB]
  have hout : ∀ x y c, P.output x y c = f x y := by
    intro x y c
    simp only [Protocol.output]
    rw [hhist]
    simp only [P]
    rw [List.drop_left' (code_length _ _), hdecZ]
  refine ⟨P, ⟨fun π => decZ (π.2.drop NX), ?_, ?_⟩, ?_⟩
  · intro S _
    exact measurable_snd (t := (fun l : List Bool => decZ (l.drop NX)) ⁻¹' S)
      MeasurableSpace.measurableSet_top
  · intro x y
    exact Filter.Eventually.of_forall (fun c => rfl)
  · intro x y
    simp only [Protocol.pointwiseError, hout, ne_eq, not_true_eq_false, Set.ofPred_false,
      measure_empty, ENNReal.toReal_zero]
