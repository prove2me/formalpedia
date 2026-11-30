-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.orderedLadderIncrementProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:57:25.06728+00:00
-- url     : https://prove2.me/submissions/84af2375-fc86-4935-8d2d-6fc45fd3ae71

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.BigOperators.Fin
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (Y : NNReal → Omega → NNReal × NNReal)
    (T : NNReal → Omega → WithTop NNReal)
    (hNested : ∀ a b : NNReal, a ≤ b → InformationAtStop F (T a) ≤ InformationAtStop F (T b))
    (hY : ∀ t, @Measurable Omega (NNReal × NNReal) (InformationAtStop F (T t)) inferInstance (Y t))
    (hReg : ∀ s t : NNReal, s ≤ t → ∀ D : Set Omega,
      @MeasurableSet Omega (InformationAtStop F (T s)) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ {w | Y t w - Y s w ∈ B}) =
          P D * P {w | Y t w - Y s w ∈ B}) :
    ∀ (k : Nat) (times : Fin (k+1) → NNReal), StrictMono times →
      ∀ A : Fin k → Set (NNReal × NNReal), (∀ i, MeasurableSet (A i)) →
        P {w | ∀ i : Fin k, Y (times i.succ) w - Y (times i.castSucc) w ∈ A i} =
          ∏ i : Fin k, P {w | Y (times i.succ) w - Y (times i.castSucc) w ∈ A i} := by
  classical
  intro k times ht A hA
  let g : Nat → NNReal := fun i => times ⟨min i k, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hg : Monotone g := by
    intro i j hij
    apply ht.monotone
    exact min_le_min_right k hij
  let B : Nat → Set (NNReal × NNReal) := fun i => if h : i < k then A ⟨i,h⟩ else univ
  have hB (i : Nat) : MeasurableSet (B i) := by
    dsimp [B]
    split_ifs with h
    · exact hA ⟨i,h⟩
    · exact MeasurableSet.univ
  let D : Nat → Set Omega := fun i => {w | Y (g (i+1)) w - Y (g i) w ∈ B i}
  let S : Nat → Set Omega := fun n => ⋂ i : Fin n, D i.val
  have hS (n : Nat) : @MeasurableSet Omega (InformationAtStop F (T (g n))) (S n) := by
    apply MeasurableSet.iInter
    intro i
    have h1 := (hY (g (i.val+1))).mono
      (hNested _ _ (hg (Nat.succ_le_of_lt i.isLt))) le_rfl
    have h2 := (hY (g i.val)).mono (hNested _ _ (hg i.isLt.le)) le_rfl
    exact ((h1.fst.sub h2.fst).prodMk (h1.snd.sub h2.snd)) (hB i.val)
  have hstep (n : Nat) : S (n+1) = S n ∩ D n := by
    ext w
    simp only [S, Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨fun i => h ⟨i.val, by omega⟩,h ⟨n,by omega⟩⟩
    · rintro ⟨h,hn⟩ i
      by_cases hi : i.val < n
      · exact h ⟨i.val,hi⟩
      · have he : i.val = n := by omega
        simpa only [he] using hn
  have hp (n : Nat) : P (S n) = ∏ i ∈ Finset.range n, P (D i) := by
    induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [hstep,hReg (g n) (g (n+1)) (hg (Nat.le_succ n)) (S n) (hS n)
        (B n) (hB n),ih,Finset.prod_range_succ]
  have he (i : Fin k) : D i.val =
      {w | Y (times i.succ) w - Y (times i.castSucc) w ∈ A i} := by
    have h1 : min (i.val+1) k = i.val+1 := min_eq_left (Nat.succ_le_of_lt i.isLt)
    have h2 : min i.val k = i.val := min_eq_left i.isLt.le
    have hs : g (i.val+1) = times i.succ := by
      unfold g
      apply congrArg times
      apply Fin.ext
      exact h1
    have hc : g i.val = times i.castSucc := by
      unfold g
      apply congrArg times
      apply Fin.ext
      exact h2
    simp [D,hs,hc,B,i.isLt]
  have hs : {w | ∀ i : Fin k, Y (times i.succ) w - Y (times i.castSucc) w ∈ A i} = S k := by
    ext w
    simp only [S,Set.mem_iInter,he,Set.mem_ofPred_eq]
  rw [hs,hp,← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl (fun i _ => congrArg (fun U => P U) (he i))
