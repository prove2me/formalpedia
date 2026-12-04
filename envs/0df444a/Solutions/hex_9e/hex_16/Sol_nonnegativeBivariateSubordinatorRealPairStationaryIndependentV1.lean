-- Prove2me | solution 1 for nonnegativeBivariateSubordinatorRealPairStationaryIndependentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T23:43:09.342695+00:00
-- url     : https://prove2.me/submissions/82bc1895-de65-443b-b257-0ad6cd8a9408

import Theorems.hex_52.hex_da.Thm_bivariatePairIndependentIncrementsInsertZeroV1
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_ea.hex_eb.Def_LeanLevy_Processes_StochasticProcess
import Definitions.hex_9a.hex_4d.Def_Kyprianou_Ch06_FinCompressionIndexHelpers
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open scoped NNReal

private theorem rectangleBivariateIndependenceAux
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (hprob : P Set.univ = 1)
    (n : Nat) (f : Fin n → Ω → (ℝ × ℝ))
    (hrect : ∀ A : Fin n → Set (ℝ × ℝ),
      (∀ i, MeasurableSet (A i)) →
      P {ω | ∀ i : Fin n, f i ω ∈ A i} =
        ∏ i : Fin n, P {ω | f i ω ∈ A i}) :
    ProbabilityTheory.iIndepFun f P := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let A : Fin n → Set (ℝ × ℝ) := fun i =>
    if i ∈ S then sets i else Set.univ
  have hA : ∀ i, MeasurableSet (A i) := by
    intro i
    by_cases hi : i ∈ S
    · simpa [A, hi] using hsets i hi
    · simp [A, hi]
  have hset :
      (⋂ i ∈ S, f i ⁻¹' sets i) = {ω | ∀ i : Fin n, f i ω ∈ A i} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · intro hh i
      by_cases hi : i ∈ S
      · simpa [A, hi] using hh i hi
      · simp [A, hi]
    · intro hh i hi
      simpa [A, hi] using hh i
  rw [hset, hrect A hA]
  have hcoordinate : ∀ i : Fin n,
      P {ω | f i ω ∈ A i} =
        if i ∈ S then P (f i ⁻¹' sets i) else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [A, if_pos hi]
      rfl
    · simpa [A, hi] using hprob
  simp_rw [hcoordinate]
  simp [Finset.prod_ite]
set_option autoImplicit false
open MeasureTheory ProbabilityTheory

private theorem bivariate_strictGridIndependentIncrements
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : NNReal → Ω → (ℝ × ℝ))
    (hprob : P Set.univ = 1)
    (hindep : ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
      StrictMono times →
      ∀ A : Fin n → Set (ℝ × ℝ), (∀ i, MeasurableSet (A i)) →
        P {ω | ∀ i : Fin n,
          X (times i.succ) ω - X (times i.castSucc) ω ∈ A i} =
        ∏ i : Fin n, P {ω |
          X (times i.succ) ω - X (times i.castSucc) ω ∈ A i})
    (n : Nat) (times : Fin (n + 1) → NNReal)
    (hstrict : StrictMono times) :
    ProbabilityTheory.iIndepFun
      (fun i : Fin n =>
        ProbabilityTheory.increment X (times i.castSucc) (times i.succ)) P := by
  apply rectangleBivariateIndependenceAux P hprob n
  intro A hA
  exact hindep n times hstrict A hA

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal

private theorem realPairWeakGridIncrementsIndependentFromStrictRectanglesV1
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : NNReal → Ω → (ℝ × ℝ))
    (hprob : P Set.univ = 1)
    (hindep : ∀ (n : Nat) (times : Fin (n + 1) → NNReal),
      StrictMono times →
      ∀ A : Fin n → Set (ℝ × ℝ), (∀ i, MeasurableSet (A i)) →
        P {ω | ∀ i : Fin n,
          X (times i.succ) ω - X (times i.castSucc) ω ∈ A i} =
        ∏ i : Fin n, P {ω |
          X (times i.succ) ω - X (times i.castSucc) ω ∈ A i}) :
    ProbabilityTheory.HasIndependentIncrements X P := by
  intro m
  induction m with
  | zero =>
      intro t ht
      have hs : StrictMono t := by
        intro a b hab
        have heq : a = b := by
          apply Fin.ext
          omega
        exact False.elim (lt_irrefl a (heq ▸ hab))
      exact bivariate_strictGridIndependentIncrements
        P X hprob hindep 0 t hs
  | succ n ih =>
      intro t ht
      by_cases hs : StrictMono t
      · exact bivariate_strictGridIndependentIncrements
          P X hprob hindep (n + 1) t hs
      · have heq : ∃ k : Fin (n + 1), t k.castSucc = t k.succ := by
          by_contra hn
          push_neg at hn
          apply hs
          apply Fin.strictMono_iff_lt_succ.mpr
          intro i
          have hle : t i.castSucc ≤ t i.succ :=
            ht (Fin.castSucc_le_succ i)
          exact lt_of_le_of_ne hle (hn i)
        obtain ⟨k, hdup⟩ := heq
        let τ : Fin (n + 1) → NNReal :=
          fun i => t (k.succ.succAbove i)
        have hτmono : Monotone τ := by
          intro a b hab
          exact ht ((Fin.succAboveOrderEmb k.succ).monotone hab)
        let f : Fin (n + 1) → Ω → (ℝ × ℝ) :=
          fun i ω => X (t i.succ) ω - X (t i.castSucc) ω
        let g : Fin n → Ω → (ℝ × ℝ) :=
          fun i ω => X (τ i.succ) ω - X (τ i.castSucc) ω
        have hz : f k = fun _ => 0 := by
          funext ω
          simp [f, hdup]
        have hr : ∀ j : Fin n, f (k.succAbove j) = g j := by
          intro j
          have hright : t ((k.succAbove j).succ) =
              t (k.succ.succAbove j.succ) :=
            congrArg t (Kyprianou.Ch06.compressedGrid_endIndex n k j)
          have hleft : t ((k.succAbove j).castSucc) =
              t (k.succ.succAbove j.castSucc) := by
            by_cases hjk : j.val = k.val
            · obtain ⟨h1,h2⟩ :=
                Kyprianou.Ch06.compressedGrid_startIndex_eq n k j hjk
              rw [h1,h2]
              exact hdup.symm
            · exact congrArg t
                (Kyprianou.Ch06.compressedGrid_startIndex_ne n k j hjk)
          funext ω
          change X (t ((k.succAbove j).succ)) ω -
              X (t ((k.succAbove j).castSucc)) ω =
            X (t (k.succ.succAbove j.succ)) ω -
              X (t (k.succ.succAbove j.castSucc)) ω
          rw [hright, hleft]
        exact bivariatePairIndependentIncrementsInsertZeroV1
          P hprob n f g k hz hr (ih τ hτmono)

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : NNReal → Ω → NNReal × NNReal) (hZ : Kyprianou.Ch06.IsBivariateSubordinator P Z) :
    let R (t : NNReal) (w : Ω) : ℝ × ℝ := ((Z t w).1,(Z t w).2)
    (∀ s t : NNReal, P.map (fun w => R (s+t) w-R s w) = P.map (R t)) ∧
      (∀ (n : ℕ) (times : Fin (n+1) → NNReal), Monotone times →
        iIndepFun (fun i : Fin n => fun w =>
          R (times i.succ) w-R (times i.castSucc) w) P) := by
  classical
  dsimp only
  let c (z : NNReal × NNReal) : ℝ × ℝ := (z.1,z.2)
  let R (t : NNReal) (w : Ω) := c (Z t w)
  have hc : Measurable c :=
    (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk
      (NNReal.continuous_coe.measurable.comp measurable_snd)
  obtain ⟨hm,_,hM,hS,hI,_⟩ := hZ
  have hd (s t : NNReal) (hst : s ≤ t) :
      (fun w => R t w-R s w) =ᵐ[P] fun w => c (Z t w-Z s w) := by
    filter_upwards [hM] with w hw
    change R t w-R s w = c (Z t w-Z s w)
    apply Prod.ext
    · exact (NNReal.coe_sub (hw.1 hst)).symm
    · exact (NNReal.coe_sub (hw.2 hst)).symm
  constructor
  · intro s t
    change P.map (fun w => R (s+t) w-R s w) = P.map (c ∘ Z t)
    have hh := hd s (s+t) (le_add_right le_rfl)
    rw [Measure.map_congr hh]
    have hMeas : Measurable (fun w => Z (s+t) w-Z s w) :=
      (((hm (s+t)).fst.sub (hm s).fst).prodMk ((hm (s+t)).snd.sub (hm s).snd))
    change P.map (c ∘ fun w => Z (s+t) w-Z s w) = P.map (c ∘ Z t)
    rw [← Measure.map_map hc hMeas,hS s t,Measure.map_map hc (hm t)]
  · apply realPairWeakGridIncrementsIndependentFromStrictRectanglesV1 P R (measure_univ (μ := P))
    intro k times ht A hA
    let B (i : Fin k) := c ⁻¹' A i
    have hB (i : Fin k) : MeasurableSet (B i) := hc (hA i)
    have he (i : Fin k) := hd (times i.castSucc) (times i.succ)
      (ht.monotone (Fin.castSucc_le_succ i))
    have hAll : {w | ∀ i : Fin k, R (times i.succ) w-R (times i.castSucc) w ∈ A i} =ᵐ[P]
        {w | ∀ i : Fin k, Z (times i.succ) w-Z (times i.castSucc) w ∈ B i} := by
      filter_upwards [ae_all_iff.mpr he] with w hw
      change (∀ i : Fin k, R (times i.succ) w-R (times i.castSucc) w ∈ A i) =
        (∀ i : Fin k, c (Z (times i.succ) w-Z (times i.castSucc) w) ∈ A i)
      exact propext (forall_congr' (fun i => by rw [hw i]))
    rw [measure_congr hAll,hI k times ht B hB]
    apply Finset.prod_congr rfl
    intro i _
    apply measure_congr
    filter_upwards [he i] with w hw
    change (c (Z (times i.succ) w-Z (times i.castSucc) w) ∈ A i) =
      (R (times i.succ) w-R (times i.castSucc) w ∈ A i)
    rw [hw]
