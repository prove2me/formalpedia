-- Prove2me | solution 1 for ExPostPrivacy.two_filters
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:33:27.154804+00:00
-- url     : https://prove2.me/submissions/5ce8c1c1-da40-4df2-91b7-43697dcd8f07
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_4c.hex_88.Thm_ExPostPrivacy_separate_filter_front
import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory PrivInfoHier.Main ZCDPtoGDP.Sharp
open scoped ENNReal NNReal
open ExPostPrivacy MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open scoped symmDiff

private theorem path_dp_from_prefix {X Z : Type} [MeasurableSpace Z]
    (adj : X → X → Prop) (M : X → Measure (ℕ → Z)) (ε δ : ℝ)
    (hf : ∀ x, IsFiniteMeasure (M x))
    (hp : ∀ n : ℕ, ContinualCounting.IsApproxDP adj
      (fun x => (M x).map (fun w (i : Fin n) => w i.val)) ε δ) :
    ContinualCounting.IsApproxDP adj M ε δ := by
  intro x x' h S hS
  let P := M x
  let Q := ENNReal.ofReal (Real.exp ε) • M x'
  let d := ENNReal.ofReal δ
  have : IsFiniteMeasure P := hf x
  have : IsFiniteMeasure (M x') := hf x'
  have : IsFiniteMeasure Q := (M x').smul_finite ENNReal.ofReal_ne_top
  change P S ≤ Q S + d
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη _
  have hcover : ∃ D : Set (Set (ℕ → Z)), D.Countable ∧ D ⊆ measurableCylinders (fun _ => Z) ∧
      (P + Q) (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.mpr (univ_mem_measurableCylinders _), by simp⟩
  obtain ⟨T,hT,hd⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hcover generateFrom_measurableCylinders.symm hS
    (ENNReal.coe_pos.mpr hη)
  have hdp : P T ≤ Q T + d := by
    rw [measurableCylinders_nat] at hT
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hT
    obtain ⟨n,U,hU,rfl⟩ := hT
    let f := fun w : Fin (n+1) → Z => fun i : Finset.Iic n =>
      w ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩
    have hm : Measurable f := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
    have hm' : Measurable (fun (w : ℕ → Z) (i : Fin (n+1)) => w i.val) :=
      measurable_pi_lambda _ (fun i => measurable_pi_apply _)
    have h' := hp (n+1) x x' h (f ⁻¹' U) (hm hU)
    rw [Measure.map_apply hm' (hm hU), Measure.map_apply hm' (hm hU)] at h'
    exact h'
  have h₁ : S ⊆ T ∪ (T ∆ S) := by
    intro w hw
    simp only [Set.mem_union, Set.mem_symmDiff]
    tauto
  have h₂ : T ⊆ S ∪ (T ∆ S) := by
    intro w hw
    simp only [Set.mem_union, Set.mem_symmDiff]
    tauto
  have hq : Q T ≤ Q S + Q (T ∆ S) := (measure_mono h₂).trans (measure_union_le _ _)
  calc
    P S ≤ P T + P (T ∆ S) := (measure_mono h₁).trans (measure_union_le _ _)
    _ ≤ (Q S + Q (T ∆ S) + d) + P (T ∆ S) :=
      add_le_add_left (hdp.trans (add_le_add_left hq _)) _
    _ = Q S + d + (P + Q) (T ∆ S) := by rw [Measure.add_apply]; ac_rfl
    _ ≤ _ := add_le_add_right hd.le _


theorem solution {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (r d b : Rate R Y) (ε δ E D β : ℝ)
    (he : 0 < ε) (hd : 0 ≤ δ) (hE : 0 < E) (hD : 0 ≤ D) (hb : 0 < β) (hb' : β < 1)
    (hs : ∀ x x', adj x x' → EitherKind P x x' c r d b E (separate c r d b ε δ E D β)) :
    ContinualCounting.IsApproxDP adj (output P A (separate c r d b ε δ E D β))
      (ε + E) (δ + D + β) := by
  apply path_dp_from_prefix
  · intro x
    unfold output interLaw
    infer_instance
  intro m
  refine separate_filter_front adj P A c r d b ε δ E D β he hd hE hD hb hb' m ?_
  intro x y h
  obtain ⟨H,hH⟩ := hs x y h
  exact ⟨H,fun n _ w => hH n w⟩
