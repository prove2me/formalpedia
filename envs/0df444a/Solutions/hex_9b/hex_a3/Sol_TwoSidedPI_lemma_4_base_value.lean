-- Prove2me | solution 1 for TwoSidedPI.lemma_4_base_value
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T20:49:29.184159+00:00
-- url     : https://prove2.me/submissions/33245a52-592a-43b5-8998-218f880fc543

import Mathlib
import Definitions.hex_66.hex_71.Def_TwoSidedPI_OptB
import Definitions.hex_52.hex_98.Def_TwoSidedPI_Prices
import Definitions.hex_ce.hex_af.Def_TwoSidedPI_Outcome
import Definitions.hex_95.hex_6a.Def_TwoSidedPI_Algorithm1
import Theorems.hex_92.hex_17.Thm_TwoSidedPI_lemma_5

open MeasureTheory TwoSidedPI

namespace TwoSidedPI_Lemma4Base

/-! ### Step unfolding and pick lemmas -/

lemma step_of_not_nonempty {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (b : B ⊕ S → ℝ) (st : State B S) (hne : ¬ (st.MBUY.Nonempty ∧ st.MSELL.Nonempty)) :
    step M D rkB rkS b st = st := by
  unfold step
  classical
  exact dif_neg hne

lemma step_of_not_canAdd {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (b : B ⊕ S → ℝ) (st : State B S) (hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty)
    {i : B} (hi : i = pickBuyer M D rkB st.AB st.r st.MBUY hne.1)
    (hcan : ¬ CanAdd M st.AB st.r i) :
    step M D rkB rkS b st = { st with MBUY := st.MBUY.erase i } := by
  subst hi
  unfold step
  classical
  rw [dif_pos hne]
  exact if_neg hcan

lemma step_of_keep {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (b : B ⊕ S → ℝ) (st : State B S) (hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty)
    {j : S} {i : B} {p : ℝ}
    (hj : j = pickSeller D rkS st.MSELL hne.2)
    (hi : i = pickBuyer M D rkB st.AB st.r st.MBUY hne.1)
    (hp : p = priceReal M D st.AB st.r i j)
    (hcan : CanAdd M st.AB st.r i) (hkeep : p < b (Sum.inr j)) :
    step M D rkB rkS b st =
      { st with AS := insert j st.AS, MSELL := st.MSELL.erase j, r := st.r - 1,
                log := st.log ++ [Offer.mk i j p Response.keep] } := by
  subst hj; subst hi; subst hp
  unfold step
  classical
  rw [dif_pos hne]; dsimp only; rw [if_pos hcan, if_pos hkeep]

lemma step_of_trade {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (b : B ⊕ S → ℝ) (st : State B S) (hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty)
    {j : S} {i : B} {p : ℝ}
    (hj : j = pickSeller D rkS st.MSELL hne.2)
    (hi : i = pickBuyer M D rkB st.AB st.r st.MBUY hne.1)
    (hp : p = priceReal M D st.AB st.r i j)
    (hcan : CanAdd M st.AB st.r i) (hkeep : ¬ p < b (Sum.inr j)) (htrade : p < b (Sum.inl i)) :
    step M D rkB rkS b st =
      { st with AB := insert i st.AB, MBUY := st.MBUY.erase i, MSELL := st.MSELL.erase j,
                log := st.log ++ [Offer.mk i j p Response.trade] } := by
  subst hj; subst hi; subst hp
  unfold step
  classical
  rw [dif_pos hne]; dsimp only; rw [if_pos hcan, if_neg hkeep, if_pos htrade]

lemma step_of_decline {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (b : B ⊕ S → ℝ) (st : State B S) (hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty)
    {j : S} {i : B} {p : ℝ}
    (hj : j = pickSeller D rkS st.MSELL hne.2)
    (hi : i = pickBuyer M D rkB st.AB st.r st.MBUY hne.1)
    (hp : p = priceReal M D st.AB st.r i j)
    (hcan : CanAdd M st.AB st.r i) (hkeep : ¬ p < b (Sum.inr j)) (htrade : ¬ p < b (Sum.inl i)) :
    step M D rkB rkS b st =
      { st with MBUY := st.MBUY.erase i, log := st.log ++ [Offer.mk i j p Response.decline] } := by
  subst hj; subst hi; subst hp
  unfold step
  classical
  rw [dif_pos hne]; dsimp only; rw [if_pos hcan, if_neg hkeep, if_neg htrade]

lemma pickSeller_mem {B S : Type*} (D : B ⊕ S → Measure ℝ) (rkS : S → ℕ)
    (T : Finset S) (h : T.Nonempty) :
    pickSeller D rkS T h ∈ T :=
  (Classical.choose_spec (T.exists_min_image (fun j => toLex (thrS D j, rkS j)) h)).1

lemma pickBuyer_mem {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ)
    (AB : Finset B) (r : ℕ) (T : Finset B) (h : T.Nonempty) :
    pickBuyer M D rkB AB r T h ∈ T :=
  (Classical.choose_spec (T.exists_max_image (fun i => toLex (thrB M D AB r i, rkB i)) h)).1

/-! ### Measure-theoretic helpers -/

lemma coord_integrable {B S : Type*} [Fintype B] [Fintype S]
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hDi : ∀ a, Integrable id (D a)) (a : B ⊕ S) :
    Integrable (fun v : B ⊕ S → ℝ => v a) (Measure.pi D) :=
  (measurePreserving_eval D a).integrable_comp_of_integrable (hDi a)

lemma integral_coord_eq_thrS {B S : Type*} [Fintype B] [Fintype S]
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)] (j : S) :
    ∫ v, v (Sum.inr j) ∂(Measure.pi D) = thrS D j := by
  unfold thrS
  have hmeas : Measurable (Function.eval (Sum.inr j) : (B ⊕ S → ℝ) → ℝ) :=
    measurable_pi_apply (Sum.inr j)
  have hid : AEStronglyMeasurable (fun x : ℝ => x)
      ((Measure.pi D).map (Function.eval (Sum.inr j))) :=
    aestronglyMeasurable_id
  rw [← (measurePreserving_eval D (Sum.inr j)).map_eq]
  exact (integral_map hmeas.aemeasurable hid).symm

lemma optB_integrable {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hDi : ∀ a, Integrable id (D a)) (Y : Finset B) (r : ℕ) :
    Integrable (fun v : B ⊕ S → ℝ => optB M (fun k => v (Sum.inl k)) Y r) (Measure.pi D) := by
  have hcoord := coord_integrable D hDi
  unfold optB
  classical
  set F := Finset.univ.filter
    (fun B' : Finset B => Disjoint B' Y ∧ M.Indep ↑(B' ∪ Y) ∧ (B' ∪ Y).card ≤ r)
  by_cases hF : F.Nonempty
  · simp only [dif_pos hF]
    have hsum_int : ∀ B' : Finset B,
        Integrable (fun v : B ⊕ S → ℝ => ∑ k ∈ B', v (Sum.inl k)) (Measure.pi D) := fun B' =>
      integrable_finsetSum B' (fun k _ => hcoord (Sum.inl k))
    have hmeas : AEStronglyMeasurable
        (fun v : B ⊕ S → ℝ => F.sup' hF (fun B' => ∑ k ∈ B', v (Sum.inl k))) (Measure.pi D) := by
      have hm : ∀ (T : Finset (Finset B)) (hT : T.Nonempty),
          AEStronglyMeasurable
            (fun v : B ⊕ S → ℝ => T.sup' hT (fun B' => ∑ k ∈ B', v (Sum.inl k))) (Measure.pi D) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro hT; exact absurd hT Finset.not_nonempty_empty
        | @insert B' T' hBT' ih =>
          intro hT
          by_cases hT' : T'.Nonempty
          · have heq : (fun v : B ⊕ S → ℝ =>
                (insert B' T').sup' hT (fun C => ∑ k ∈ C, v (Sum.inl k))) =
                (fun v => (∑ k ∈ B', v (Sum.inl k)) ⊔
                  T'.sup' hT' (fun C => ∑ k ∈ C, v (Sum.inl k))) := by
              funext v; exact Finset.sup'_insert hT' _
            rw [heq]
            exact (hsum_int B').aestronglyMeasurable.sup (ih hT')
          · have hT0 : T' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT'
            subst hT0
            simpa using (hsum_int B').aestronglyMeasurable
      exact hm F hF
    have hbound_int : Integrable (fun v : B ⊕ S → ℝ => ∑ k : B, ‖v (Sum.inl k)‖) (Measure.pi D) :=
      integrable_finsetSum Finset.univ (fun k _ => (hcoord (Sum.inl k)).norm)
    refine hbound_int.mono' hmeas (Filter.Eventually.of_forall (fun v => ?_))
    rw [Real.norm_eq_abs, abs_le]
    have ⟨B0, hB0⟩ := hF
    constructor
    · have hle : ∑ k ∈ B0, v (Sum.inl k) ≤ F.sup' hF (fun B' => ∑ k ∈ B', v (Sum.inl k)) :=
        Finset.le_sup' (fun B' => ∑ k ∈ B', v (Sum.inl k)) hB0
      have h1 : -(∑ k : B, ‖v (Sum.inl k)‖) ≤ ∑ k ∈ B0, v (Sum.inl k) := by
        have h2 : |∑ k ∈ B0, v (Sum.inl k)| ≤ ∑ k : B, |v (Sum.inl k)| := by
          calc |∑ k ∈ B0, v (Sum.inl k)|
              ≤ ∑ k ∈ B0, |v (Sum.inl k)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k : B, |v (Sum.inl k)| :=
                Finset.sum_le_univ_sum_of_nonneg (fun k => abs_nonneg _)
        simp only [Real.norm_eq_abs]
        linarith [(abs_le.mp h2).1]
      linarith
    · refine Finset.sup'_le hF _ (fun B' _ => ?_)
      calc ∑ k ∈ B', v (Sum.inl k)
          ≤ ∑ k ∈ B', |v (Sum.inl k)| := Finset.sum_le_sum (fun k _ => le_abs_self _)
        _ ≤ ∑ k : B, |v (Sum.inl k)| := Finset.sum_le_univ_sum_of_nonneg (fun k => abs_nonneg _)
        _ = ∑ k : B, ‖v (Sum.inl k)‖ := by simp [Real.norm_eq_abs]
  · simp only [dif_neg hF]
    exact integrable_const 0

lemma ae_nonneg_pi {B S : Type*} [Fintype B] [Fintype S]
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) :
    ∀ᵐ v ∂(Measure.pi D), ∀ k : B, 0 ≤ v (Sum.inl k) := by
  have hae : ∀ k : B, ∀ᵐ v ∂(Measure.pi D), 0 ≤ v (Sum.inl k) := by
    intro k
    have hmp : MeasurePreserving (Function.eval (Sum.inl k : B ⊕ S)) (Measure.pi D) (D (Sum.inl k)) :=
      measurePreserving_eval D (Sum.inl k)
    have h1 : ∀ᵐ x ∂(D (Sum.inl k)), 0 ≤ x := by
      rw [ae_iff]
      convert hD0 (Sum.inl k) using 2
      ext x; simp
    exact hmp.quasiMeasurePreserving.ae h1
  exact ae_all_iff.mpr hae

/-! ### Finite-range measurable functions and `run1` -/

def IsFiniteMeasurable {α β : Type*} [MeasurableSpace α] (g : α → β) : Prop :=
  ∃ T : Finset β, (∀ x, g x ∈ T) ∧ (∀ y ∈ T, MeasurableSet {x | g x = y})

lemma isFiniteMeasurable_const {α β : Type*} [MeasurableSpace α] (c : β) :
    IsFiniteMeasurable (fun _ : α => c) := by
  refine ⟨{c}, fun _ => Finset.mem_singleton_self c, fun y hy => ?_⟩
  rw [Finset.mem_singleton.mp hy]
  simp

lemma isFiniteMeasurable_step_fixed {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ) (st : State B S) :
    IsFiniteMeasurable (fun v : B ⊕ S → ℝ => step M D rkB rkS v st) := by
  classical
  by_cases hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty
  · set j := pickSeller D rkS st.MSELL hne.2
    set i := pickBuyer M D rkB st.AB st.r st.MBUY hne.1
    by_cases hcan : CanAdd M st.AB st.r i
    · set p := priceReal M D st.AB st.r i j
      set stK : State B S :=
        { st with AS := insert j st.AS, MSELL := st.MSELL.erase j, r := st.r - 1,
                  log := st.log ++ [Offer.mk i j p Response.keep] }
      set stT : State B S :=
        { st with AB := insert i st.AB, MBUY := st.MBUY.erase i, MSELL := st.MSELL.erase j,
                  log := st.log ++ [Offer.mk i j p Response.trade] }
      set stD : State B S :=
        { st with MBUY := st.MBUY.erase i,
                  log := st.log ++ [Offer.mk i j p Response.decline] }
      have hK : MeasurableSet {v : B ⊕ S → ℝ | p < v (Sum.inr j)} :=
        measurableSet_lt measurable_const (measurable_pi_apply _)
      have hT : MeasurableSet {v : B ⊕ S → ℝ | p < v (Sum.inl i)} :=
        measurableSet_lt measurable_const (measurable_pi_apply _)
      have hstep : ∀ v, step M D rkB rkS v st =
          if p < v (Sum.inr j) then stK else if p < v (Sum.inl i) then stT else stD := by
        intro v
        by_cases hk : p < v (Sum.inr j)
        · rw [if_pos hk]; exact step_of_keep M D rkB rkS v st hne rfl rfl rfl hcan hk
        · rw [if_neg hk]
          by_cases ht : p < v (Sum.inl i)
          · rw [if_pos ht]; exact step_of_trade M D rkB rkS v st hne rfl rfl rfl hcan hk ht
          · rw [if_neg ht]; exact step_of_decline M D rkB rkS v st hne rfl rfl rfl hcan hk ht
      refine ⟨{stK, stT, stD}, fun v => ?_, fun y _ => ?_⟩
      · dsimp only; rw [hstep v]
        split_ifs <;> simp
      · have hfiber : {v : B ⊕ S → ℝ | step M D rkB rkS v st = y} =
            ({v | p < v (Sum.inr j)} ∩ {v | stK = y}) ∪
            ({v | p < v (Sum.inr j)}ᶜ ∩ {v | p < v (Sum.inl i)} ∩ {v | stT = y}) ∪
            ({v | p < v (Sum.inr j)}ᶜ ∩ {v | p < v (Sum.inl i)}ᶜ ∩ {v | stD = y}) := by
          ext v
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
          rw [hstep v]
          by_cases hk : p < v (Sum.inr j)
          · simp [hk]
          · by_cases ht : p < v (Sum.inl i) <;> simp [hk, ht]
        rw [hfiber]
        exact ((hK.inter (MeasurableSet.const _)).union
          ((hK.compl.inter hT).inter (MeasurableSet.const _))).union
          ((hK.compl.inter hT.compl).inter (MeasurableSet.const _))
    · have hstep : ∀ v, step M D rkB rkS v st = { st with MBUY := st.MBUY.erase i } :=
        fun v => step_of_not_canAdd M D rkB rkS v st hne rfl hcan
      simpa only [hstep] using isFiniteMeasurable_const (α := B ⊕ S → ℝ) { st with MBUY := st.MBUY.erase i }
  · have hstep : ∀ v, step M D rkB rkS v st = st :=
      fun v => step_of_not_nonempty M D rkB rkS v st hne
    simpa only [hstep] using isFiniteMeasurable_const (α := B ⊕ S → ℝ) st

lemma isFiniteMeasurable_step_comp {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    {g : (B ⊕ S → ℝ) → State B S} (hg : IsFiniteMeasurable g) :
    IsFiniteMeasurable (fun v => step M D rkB rkS v (g v)) := by
  classical
  rcases hg with ⟨T, hmem, hmeas⟩
  have hfixed : ∀ st : State B S, ∃ U : Finset (State B S),
      (∀ v, step M D rkB rkS v st ∈ U) ∧
      (∀ y ∈ U, MeasurableSet {v : B ⊕ S → ℝ | step M D rkB rkS v st = y}) :=
    fun st => isFiniteMeasurable_step_fixed M D rkB rkS st
  choose U hUmem hUmeas using hfixed
  refine ⟨T.biUnion U, ?_, ?_⟩
  · intro v
    exact Finset.mem_biUnion.mpr ⟨g v, hmem v, hUmem (g v) v⟩
  · intro y _
    have hfiber : {v : B ⊕ S → ℝ | step M D rkB rkS v (g v) = y} =
        ⋃ st ∈ T, ({v | g v = st} ∩ {v | step M D rkB rkS v st = y}) := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      constructor
      · intro h; exact ⟨g v, hmem v, rfl, h⟩
      · rintro ⟨st, _, rfl, h⟩; exact h
    rw [hfiber]
    refine Finset.measurableSet_biUnion T (fun st hst => ?_)
    by_cases hy : y ∈ U st
    · exact (hmeas st hst).inter (hUmeas st y hy)
    · have hempty : {v : B ⊕ S → ℝ | step M D rkB rkS v st = y} = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; exact hy (h ▸ hUmem st v)
      rw [hempty, Set.inter_empty]
      exact MeasurableSet.empty

lemma isFiniteMeasurable_run1 {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ) :
    IsFiniteMeasurable (run1 M D rkB rkS) := by
  have hiter : ∀ n : ℕ, IsFiniteMeasurable (fun v => (step M D rkB rkS v)^[n] (State.init B S)) := by
    intro n
    induction n with
    | zero => exact isFiniteMeasurable_const (State.init B S)
    | succ k ih =>
      have heq : (fun v => (step M D rkB rkS v)^[k + 1] (State.init B S)) =
          (fun v => step M D rkB rkS v ((step M D rkB rkS v)^[k] (State.init B S))) := by
        funext v; exact Function.iterate_succ_apply' _ k _
      rw [heq]
      exact isFiniteMeasurable_step_comp M D rkB rkS ih
  exact hiter (Fintype.card B + Fintype.card S)

lemma integrable_comp_finiteMeasurable {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → β} (hg : IsFiniteMeasurable g) (f : β → ℝ) :
    Integrable (fun x => f (g x)) μ := by
  classical
  rcases hg with ⟨T, hmem, hmeas⟩
  have heq : (fun x => f (g x)) = fun x => ∑ y ∈ T, Set.indicator {z | g z = y} (fun _ => f y) x := by
    funext x
    rw [Finset.sum_eq_single (g x)]
    · simp
    · intro y _ hyx
      exact Set.indicator_of_notMem (by simp [Ne.symm hyx]) _
    · intro hx; exact absurd (hmem x) hx
  rw [heq]
  exact integrable_finsetSum T (fun y hy => (integrable_const (f y)).indicator (hmeas y hy))

lemma integrable_prod_finiteMeasurable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} [IsFiniteMeasure μ] {ν : Measure γ} [SFinite ν]
    {g : α → β} (hg : IsFiniteMeasurable g) (F : β → γ → ℝ)
    (hF : ∀ y, Integrable (F y) ν) :
    Integrable (fun w : α × γ => F (g w.1) w.2) (μ.prod ν) := by
  classical
  rcases hg with ⟨T, hmem, hmeas⟩
  have heq : (fun w : α × γ => F (g w.1) w.2) =
      fun w => ∑ y ∈ T, (Set.indicator {z | g z = y} (fun _ => (1 : ℝ)) w.1) * F y w.2 := by
    funext w
    rw [Finset.sum_eq_single (g w.1)]
    · simp
    · intro y _ hyx
      rw [Set.indicator_of_notMem (by simp [Ne.symm hyx]), zero_mul]
    · intro hx; exact absurd (hmem w.1) hx
  rw [heq]
  refine integrable_finsetSum T (fun y hy => ?_)
  exact ((integrable_const (1 : ℝ)).indicator (hmeas y hy)).mul_prod (hF y)

/-! ### State invariants and telescoping bound -/

def payOf {B S : Type*} [DecidableEq B] (st : State B S) (i : B) : ℝ :=
  ((st.log.filter (fun o => decide (o.buyer = i ∧ o.response = Response.trade))).map Offer.price).sum

def psOf {B S : Type*} [DecidableEq S] (st : State B S) (j : S) : ℝ :=
  (((st.log.filter (fun o => decide (o.seller = j))).getLast?).map Offer.price).getD 0

def baseVal {B S : Type*} [DecidableEq B] [DecidableEq S] (st : State B S) : ℝ :=
  ∑ i ∈ st.AB, payOf st i + ∑ j ∈ st.AS, psOf st j

structure BaseInv {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (st : State B S) : Prop where
  disjB : Disjoint st.AB st.MBUY
  disjS : Disjoint st.AS st.MSELL
  tradeBuyerMem : ∀ o ∈ st.log, o.response = Response.trade → o.buyer ∈ st.AB
  bound :
    baseVal st + (1 / 3 : ℝ) * ∫ u, optB M (fun k => u (Sum.inl k)) st.AB st.r ∂(Measure.pi D)
      + (1 / 3 : ℝ) * ∑ j ∈ st.MSELL, thrS D j ≥
      (1 / 3 : ℝ) * ∫ u, optB M (fun k => u (Sum.inl k)) ∅ (Fintype.card S) ∂(Measure.pi D)
      + (1 / 3 : ℝ) * ∑ j : S, thrS D j

lemma baseInv_init {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) :
    BaseInv M D (State.init B S) where
  disjB := Finset.disjoint_empty_left _
  disjS := Finset.disjoint_empty_left _
  tradeBuyerMem := by intro o ho; simp [State.init] at ho
  bound := by
    simp [State.init, baseVal]

lemma payOf_append_not_trade {B S : Type*} [DecidableEq B] (st : State B S)
    (i k : B) (j : S) (p : ℝ) {resp : Response} (hresp : resp ≠ Response.trade) :
    payOf { st with log := st.log ++ [Offer.mk i j p resp] } k = payOf st k := by
  simp [payOf, hresp]

lemma psOf_append_ne {B S : Type*} [DecidableEq S] (st : State B S)
    (i : B) (j s : S) (p : ℝ) (resp : Response) (hne : j ≠ s) :
    psOf { st with log := st.log ++ [Offer.mk i j p resp] } s = psOf st s := by
  simp [psOf, hne]

lemma psOf_append_eq {B S : Type*} [DecidableEq S] (st : State B S)
    (i : B) (j : S) (p : ℝ) (resp : Response) :
    psOf { st with log := st.log ++ [Offer.mk i j p resp] } j = p := by
  simp [psOf]

lemma payOf_append_trade_ne {B S : Type*} [DecidableEq B] (st : State B S)
    (i k : B) (j : S) (p : ℝ) (hne : i ≠ k) :
    payOf { st with log := st.log ++ [Offer.mk i j p Response.trade] } k = payOf st k := by
  simp [payOf, hne]

lemma payOf_append_trade_eq {B S : Type*} [DecidableEq B] (st : State B S)
    (i : B) (j : S) (p : ℝ)
    (hnone : ∀ o ∈ st.log, o.response = Response.trade → o.buyer ≠ i) :
    payOf { st with log := st.log ++ [Offer.mk i j p Response.trade] } i = p := by
  unfold payOf
  simp only [List.filter_append, List.map_append, List.sum_append]
  have hnil : st.log.filter (fun o => decide (o.buyer = i ∧ o.response = Response.trade)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro o ho
    simp only [decide_eq_true_eq, not_and]
    intro hbi htr
    exact hnone o ho htr hbi
  rw [hnil]
  simp

lemma baseInv_step {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (hE : M.E = Set.univ)
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) (hDi : ∀ a, Integrable id (D a))
    (rkB : B → ℕ) (rkS : S → ℕ) (v : B ⊕ S → ℝ) (st : State B S)
    (h : BaseInv M D st) :
    BaseInv M D (step M D rkB rkS v st) := by
  by_cases hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty
  · set j := pickSeller D rkS st.MSELL hne.2
    set i := pickBuyer M D rkB st.AB st.r st.MBUY hne.1
    set p := priceReal M D st.AB st.r i j
    have hjM : j ∈ st.MSELL := pickSeller_mem D rkS st.MSELL hne.2
    have hiM : i ∈ st.MBUY := pickBuyer_mem M D rkB st.AB st.r st.MBUY hne.1
    have hiAB : i ∉ st.AB := fun hi => Finset.disjoint_left.mp h.disjB hi hiM
    have hjAS : j ∉ st.AS := fun hj => Finset.disjoint_left.mp h.disjS hj hjM
    by_cases hcan : CanAdd M st.AB st.r i
    · by_cases hkeep : p < v (Sum.inr j)
      · rw [step_of_keep M D rkB rkS v st hne rfl rfl rfl hcan hkeep]
        set st' : State B S :=
          { st with AS := insert j st.AS, MSELL := st.MSELL.erase j, r := st.r - 1,
                    log := st.log ++ [Offer.mk i j p Response.keep] }
        refine ⟨h.disjB, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_insert_left]
          exact ⟨Finset.notMem_erase j _, Finset.disjoint_of_subset_right (Finset.erase_subset j _) h.disjS⟩
        · intro o ho htr
          simp only [st', List.mem_append, List.mem_singleton] at ho
          rcases ho with ho | rfl
          · exact h.tradeBuyerMem o ho htr
          · cases htr
        · have hbase : baseVal st' = baseVal st + p := by
            unfold baseVal
            have hpay : ∑ k ∈ st'.AB, payOf st' k = ∑ k ∈ st.AB, payOf st k := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              exact payOf_append_not_trade st i k j p (by decide)
            have hps : ∑ s ∈ st'.AS, psOf st' s = p + ∑ s ∈ st.AS, psOf st s := by
              change ∑ s ∈ insert j st.AS, psOf st' s = p + ∑ s ∈ st.AS, psOf st s
              rw [Finset.sum_insert hjAS]
              have h1 : psOf st' j = p := psOf_append_eq st i j p Response.keep
              have h2 : ∑ s ∈ st.AS, psOf st' s = ∑ s ∈ st.AS, psOf st s := by
                refine Finset.sum_congr rfl (fun s hs => ?_)
                exact psOf_append_ne st i j s p Response.keep (fun heq => hjAS (heq ▸ hs))
              rw [h1, h2]
            rw [hpay, hps]
            ring
          have hmsell : ∑ s ∈ st'.MSELL, thrS D s = (∑ s ∈ st.MSELL, thrS D s) - thrS D j := by
            change ∑ s ∈ st.MSELL.erase j, thrS D s = _
            have hadd := Finset.add_sum_erase st.MSELL (thrS D) hjM
            linarith
          have hint_cur := optB_integrable M D hDi st.AB st.r
          have hint_ins := optB_integrable M D hDi (insert i st.AB) st.r
          have hint_dec := optB_integrable M D hDi st.AB (st.r - 1)
          have hthrB : thrBReal M D st.AB st.r i =
              ∫ u, optB M (fun k => u (Sum.inl k)) st.AB st.r ∂(Measure.pi D) -
              ∫ u, optB M (fun k => u (Sum.inl k)) (insert i st.AB) st.r ∂(Measure.pi D) := by
            unfold thrBReal
            exact integral_sub hint_cur hint_ins
          have hlem5 : ∫ u, optB M (fun k => u (Sum.inl k)) (insert i st.AB) st.r ∂(Measure.pi D) ≤
              ∫ u, optB M (fun k => u (Sum.inl k)) st.AB (st.r - 1) ∂(Measure.pi D) := by
            refine integral_mono_ae hint_ins hint_dec ?_
            filter_upwards [ae_nonneg_pi D hD0] with u hu
            have h5 := lemma_5 M hE (fun k => u (Sum.inl k)) hu i st.AB st.r hiAB hcan.1 hcan.2
            linarith
          have hp_eq : p = (1 / 3 : ℝ) * (thrBReal M D st.AB st.r i + thrS D j) := rfl
          have hbound := h.bound
          rw [hbase, hmsell]
          change _ + (1 / 3 : ℝ) * ∫ u, optB M (fun k => u (Sum.inl k)) st.AB (st.r - 1) ∂(Measure.pi D) + _ ≥ _
          linarith
      · by_cases htrade : p < v (Sum.inl i)
        · rw [step_of_trade M D rkB rkS v st hne rfl rfl rfl hcan hkeep htrade]
          set st' : State B S :=
            { st with AB := insert i st.AB, MBUY := st.MBUY.erase i, MSELL := st.MSELL.erase j,
                      log := st.log ++ [Offer.mk i j p Response.trade] }
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [Finset.disjoint_insert_left]
            exact ⟨Finset.notMem_erase i _, Finset.disjoint_of_subset_right (Finset.erase_subset i _) h.disjB⟩
          · exact Finset.disjoint_of_subset_right (Finset.erase_subset j _) h.disjS
          · intro o ho htr
            simp only [st', List.mem_append, List.mem_singleton, Finset.mem_insert] at ho ⊢
            rcases ho with ho | rfl
            · exact Or.inr (h.tradeBuyerMem o ho htr)
            · exact Or.inl rfl
          · have hbase : baseVal st' = baseVal st + p := by
              unfold baseVal
              have hpay : ∑ k ∈ st'.AB, payOf st' k = p + ∑ k ∈ st.AB, payOf st k := by
                change ∑ k ∈ insert i st.AB, payOf st' k = p + ∑ k ∈ st.AB, payOf st k
                rw [Finset.sum_insert hiAB]
                have h1 : payOf st' i = p :=
                  payOf_append_trade_eq st i j p (fun o ho htr heq => hiAB (heq ▸ h.tradeBuyerMem o ho htr))
                have h2 : ∑ k ∈ st.AB, payOf st' k = ∑ k ∈ st.AB, payOf st k := by
                  refine Finset.sum_congr rfl (fun k hk => ?_)
                  exact payOf_append_trade_ne st i k j p (fun heq => hiAB (heq ▸ hk))
                rw [h1, h2]
              have hps : ∑ s ∈ st'.AS, psOf st' s = ∑ s ∈ st.AS, psOf st s := by
                refine Finset.sum_congr rfl (fun s hs => ?_)
                exact psOf_append_ne st i j s p Response.trade (fun heq => hjAS (heq ▸ hs))
              rw [hpay, hps]
              ring
            have hmsell : ∑ s ∈ st'.MSELL, thrS D s = (∑ s ∈ st.MSELL, thrS D s) - thrS D j := by
              change ∑ s ∈ st.MSELL.erase j, thrS D s = _
              have hadd := Finset.add_sum_erase st.MSELL (thrS D) hjM
              linarith
            have hint_cur := optB_integrable M D hDi st.AB st.r
            have hint_ins := optB_integrable M D hDi (insert i st.AB) st.r
            have hthrB : thrBReal M D st.AB st.r i =
                ∫ u, optB M (fun k => u (Sum.inl k)) st.AB st.r ∂(Measure.pi D) -
                ∫ u, optB M (fun k => u (Sum.inl k)) (insert i st.AB) st.r ∂(Measure.pi D) := by
              unfold thrBReal
              exact integral_sub hint_cur hint_ins
            have hp_eq : p = (1 / 3 : ℝ) * (thrBReal M D st.AB st.r i + thrS D j) := rfl
            have hbound := h.bound
            rw [hbase, hmsell]
            change _ + (1 / 3 : ℝ) * ∫ u, optB M (fun k => u (Sum.inl k)) (insert i st.AB) st.r ∂(Measure.pi D) + _ ≥ _
            linarith
        · rw [step_of_decline M D rkB rkS v st hne rfl rfl rfl hcan hkeep htrade]
          set st' : State B S :=
            { st with MBUY := st.MBUY.erase i, log := st.log ++ [Offer.mk i j p Response.decline] }
          refine ⟨Finset.disjoint_of_subset_right (Finset.erase_subset i _) h.disjB, h.disjS, ?_, ?_⟩
          · intro o ho htr
            simp only [st', List.mem_append, List.mem_singleton] at ho
            rcases ho with ho | rfl
            · exact h.tradeBuyerMem o ho htr
            · cases htr
          · have hbase : baseVal st' = baseVal st := by
              unfold baseVal
              have hpay : ∑ k ∈ st'.AB, payOf st' k = ∑ k ∈ st.AB, payOf st k :=
                Finset.sum_congr rfl (fun k _ => payOf_append_not_trade st i k j p (by decide))
              have hps : ∑ s ∈ st'.AS, psOf st' s = ∑ s ∈ st.AS, psOf st s :=
                Finset.sum_congr rfl (fun s hs =>
                  psOf_append_ne st i j s p Response.decline (fun heq => hjAS (heq ▸ hs)))
              rw [hpay, hps]
            rw [hbase]
            exact h.bound
    · rw [step_of_not_canAdd M D rkB rkS v st hne rfl hcan]
      refine ⟨Finset.disjoint_of_subset_right (Finset.erase_subset i _) h.disjB,
        h.disjS, h.tradeBuyerMem, h.bound⟩
  · rw [step_of_not_nonempty M D rkB rkS v st hne]
    exact h

lemma baseInv_run1 {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (hE : M.E = Set.univ)
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) (hDi : ∀ a, Integrable id (D a))
    (rkB : B → ℕ) (rkS : S → ℕ) (v : B ⊕ S → ℝ) :
    BaseInv M D (run1 M D rkB rkS v) := by
  have hiter : ∀ n : ℕ, BaseInv M D ((step M D rkB rkS v)^[n] (State.init B S)) := by
    intro n
    induction n with
    | zero => exact baseInv_init M D
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact baseInv_step M hE D hD0 hDi rkB rkS v _ ih
  exact hiter (Fintype.card B + Fintype.card S)

end TwoSidedPI_Lemma4Base

open TwoSidedPI_Lemma4Base

theorem solution {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (hE : M.E = Set.univ)
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) (hDi : ∀ a, Integrable id (D a))
    (rkB : B → ℕ) (hrkB : Function.Injective rkB) (rkS : S → ℕ) (hrkS : Function.Injective rkS) :
    ∫ v, (∑ i ∈ (run1 M D rkB rkS v).AB, (mech1 M D rkB rkS v).pay i +
        ∑ j ∈ (run1 M D rkB rkS v).AS, PS M D rkB rkS v j) ∂(Measure.pi D) ≥
      (1 / 3 : ℝ) * ∫ v, optB M (fun k => v (Sum.inl k)) ∅ (Fintype.card S) ∂(Measure.pi D)
      - (1 / 3 : ℝ) * ∫ w, optB M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB
          (run1 M D rkB rkS w.1).r ∂((Measure.pi D).prod (Measure.pi D))
      + (1 / 3 : ℝ) * ∫ w, ∑ j ∈ Finset.univ \ (run1 M D rkB rkS w.1).MSELL, w.2 (Sum.inr j)
          ∂((Measure.pi D).prod (Measure.pi D)) := by
  have hfm : IsFiniteMeasurable (run1 M D rkB rkS) := isFiniteMeasurable_run1 M D rkB rkS
  have hLHS_eq : (fun v => ∑ i ∈ (run1 M D rkB rkS v).AB, (mech1 M D rkB rkS v).pay i +
      ∑ j ∈ (run1 M D rkB rkS v).AS, PS M D rkB rkS v j) =
      fun v => baseVal (run1 M D rkB rkS v) := by
    funext v; rfl
  rw [hLHS_eq]
  have hint_lhs : Integrable (fun v => baseVal (run1 M D rkB rkS v)) (Measure.pi D) :=
    integrable_comp_finiteMeasurable hfm baseVal
  set c0 : ℝ := (1 / 3 : ℝ) * ∫ v, optB M (fun k => v (Sum.inl k)) ∅ (Fintype.card S) ∂(Measure.pi D)
  set f1 : State B S → ℝ := fun st =>
    ∫ u, optB M (fun k => u (Sum.inl k)) st.AB st.r ∂(Measure.pi D)
  set f2 : State B S → ℝ := fun st =>
    ∑ j ∈ Finset.univ \ st.MSELL, thrS D j
  have hint_rhs : Integrable
      (fun v => c0 - (1 / 3 : ℝ) * f1 (run1 M D rkB rkS v) + (1 / 3 : ℝ) * f2 (run1 M D rkB rkS v))
      (Measure.pi D) :=
    ((integrable_const c0).sub ((integrable_comp_finiteMeasurable hfm f1).const_mul _)).add
      ((integrable_comp_finiteMeasurable hfm f2).const_mul _)
  have hpt : ∀ v, c0 - (1 / 3 : ℝ) * f1 (run1 M D rkB rkS v) + (1 / 3 : ℝ) * f2 (run1 M D rkB rkS v) ≤
      baseVal (run1 M D rkB rkS v) := by
    intro v
    have hb := (baseInv_run1 M hE D hD0 hDi rkB rkS v).bound
    have hsplit : ∑ j : S, thrS D j =
        (∑ j ∈ Finset.univ \ (run1 M D rkB rkS v).MSELL, thrS D j) +
        (∑ j ∈ (run1 M D rkB rkS v).MSELL, thrS D j) := by
      rw [Finset.sum_sdiff (Finset.subset_univ _)]
    dsimp only [c0, f1, f2]
    linarith
  have hmono : ∫ v, (c0 - (1 / 3 : ℝ) * f1 (run1 M D rkB rkS v) +
        (1 / 3 : ℝ) * f2 (run1 M D rkB rkS v)) ∂(Measure.pi D) ≤
      ∫ v, baseVal (run1 M D rkB rkS v) ∂(Measure.pi D) :=
    integral_mono hint_rhs hint_lhs hpt
  have hint_f1 : Integrable (fun v => f1 (run1 M D rkB rkS v)) (Measure.pi D) :=
    integrable_comp_finiteMeasurable hfm f1
  have hint_f2 : Integrable (fun v => f2 (run1 M D rkB rkS v)) (Measure.pi D) :=
    integrable_comp_finiteMeasurable hfm f2
  have hint_sub : Integrable (fun v => c0 - (1 / 3 : ℝ) * f1 (run1 M D rkB rkS v)) (Measure.pi D) :=
    (integrable_const c0).sub (hint_f1.const_mul (1 / 3 : ℝ))
  have hrhs_expand : ∫ v, (c0 - (1 / 3 : ℝ) * f1 (run1 M D rkB rkS v) +
        (1 / 3 : ℝ) * f2 (run1 M D rkB rkS v)) ∂(Measure.pi D) =
      c0 - (1 / 3 : ℝ) * ∫ v, f1 (run1 M D rkB rkS v) ∂(Measure.pi D) +
      (1 / 3 : ℝ) * ∫ v, f2 (run1 M D rkB rkS v) ∂(Measure.pi D) := by
    rw [integral_add hint_sub (hint_f2.const_mul (1 / 3 : ℝ)),
      integral_sub (integrable_const c0) (hint_f1.const_mul (1 / 3 : ℝ)),
      integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul]
  have hfub1 : ∫ w, optB M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB
        (run1 M D rkB rkS w.1).r ∂((Measure.pi D).prod (Measure.pi D)) =
      ∫ v, f1 (run1 M D rkB rkS v) ∂(Measure.pi D) := by
    have hint_prod1 : Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
        optB M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB
          (run1 M D rkB rkS w.1).r) ((Measure.pi D).prod (Measure.pi D)) :=
      integrable_prod_finiteMeasurable hfm
        (fun st (u : B ⊕ S → ℝ) => optB M (fun k => u (Sum.inl k)) st.AB st.r)
        (fun st => optB_integrable M D hDi st.AB st.r)
    dsimp only [f1]
    exact integral_prod _ hint_prod1
  have hfub2 : ∫ w, ∑ j ∈ Finset.univ \ (run1 M D rkB rkS w.1).MSELL, w.2 (Sum.inr j)
        ∂((Measure.pi D).prod (Measure.pi D)) =
      ∫ v, f2 (run1 M D rkB rkS v) ∂(Measure.pi D) := by
    have hint_prod2 : Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
        ∑ j ∈ Finset.univ \ (run1 M D rkB rkS w.1).MSELL, w.2 (Sum.inr j))
        ((Measure.pi D).prod (Measure.pi D)) :=
      integrable_prod_finiteMeasurable hfm
        (fun st (u : B ⊕ S → ℝ) => ∑ j ∈ Finset.univ \ st.MSELL, u (Sum.inr j))
        (fun st => integrable_finsetSum _ (fun j _ => coord_integrable D hDi (Sum.inr j)))
    rw [integral_prod _ hint_prod2]
    dsimp only [f2]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
    dsimp only
    rw [integral_finsetSum _ (fun j _ => coord_integrable D hDi (Sum.inr j))]
    refine Finset.sum_congr rfl (fun j _ => integral_coord_eq_thrS D j)
  rw [hfub1, hfub2]
  linarith [hmono, hrhs_expand]
