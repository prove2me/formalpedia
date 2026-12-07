-- Prove2me | solution 1 for TwoSidedPI.lemma_4_ineq_4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T20:49:48.189882+00:00
-- url     : https://prove2.me/submissions/bc818258-0ff1-49d4-b196-7097f3aa511f

import Mathlib
import Definitions.hex_66.hex_71.Def_TwoSidedPI_OptB
import Definitions.hex_52.hex_98.Def_TwoSidedPI_Prices
import Definitions.hex_ce.hex_af.Def_TwoSidedPI_Outcome
import Definitions.hex_95.hex_6a.Def_TwoSidedPI_Algorithm1

open MeasureTheory TwoSidedPI

namespace TwoSidedPI_Lemma4Ineq4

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

lemma pickBuyer_max {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ)
    (AB : Finset B) (r : ℕ) (T : Finset B) (h : T.Nonempty) {i' : B} (hi' : i' ∈ T) :
    toLex (thrB M D AB r i', rkB i') ≤
      toLex (thrB M D AB r (pickBuyer M D rkB AB r T h), rkB (pickBuyer M D rkB AB r T h)) :=
  (Classical.choose_spec (T.exists_max_image (fun i => toLex (thrB M D AB r i, rkB i)) h)).2 i' hi'

lemma thrB_le_pickBuyer {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ)
    (AB : Finset B) (r : ℕ) (T : Finset B) (h : T.Nonempty) {i' : B} (hi' : i' ∈ T) :
    thrB M D AB r i' ≤ thrB M D AB r (pickBuyer M D rkB AB r T h) := by
  have hlex := pickBuyer_max M D rkB AB r T h hi'
  rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-! ### Measure-theoretic helpers and coordinate-swap invariance -/

lemma coord_integrable {B S : Type*} [Fintype B] [Fintype S]
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hDi : ∀ a, Integrable id (D a)) (a : B ⊕ S) :
    Integrable (fun v : B ⊕ S → ℝ => v a) (Measure.pi D) :=
  (measurePreserving_eval D a).integrable_comp_of_integrable (hDi a)

lemma thrS_nonneg {B S : Type*} (D : B ⊕ S → Measure ℝ)
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) (j : S) :
    0 ≤ thrS D j := by
  unfold thrS
  refine integral_nonneg_of_ae ?_
  change ∀ᵐ x ∂(D (Sum.inr j)), 0 ≤ x
  rw [ae_iff]
  convert hD0 (Sum.inr j) using 2
  ext x; simp

lemma optB_nonneg {B : Type*} [Fintype B] [DecidableEq B]
    (M : Matroid B) (u : B → ℝ) (AB : Finset B) (r : ℕ) :
    0 ≤ optB M u AB r := by
  unfold optB
  classical
  set F := Finset.univ.filter
    (fun B' : Finset B => Disjoint B' AB ∧ M.Indep ↑(B' ∪ AB) ∧ (B' ∪ AB).card ≤ r)
  by_cases hF : F.Nonempty
  · rw [dif_pos hF]
    rcases hF with ⟨B0, hB0⟩
    have hB0' := (Finset.mem_filter.mp hB0).2
    have hmem0 : (∅ : Finset B) ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_left _, ?_, ?_⟩
      · simpa using hB0'.2.1.subset (Finset.coe_subset.mpr Finset.subset_union_right)
      · simpa using le_trans (Finset.card_le_card Finset.subset_union_right) hB0'.2.2
    have hle := Finset.le_sup' (fun B' => ∑ i ∈ B', u i) hmem0
    simpa only [Finset.sum_empty] using hle
  · rw [dif_neg hF]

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

def swapCoord {α : Type*} [DecidableEq α] (a₀ : α) (w : (α → ℝ) × (α → ℝ)) :
    (α → ℝ) × (α → ℝ) :=
  (Function.update w.1 a₀ (w.2 a₀), Function.update w.2 a₀ (w.1 a₀))

lemma measurePreserving_swapCoord {α : Type*} [Fintype α] [DecidableEq α]
    (D : α → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)] (a₀ : α) :
    MeasurePreserving (swapCoord a₀)
      ((Measure.pi D).prod (Measure.pi D)) ((Measure.pi D).prod (Measure.pi D)) := by
  let D2 : α ⊕ α → Measure ℝ := Sum.elim D D
  have : ∀ x, IsProbabilityMeasure (D2 x) := fun x => by
    cases x <;> dsimp [D2] <;> infer_instance
  let e : (α ⊕ α → ℝ) ≃ᵐ (α → ℝ) × (α → ℝ) :=
    { toFun := fun f => (fun a => f (Sum.inl a), fun a => f (Sum.inr a))
      invFun := fun p => Sum.elim p.1 p.2
      left_inv := fun f => by ext x; cases x <;> rfl
      right_inv := fun p => by cases p; rfl
      measurable_toFun := Measurable.prodMk
        (measurable_pi_lambda _ (fun a => measurable_pi_apply (Sum.inl a)))
        (measurable_pi_lambda _ (fun a => measurable_pi_apply (Sum.inr a)))
      measurable_invFun := measurable_pi_lambda _ (fun x => by
        cases x with
        | inl a => exact (measurable_pi_apply a).comp measurable_fst
        | inr a => exact (measurable_pi_apply a).comp measurable_snd) }
  have hmp_symm : MeasurePreserving e.symm ((Measure.pi D).prod (Measure.pi D)) (Measure.pi D2) := by
    refine ⟨e.symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq (fun s hs => ?_)
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e.symm ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi (fun a => s (Sum.inl a))) ×ˢ (Set.univ.pi (fun a => s (Sum.inr a))) := by
      ext ⟨f, g⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod]
      constructor
      · intro h
        exact ⟨fun a => h (Sum.inl a), fun a => h (Sum.inr a)⟩
      · rintro ⟨h1, h2⟩ x
        cases x with
        | inl a => exact h1 a
        | inr a => exact h2 a
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type]
    rfl
  have hmp_e : MeasurePreserving e (Measure.pi D2) ((Measure.pi D).prod (Measure.pi D)) := by
    refine ⟨e.measurable, ?_⟩
    rw [← hmp_symm.map_eq, Measure.map_map e.measurable e.symm.measurable]
    have hid : (e ∘ e.symm) = id := by ext p <;> simp
    rw [hid, Measure.map_id]
  let σ : Equiv.Perm (α ⊕ α) := Equiv.swap (Sum.inl a₀) (Sum.inr a₀)
  have hD2_σ : ∀ x, D2 (σ x) = D2 x := by
    intro x
    by_cases h1 : x = Sum.inl a₀
    · subst h1; simp [σ, D2]
    · by_cases h2 : x = Sum.inr a₀
      · subst h2; simp [σ, D2]
      · simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hmp_σ : MeasurePreserving (fun f : α ⊕ α → ℝ => f ∘ σ) (Measure.pi D2) (Measure.pi D2) := by
    have hmeas : Measurable (fun f : α ⊕ α → ℝ => f ∘ σ) :=
      measurable_pi_lambda _ (fun x => measurable_pi_apply (σ x))
    refine ⟨hmeas, ?_⟩
    symm
    refine Measure.pi_eq (fun s hs => ?_)
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    have hpre : (fun f : α ⊕ α → ℝ => f ∘ σ) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun y => s (σ.symm y)) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Function.comp_apply]
      constructor
      · intro h y; simpa using h (σ.symm y)
      · intro h x; simpa using h (σ x)
    rw [hpre, Measure.pi_pi]
    calc ∏ x : α ⊕ α, D2 x (s (σ.symm x))
        = ∏ x : α ⊕ α, D2 (σ.symm x) (s (σ.symm x)) := by
            refine Finset.prod_congr rfl (fun x _ => ?_)
            have hinv : σ (σ.symm x) = x := σ.apply_symm_apply x
            rw [← hD2_σ (σ.symm x), hinv]
      _ = ∏ y : α ⊕ α, D2 y (s y) := Equiv.prod_comp σ.symm (fun y => D2 y (s y))
  have hcomp : swapCoord a₀ = e ∘ (fun f => f ∘ σ) ∘ e.symm := by
    ext ⟨f, g⟩ a
    · change Function.update f a₀ (g a₀) a = Sum.elim f g (σ (Sum.inl a))
      by_cases ha : a = a₀
      · subst ha; simp [σ]
      · have hne1 : (Sum.inl a : α ⊕ α) ≠ Sum.inl a₀ := fun h => ha (Sum.inl.inj h)
        have hne2 : (Sum.inl a : α ⊕ α) ≠ Sum.inr a₀ := by simp
        simp [ha, σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · change Function.update g a₀ (f a₀) a = Sum.elim f g (σ (Sum.inr a))
      by_cases ha : a = a₀
      · subst ha; simp [σ]
      · have hne1 : (Sum.inr a : α ⊕ α) ≠ Sum.inl a₀ := by simp
        have hne2 : (Sum.inr a : α ⊕ α) ≠ Sum.inr a₀ := fun h => ha (Sum.inr.inj h)
        simp [ha, σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  rw [hcomp]
  exact hmp_e.comp (hmp_σ.comp hmp_symm)

/-! ### Finite-range measurability of `run1` -/

def IsFiniteMeasurable {α β : Type*} [MeasurableSpace α] (g : α → β) : Prop :=
  ∃ T : Finset β, (∀ x, g x ∈ T) ∧ (∀ y ∈ T, MeasurableSet {x | g x = y})

lemma isFiniteMeasurable_const {α β : Type*} [MeasurableSpace α] (c : β) :
    IsFiniteMeasurable (fun _ : α => c) := by
  refine ⟨{c}, fun _ => Finset.mem_singleton_self c, fun y hy => ?_⟩
  rw [Finset.mem_singleton.mp hy]; simp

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
      · dsimp only; rw [hstep v]; split_ifs <;> simp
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
  · intro v; exact Finset.mem_biUnion.mpr ⟨g v, hmem v, hUmem (g v) v⟩
  · intro y _
    have hfiber : {v : B ⊕ S → ℝ | step M D rkB rkS v (g v) = y} =
        ⋃ st ∈ T, ({v | g v = st} ∩ {v | step M D rkB rkS v st = y}) := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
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
      rw [hempty, Set.inter_empty]; exact MeasurableSet.empty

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
      rw [heq]; exact isFiniteMeasurable_step_comp M D rkB rkS ih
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
    · intro y _ hyx; exact Set.indicator_of_notMem (by simp [Ne.symm hyx]) _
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
    · intro y _ hyx; rw [Set.indicator_of_notMem (by simp [Ne.symm hyx]), zero_mul]
    · intro hx; exact absurd (hmem w.1) hx
  rw [heq]
  refine integrable_finsetSum T (fun y hy => ?_)
  exact ((integrable_const (1 : ℝ)).indicator (hmeas y hy)).mul_prod (hF y)

/-! ### Seller invariants: `PS ≤ firstPrice`, uniqueness of offered seller in `MSELL`, independence from `v_j` -/

def psOf {B S : Type*} [DecidableEq S] (st : State B S) (j : S) : ℝ :=
  (((st.log.filter (fun o => decide (o.seller = j))).getLast?).map Offer.price).getD 0

def firstPriceOf {B S : Type*} [DecidableEq S] (st : State B S) (j : S) : ℝ :=
  ((st.log.find? (fun o => decide (o.seller = j))).map Offer.price).getD 0

structure SellerInv {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (st : State B S) : Prop where
  activeOffer : ∀ s ∈ st.MSELL, ∀ o ∈ st.log, o.seller = s →
    (∀ hne : st.MSELL.Nonempty, s = pickSeller D rkS st.MSELL hne) ∧
    CanAdd M st.AB st.r o.buyer ∧
    o.price = priceReal M D st.AB st.r o.buyer s ∧
    (∀ k ∈ st.MBUY, thrB M D st.AB st.r k ≤ thrB M D st.AB st.r o.buyer)
  psLeFirst : ∀ j : S, psOf st j ≤ firstPriceOf st j

lemma sellerInv_init {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ) :
    SellerInv M D rkB rkS (State.init B S) where
  activeOffer := by intro s _ o ho; simp [State.init] at ho
  psLeFirst := by intro j; simp [psOf, firstPriceOf, State.init]

lemma find?_append_of_some {α : Type*} {l l' : List α} {p : α → Bool} {a : α}
    (h : l.find? p = some a) : (l ++ l').find? p = some a := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.find?_cons] at h
    simp only [List.cons_append, List.find?_cons]
    cases hpx : p x
    · rw [hpx] at h; exact ih h
    · rw [hpx] at h; exact h

lemma find?_append_of_none {α : Type*} {l l' : List α} {p : α → Bool}
    (h : l.find? p = none) : (l ++ l').find? p = l'.find? p := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.find?_cons] at h
    simp only [List.cons_append, List.find?_cons]
    cases hpx : p x
    · rw [hpx] at h; exact ih h
    · rw [hpx] at h; simp at h

lemma psOf_append_ne {B S : Type*} [DecidableEq S] (st : State B S)
    (i : B) (j s : S) (p : ℝ) (resp : Response) (hne : j ≠ s) :
    psOf { st with log := st.log ++ [Offer.mk i j p resp] } s = psOf st s := by
  simp [psOf, hne]

lemma psOf_append_eq {B S : Type*} [DecidableEq S] (st : State B S)
    (i : B) (j : S) (p : ℝ) (resp : Response) :
    psOf { st with log := st.log ++ [Offer.mk i j p resp] } j = p := by
  simp [psOf]

lemma firstPriceOf_append_ne {B S : Type*} [DecidableEq S] (st : State B S)
    (i : B) (j s : S) (p : ℝ) (resp : Response) (hne : j ≠ s) :
    firstPriceOf { st with log := st.log ++ [Offer.mk i j p resp] } s = firstPriceOf st s := by
  unfold firstPriceOf
  cases hfind : st.log.find? (fun o => decide (o.seller = s)) with
  | none =>
    rw [find?_append_of_none hfind]
    simp [hne]
  | some o =>
    rw [find?_append_of_some hfind]

lemma psLeFirst_append {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (st : State B S) (h : SellerInv M D rkB rkS st)
    (hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty)
    {j : S} {i : B} {p : ℝ} (resp : Response)
    (hj : j = pickSeller D rkS st.MSELL hne.2)
    (hi : i = pickBuyer M D rkB st.AB st.r st.MBUY hne.1)
    (hp : p = priceReal M D st.AB st.r i j)
    (hcan : CanAdd M st.AB st.r i) (s : S) :
    psOf { st with log := st.log ++ [Offer.mk i j p resp] } s ≤
      firstPriceOf { st with log := st.log ++ [Offer.mk i j p resp] } s := by
  by_cases hsj : s = j
  · subst hsj
    rw [psOf_append_eq]
    unfold firstPriceOf
    cases hfind : st.log.find? (fun o => decide (o.seller = s)) with
    | none =>
      rw [find?_append_of_none hfind]
      simp
    | some o₀ =>
      rw [find?_append_of_some hfind]
      simp only [Option.map_some, Option.getD_some]
      have ho₀_mem : o₀ ∈ st.log := List.mem_of_find?_eq_some hfind
      have ho₀_sel : o₀.seller = s := by simpa using List.find?_some hfind
      have hsM : s ∈ st.MSELL := hj ▸ pickSeller_mem D rkS st.MSELL hne.2
      have hiM : i ∈ st.MBUY := hi ▸ pickBuyer_mem M D rkB st.AB st.r st.MBUY hne.1
      have ⟨_, hcan0, hp0, hthr⟩ := h.activeOffer s hsM o₀ ho₀_mem ho₀_sel
      have htle : thrB M D st.AB st.r i ≤ thrB M D st.AB st.r o₀.buyer := hthr i hiM
      unfold thrB at htle
      classical
      rw [if_pos hcan, if_pos hcan0, WithTop.coe_le_coe] at htle
      rw [hp, hp0]
      unfold priceReal
      linarith
  · rw [psOf_append_ne st i j s p resp (Ne.symm hsj),
        firstPriceOf_append_ne st i j s p resp (Ne.symm hsj)]
    exact h.psLeFirst s

lemma sellerInv_step {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (v : B ⊕ S → ℝ) (st : State B S) (h : SellerInv M D rkB rkS st) :
    SellerInv M D rkB rkS (step M D rkB rkS v st) := by
  by_cases hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty
  · set j := pickSeller D rkS st.MSELL hne.2
    set i := pickBuyer M D rkB st.AB st.r st.MBUY hne.1
    set p := priceReal M D st.AB st.r i j
    by_cases hcan : CanAdd M st.AB st.r i
    · by_cases hkeep : p < v (Sum.inr j)
      · rw [step_of_keep M D rkB rkS v st hne rfl rfl rfl hcan hkeep]
        refine ⟨?_, fun s => psLeFirst_append M D rkB rkS st h hne Response.keep rfl rfl rfl hcan s⟩
        intro s hs o ho hos
        have hs_ne : s ≠ j := (Finset.mem_erase.mp hs).1
        have hsM : s ∈ st.MSELL := (Finset.mem_erase.mp hs).2
        simp only [List.mem_append, List.mem_singleton] at ho
        rcases ho with ho | rfl
        · have heq := (h.activeOffer s hsM o ho hos).1 hne.2
          exact absurd heq hs_ne
        · exact absurd hos.symm hs_ne
      · by_cases htrade : p < v (Sum.inl i)
        · rw [step_of_trade M D rkB rkS v st hne rfl rfl rfl hcan hkeep htrade]
          refine ⟨?_, fun s => psLeFirst_append M D rkB rkS st h hne Response.trade rfl rfl rfl hcan s⟩
          intro s hs o ho hos
          have hs_ne : s ≠ j := (Finset.mem_erase.mp hs).1
          have hsM : s ∈ st.MSELL := (Finset.mem_erase.mp hs).2
          simp only [List.mem_append, List.mem_singleton] at ho
          rcases ho with ho | rfl
          · have heq := (h.activeOffer s hsM o ho hos).1 hne.2
            exact absurd heq hs_ne
          · exact absurd hos.symm hs_ne
        · rw [step_of_decline M D rkB rkS v st hne rfl rfl rfl hcan hkeep htrade]
          refine ⟨?_, fun s => psLeFirst_append M D rkB rkS st h hne Response.decline rfl rfl rfl hcan s⟩
          intro s hs o ho hos
          simp only [List.mem_append, List.mem_singleton] at ho
          rcases ho with ho | rfl
          · have ⟨h1, h2, h3, h4⟩ := h.activeOffer s hs o ho hos
            exact ⟨h1, h2, h3, fun k hk => h4 k (Finset.mem_of_mem_erase hk)⟩
          · refine ⟨fun hne' => by subst hos; rfl, hcan, by subst hos; rfl, fun k hk => ?_⟩
            exact thrB_le_pickBuyer M D rkB st.AB st.r st.MBUY hne.1 (Finset.mem_of_mem_erase hk)
    · rw [step_of_not_canAdd M D rkB rkS v st hne rfl hcan]
      refine ⟨?_, h.psLeFirst⟩
      intro s hs o ho hos
      have ⟨h1, h2, h3, h4⟩ := h.activeOffer s hs o ho hos
      exact ⟨h1, h2, h3, fun k hk => h4 k (Finset.mem_of_mem_erase hk)⟩
  · rw [step_of_not_nonempty M D rkB rkS v st hne]
    exact h

lemma sellerInv_run1 {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ) (v : B ⊕ S → ℝ) :
    SellerInv M D rkB rkS (run1 M D rkB rkS v) := by
  have hiter : ∀ n : ℕ, SellerInv M D rkB rkS ((step M D rkB rkS v)^[n] (State.init B S)) := by
    intro n
    induction n with
    | zero => exact sellerInv_init M D rkB rkS
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact sellerInv_step M D rkB rkS v _ ih
  exact hiter (Fintype.card B + Fintype.card S)

lemma firstPrice_update_seller {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (v : B ⊕ S → ℝ) (j : S) (y : ℝ) :
    firstPriceOf (run1 M D rkB rkS v) j =
      firstPriceOf (run1 M D rkB rkS (Function.update v (Sum.inr j) y)) j := by
  set v' := Function.update v (Sum.inr j) y
  have hiter : ∀ n : ℕ,
      let st1 := (step M D rkB rkS v)^[n] (State.init B S)
      let st2 := (step M D rkB rkS v')^[n] (State.init B S)
      (st1 = st2 ∧ ∀ o ∈ st1.log, o.seller ≠ j) ∨
      (∃ o1 o2, st1.log.find? (fun o => decide (o.seller = j)) = some o1 ∧
                st2.log.find? (fun o => decide (o.seller = j)) = some o2 ∧
                o1.price = o2.price) := by
    intro n
    induction n with
    | zero =>
      left
      exact ⟨rfl, by intro o ho; simp [State.init] at ho⟩
    | succ k ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      set st1 := (step M D rkB rkS v)^[k] (State.init B S)
      set st2 := (step M D rkB rkS v')^[k] (State.init B S)
      have hlog_ext : ∀ (b : B ⊕ S → ℝ) (st : State B S),
          ∃ ext : List (Offer B S), (step M D rkB rkS b st).log = st.log ++ ext := by
        intro b st
        by_cases hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty
        · set j0 := pickSeller D rkS st.MSELL hne.2
          set i0 := pickBuyer M D rkB st.AB st.r st.MBUY hne.1
          by_cases hcan : CanAdd M st.AB st.r i0
          · set p0 := priceReal M D st.AB st.r i0 j0
            by_cases hk : p0 < b (Sum.inr j0)
            · rw [step_of_keep M D rkB rkS b st hne rfl rfl rfl hcan hk]; exact ⟨_, rfl⟩
            · by_cases ht : p0 < b (Sum.inl i0)
              · rw [step_of_trade M D rkB rkS b st hne rfl rfl rfl hcan hk ht]; exact ⟨_, rfl⟩
              · rw [step_of_decline M D rkB rkS b st hne rfl rfl rfl hcan hk ht]; exact ⟨_, rfl⟩
          · rw [step_of_not_canAdd M D rkB rkS b st hne rfl hcan]; exact ⟨[], by simp⟩
        · rw [step_of_not_nonempty M D rkB rkS b st hne]; exact ⟨[], by simp⟩
      rcases ih with ⟨hst, hno⟩ | ⟨o1, o2, h1, h2, hp⟩
      · rw [← hst]
        by_cases hne : st1.MBUY.Nonempty ∧ st1.MSELL.Nonempty
        · set j0 := pickSeller D rkS st1.MSELL hne.2
          set i0 := pickBuyer M D rkB st1.AB st1.r st1.MBUY hne.1
          by_cases hcan : CanAdd M st1.AB st1.r i0
          · set p0 := priceReal M D st1.AB st1.r i0 j0
            by_cases hj0 : j0 = j
            · right
              have hnone : st1.log.find? (fun o => decide (o.seller = j)) = none := by
                rw [List.find?_eq_none]
                intro o ho; simp [hno o ho]
              have hstep_find : ∀ b : B ⊕ S → ℝ,
                  ∃ o, (step M D rkB rkS b st1).log.find? (fun o => decide (o.seller = j)) = some o ∧
                    o.price = p0 := by
                intro b
                have hj0' : pickSeller D rkS st1.MSELL hne.2 = j := hj0
                by_cases hk : p0 < b (Sum.inr j0)
                · rw [step_of_keep M D rkB rkS b st1 hne rfl rfl rfl hcan hk]
                  refine ⟨Offer.mk i0 j0 p0 Response.keep, ?_, rfl⟩
                  dsimp only; rw [find?_append_of_none hnone]
                  simp [hj0', i0, j0, p0]
                · by_cases ht : p0 < b (Sum.inl i0)
                  · rw [step_of_trade M D rkB rkS b st1 hne rfl rfl rfl hcan hk ht]
                    refine ⟨Offer.mk i0 j0 p0 Response.trade, ?_, rfl⟩
                    dsimp only; rw [find?_append_of_none hnone]
                    simp [hj0', i0, j0, p0]
                  · rw [step_of_decline M D rkB rkS b st1 hne rfl rfl rfl hcan hk ht]
                    refine ⟨Offer.mk i0 j0 p0 Response.decline, ?_, rfl⟩
                    dsimp only; rw [find?_append_of_none hnone]
                    simp [hj0', i0, j0, p0]
              rcases hstep_find v with ⟨o1, ho1, hp1⟩
              rcases hstep_find v' with ⟨o2, ho2, hp2⟩
              exact ⟨o1, o2, ho1, ho2, hp1.trans hp2.symm⟩
            · left
              have hvj : v' (Sum.inr j0) = v (Sum.inr j0) :=
                Function.update_of_ne (fun h => hj0 (Sum.inr.inj h)) y v
              have hvi : v' (Sum.inl i0) = v (Sum.inl i0) :=
                Function.update_of_ne (by simp) y v
              by_cases hk : p0 < v (Sum.inr j0)
              · have hk' : p0 < v' (Sum.inr j0) := hvj ▸ hk
                rw [step_of_keep M D rkB rkS v st1 hne rfl rfl rfl hcan hk,
                    step_of_keep M D rkB rkS v' st1 hne rfl rfl rfl hcan hk']
                refine ⟨rfl, fun o ho => ?_⟩
                simp only [List.mem_append, List.mem_singleton] at ho
                rcases ho with ho | rfl
                · exact hno o ho
                · exact hj0
              · have hk' : ¬ p0 < v' (Sum.inr j0) := hvj ▸ hk
                by_cases ht : p0 < v (Sum.inl i0)
                · have ht' : p0 < v' (Sum.inl i0) := hvi ▸ ht
                  rw [step_of_trade M D rkB rkS v st1 hne rfl rfl rfl hcan hk ht,
                      step_of_trade M D rkB rkS v' st1 hne rfl rfl rfl hcan hk' ht']
                  refine ⟨rfl, fun o ho => ?_⟩
                  simp only [List.mem_append, List.mem_singleton] at ho
                  rcases ho with ho | rfl
                  · exact hno o ho
                  · exact hj0
                · have ht' : ¬ p0 < v' (Sum.inl i0) := hvi ▸ ht
                  rw [step_of_decline M D rkB rkS v st1 hne rfl rfl rfl hcan hk ht,
                      step_of_decline M D rkB rkS v' st1 hne rfl rfl rfl hcan hk' ht']
                  refine ⟨rfl, fun o ho => ?_⟩
                  simp only [List.mem_append, List.mem_singleton] at ho
                  rcases ho with ho | rfl
                  · exact hno o ho
                  · exact hj0
          · left
            rw [step_of_not_canAdd M D rkB rkS v st1 hne rfl hcan,
                step_of_not_canAdd M D rkB rkS v' st1 hne rfl hcan]
            exact ⟨rfl, hno⟩
        · left
          rw [step_of_not_nonempty M D rkB rkS v st1 hne,
              step_of_not_nonempty M D rkB rkS v' st1 hne]
          exact ⟨rfl, hno⟩
      · right
        rcases hlog_ext v st1 with ⟨ext1, hext1⟩
        rcases hlog_ext v' st2 with ⟨ext2, hext2⟩
        exact ⟨o1, o2, by rw [hext1]; exact find?_append_of_some h1,
          by rw [hext2]; exact find?_append_of_some h2, hp⟩
  rcases hiter (Fintype.card B + Fintype.card S) with ⟨hst, _⟩ | ⟨o1, o2, h1, h2, hp⟩
  · unfold run1; rw [hst]
  · unfold firstPriceOf run1; rw [h1, h2]; simp [hp]

lemma sum_firstPrice_msell_le {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) (hDi : ∀ a, Integrable id (D a))
    (rkB : B → ℕ) (rkS : S → ℕ) (v : B ⊕ S → ℝ) :
    ∑ j ∈ (run1 M D rkB rkS v).MSELL, firstPriceOf (run1 M D rkB rkS v) j ≤
      (1 / 3 : ℝ) * ∫ u, optB M (fun k => u (Sum.inl k)) (run1 M D rkB rkS v).AB
          (run1 M D rkB rkS v).r ∂(Measure.pi D) +
      (1 / 3 : ℝ) * ∑ j ∈ (run1 M D rkB rkS v).MSELL, thrS D j := by
  set st := run1 M D rkB rkS v
  have hinv := sellerInv_run1 M D rkB rkS v
  have hopt_nn : 0 ≤ ∫ u, optB M (fun k => u (Sum.inl k)) st.AB st.r ∂(Measure.pi D) :=
    integral_nonneg (fun u => optB_nonneg M _ st.AB st.r)
  have hsum_nn : 0 ≤ ∑ j ∈ st.MSELL, thrS D j :=
    Finset.sum_nonneg (fun j _ => thrS_nonneg D hD0 j)
  by_cases hne : st.MSELL.Nonempty
  · set jstar := pickSeller D rkS st.MSELL hne
    have hjstarM : jstar ∈ st.MSELL := pickSeller_mem D rkS st.MSELL hne
    have hsum_single : ∑ j ∈ st.MSELL, firstPriceOf st j = firstPriceOf st jstar := by
      refine Finset.sum_eq_single jstar ?_ (fun h => absurd hjstarM h)
      intro j hj hne_j
      unfold firstPriceOf
      cases hfind : st.log.find? (fun o => decide (o.seller = j)) with
      | none => simp
      | some o =>
        have ho_mem := List.mem_of_find?_eq_some hfind
        have ho_sel : o.seller = j := by simpa using List.find?_some hfind
        have heq := (hinv.activeOffer j hj o ho_mem ho_sel).1 hne
        exact absurd heq hne_j
    rw [hsum_single]
    unfold firstPriceOf
    cases hfind : st.log.find? (fun o => decide (o.seller = jstar)) with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      linarith
    | some o =>
      simp only [Option.map_some, Option.getD_some]
      have ho_mem := List.mem_of_find?_eq_some hfind
      have ho_sel : o.seller = jstar := by simpa using List.find?_some hfind
      have ⟨_, _, hoprice, _⟩ := hinv.activeOffer jstar hjstarM o ho_mem ho_sel
      rw [hoprice]
      unfold priceReal
      have hthrB_le : thrBReal M D st.AB st.r o.buyer ≤
          ∫ u, optB M (fun k => u (Sum.inl k)) st.AB st.r ∂(Measure.pi D) := by
        unfold thrBReal
        have hint1 := optB_integrable M D hDi st.AB st.r
        have hint2 := optB_integrable M D hDi (insert o.buyer st.AB) st.r
        rw [integral_sub hint1 hint2]
        have hnn : 0 ≤ ∫ u, optB M (fun k => u (Sum.inl k)) (insert o.buyer st.AB) st.r ∂(Measure.pi D) :=
          integral_nonneg (fun u => optB_nonneg M _ (insert o.buyer st.AB) st.r)
        linarith
      have hthrS_le : thrS D jstar ≤ ∑ j ∈ st.MSELL, thrS D j :=
        Finset.single_le_sum (fun j _ => thrS_nonneg D hD0 j) hjstarM
      linarith
  · have hemp : st.MSELL = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hemp]
    simp only [Finset.sum_empty]
    linarith

end TwoSidedPI_Lemma4Ineq4

open TwoSidedPI_Lemma4Ineq4

theorem solution {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (hE : M.E = Set.univ)
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) (hDi : ∀ a, Integrable id (D a))
    (rkB : B → ℕ) (hrkB : Function.Injective rkB) (rkS : S → ℕ) (hrkS : Function.Injective rkS) :
    ∑ j : S, ∫ v, max (v (Sum.inr j) - PS M D rkB rkS v j) 0 ∂(Measure.pi D) ≥
      (2 / 3 : ℝ) * ∫ w, ∑ j ∈ (run1 M D rkB rkS w.1).MSELL, w.2 (Sum.inr j)
          ∂((Measure.pi D).prod (Measure.pi D))
      - (1 / 3 : ℝ) * ∫ w, optB M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB
          (run1 M D rkB rkS w.1).r ∂((Measure.pi D).prod (Measure.pi D)) := by
  have hfm : IsFiniteMeasurable (run1 M D rkB rkS) := isFiniteMeasurable_run1 M D rkB rkS
  have hstep1 : ∀ j : S,
      ∫ v, max (v (Sum.inr j) - PS M D rkB rkS v j) 0 ∂(Measure.pi D) ≥
        ∫ w, (if j ∈ (run1 M D rkB rkS w.1).MSELL then
            max (w.2 (Sum.inr j) - firstPriceOf (run1 M D rkB rkS w.1) j) 0 else 0)
          ∂((Measure.pi D).prod (Measure.pi D)) := by
    intro j
    have hint_v : Integrable (fun v => max (v (Sum.inr j) - PS M D rkB rkS v j) 0) (Measure.pi D) := by
      have hps : Integrable (fun v => PS M D rkB rkS v j) (Measure.pi D) :=
        integrable_comp_finiteMeasurable hfm (fun st => psOf st j)
      exact ((coord_integrable D hDi (Sum.inr j)).sub hps).sup (integrable_const 0)
    have hint_lhs : Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
        max (w.1 (Sum.inr j) - PS M D rkB rkS w.1 j) 0) ((Measure.pi D).prod (Measure.pi D)) :=
      hint_v.comp_fst (Measure.pi D)
    have hint_rhs0 : Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
        if j ∈ (run1 M D rkB rkS w.1).MSELL then
          max (w.2 (Sum.inr j) - firstPriceOf (run1 M D rkB rkS w.1) j) 0 else 0)
        ((Measure.pi D).prod (Measure.pi D)) := by
      refine integrable_prod_finiteMeasurable hfm
        (fun st (v' : B ⊕ S → ℝ) => if j ∈ st.MSELL then max (v' (Sum.inr j) - firstPriceOf st j) 0 else 0)
        (fun st => ?_)
      by_cases hj : j ∈ st.MSELL
      · simp only [if_pos hj]
        exact ((coord_integrable D hDi (Sum.inr j)).sub (integrable_const _)).sup (integrable_const 0)
      · simp only [if_neg hj]
        exact integrable_const 0
    have hmp := measurePreserving_swapCoord D (Sum.inr j)
    have hint_rhs_sw : Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
        if j ∈ (run1 M D rkB rkS (swapCoord (Sum.inr j) w).1).MSELL then
          max ((swapCoord (Sum.inr j) w).2 (Sum.inr j) -
            firstPriceOf (run1 M D rkB rkS (swapCoord (Sum.inr j) w).1) j) 0 else 0)
        ((Measure.pi D).prod (Measure.pi D)) :=
      hmp.integrable_comp_of_integrable hint_rhs0
    have hpt : ∀ w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ),
        (if j ∈ (run1 M D rkB rkS (swapCoord (Sum.inr j) w).1).MSELL then
          max ((swapCoord (Sum.inr j) w).2 (Sum.inr j) -
            firstPriceOf (run1 M D rkB rkS (swapCoord (Sum.inr j) w).1) j) 0 else 0) ≤
        max (w.1 (Sum.inr j) - PS M D rkB rkS w.1 j) 0 := by
      intro w
      by_cases hj : j ∈ (run1 M D rkB rkS (swapCoord (Sum.inr j) w).1).MSELL
      · rw [if_pos hj]
        have hcoord_eq : (swapCoord (Sum.inr j) w).2 (Sum.inr j) = w.1 (Sum.inr j) := by
          simp [swapCoord]
        have hfp_eq : firstPriceOf (run1 M D rkB rkS (swapCoord (Sum.inr j) w).1) j =
            firstPriceOf (run1 M D rkB rkS w.1) j := by
          dsimp only [swapCoord]
          exact (firstPrice_update_seller M D rkB rkS w.1 j (w.2 (Sum.inr j))).symm
        have hps_le : PS M D rkB rkS w.1 j ≤ firstPriceOf (run1 M D rkB rkS w.1) j :=
          (sellerInv_run1 M D rkB rkS w.1).psLeFirst j
        rw [hcoord_eq, hfp_eq]
        exact max_le_max_right 0 (by linarith)
      · rw [if_neg hj]
        exact le_max_right _ _
    have hmono := integral_mono hint_rhs_sw hint_lhs hpt
    have hlhs_eq : ∫ w, max (w.1 (Sum.inr j) - PS M D rkB rkS w.1 j) 0
          ∂((Measure.pi D).prod (Measure.pi D)) =
        ∫ v, max (v (Sum.inr j) - PS M D rkB rkS v j) 0 ∂(Measure.pi D) := by
      rw [integral_prod _ hint_lhs]
      simp [integral_const, probReal_univ]
    have hrhs_eq : ∫ w, (if j ∈ (run1 M D rkB rkS (swapCoord (Sum.inr j) w).1).MSELL then
          max ((swapCoord (Sum.inr j) w).2 (Sum.inr j) -
            firstPriceOf (run1 M D rkB rkS (swapCoord (Sum.inr j) w).1) j) 0 else 0)
          ∂((Measure.pi D).prod (Measure.pi D)) =
        ∫ w, (if j ∈ (run1 M D rkB rkS w.1).MSELL then
          max (w.2 (Sum.inr j) - firstPriceOf (run1 M D rkB rkS w.1) j) 0 else 0)
          ∂((Measure.pi D).prod (Measure.pi D)) := by
      have hmap := hmp.map_eq
      have haesm : AEStronglyMeasurable
          (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
            if j ∈ (run1 M D rkB rkS w.1).MSELL then
              max (w.2 (Sum.inr j) - firstPriceOf (run1 M D rkB rkS w.1) j) 0 else 0)
          (((Measure.pi D).prod (Measure.pi D)).map (swapCoord (Sum.inr j))) := by
        rw [hmap]; exact hint_rhs0.aestronglyMeasurable
      have him := integral_map hmp.measurable.aemeasurable haesm
      rw [hmap] at him
      exact him.symm
    linarith [hmono, hlhs_eq, hrhs_eq]
  have hsum1 : ∑ j : S, ∫ v, max (v (Sum.inr j) - PS M D rkB rkS v j) 0 ∂(Measure.pi D) ≥
      ∑ j : S, ∫ w, (if j ∈ (run1 M D rkB rkS w.1).MSELL then
          max (w.2 (Sum.inr j) - firstPriceOf (run1 M D rkB rkS w.1) j) 0 else 0)
        ∂((Measure.pi D).prod (Measure.pi D)) :=
    Finset.sum_le_sum (fun j _ => hstep1 j)
  have hint_term : ∀ j : S, Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
      if j ∈ (run1 M D rkB rkS w.1).MSELL then
        max (w.2 (Sum.inr j) - firstPriceOf (run1 M D rkB rkS w.1) j) 0 else 0)
      ((Measure.pi D).prod (Measure.pi D)) := by
    intro j
    refine integrable_prod_finiteMeasurable hfm
      (fun st (v' : B ⊕ S → ℝ) => if j ∈ st.MSELL then max (v' (Sum.inr j) - firstPriceOf st j) 0 else 0)
      (fun st => ?_)
    by_cases hj : j ∈ st.MSELL
    · simp only [if_pos hj]
      exact ((coord_integrable D hDi (Sum.inr j)).sub (integrable_const _)).sup (integrable_const 0)
    · simp only [if_neg hj]
      exact integrable_const 0
  rw [← integral_finsetSum Finset.univ (fun j _ => hint_term j)] at hsum1
  have hint_msell : Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
      ∑ j ∈ (run1 M D rkB rkS w.1).MSELL, w.2 (Sum.inr j)) ((Measure.pi D).prod (Measure.pi D)) :=
    integrable_prod_finiteMeasurable hfm
      (fun st (v' : B ⊕ S → ℝ) => ∑ j ∈ st.MSELL, v' (Sum.inr j))
      (fun st => integrable_finsetSum _ (fun j _ => coord_integrable D hDi (Sum.inr j)))
  have hint_fp_v : Integrable (fun v => ∑ j ∈ (run1 M D rkB rkS v).MSELL,
      firstPriceOf (run1 M D rkB rkS v) j) (Measure.pi D) :=
    integrable_comp_finiteMeasurable hfm (fun st => ∑ j ∈ st.MSELL, firstPriceOf st j)
  have hint_fp : Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
      ∑ j ∈ (run1 M D rkB rkS w.1).MSELL, firstPriceOf (run1 M D rkB rkS w.1) j)
      ((Measure.pi D).prod (Measure.pi D)) :=
    hint_fp_v.comp_fst (Measure.pi D)
  have hstep2 : ∫ w, (∑ j ∈ (run1 M D rkB rkS w.1).MSELL, w.2 (Sum.inr j) -
        ∑ j ∈ (run1 M D rkB rkS w.1).MSELL, firstPriceOf (run1 M D rkB rkS w.1) j)
        ∂((Measure.pi D).prod (Measure.pi D)) ≤
      ∫ w, ∑ j : S, (if j ∈ (run1 M D rkB rkS w.1).MSELL then
          max (w.2 (Sum.inr j) - firstPriceOf (run1 M D rkB rkS w.1) j) 0 else 0)
        ∂((Measure.pi D).prod (Measure.pi D)) := by
    refine integral_mono (hint_msell.sub hint_fp)
      (integrable_finsetSum Finset.univ (fun j _ => hint_term j)) (fun w => ?_)
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun j : S => j ∈ (run1 M D rkB rkS w.1).MSELL) =
        (run1 M D rkB rkS w.1).MSELL := by
      ext j; simp
    rw [hfilt, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun j _ => le_max_left _ _)
  rw [integral_sub hint_msell hint_fp] at hstep2
  have hfp_eq : ∫ w, ∑ j ∈ (run1 M D rkB rkS w.1).MSELL, firstPriceOf (run1 M D rkB rkS w.1) j
        ∂((Measure.pi D).prod (Measure.pi D)) =
      ∫ v, ∑ j ∈ (run1 M D rkB rkS v).MSELL, firstPriceOf (run1 M D rkB rkS v) j ∂(Measure.pi D) := by
    rw [integral_prod _ hint_fp]
    simp [integral_const, probReal_univ]
  have hint_optB_v : Integrable (fun v =>
      ∫ u, optB M (fun k => u (Sum.inl k)) (run1 M D rkB rkS v).AB
        (run1 M D rkB rkS v).r ∂(Measure.pi D)) (Measure.pi D) :=
    integrable_comp_finiteMeasurable hfm
      (fun st => ∫ u, optB M (fun k => u (Sum.inl k)) st.AB st.r ∂(Measure.pi D))
  have hint_thr_v : Integrable (fun v =>
      ∑ j ∈ (run1 M D rkB rkS v).MSELL, thrS D j) (Measure.pi D) :=
    integrable_comp_finiteMeasurable hfm (fun st => ∑ j ∈ st.MSELL, thrS D j)
  have hstep3 : ∫ v, ∑ j ∈ (run1 M D rkB rkS v).MSELL, firstPriceOf (run1 M D rkB rkS v) j ∂(Measure.pi D) ≤
      (1 / 3 : ℝ) * ∫ v, (∫ u, optB M (fun k => u (Sum.inl k)) (run1 M D rkB rkS v).AB
          (run1 M D rkB rkS v).r ∂(Measure.pi D)) ∂(Measure.pi D) +
      (1 / 3 : ℝ) * ∫ v, ∑ j ∈ (run1 M D rkB rkS v).MSELL, thrS D j ∂(Measure.pi D) := by
    have hint_rhs_v : Integrable (fun v =>
        (1 / 3 : ℝ) * (∫ u, optB M (fun k => u (Sum.inl k)) (run1 M D rkB rkS v).AB
          (run1 M D rkB rkS v).r ∂(Measure.pi D)) +
        (1 / 3 : ℝ) * ∑ j ∈ (run1 M D rkB rkS v).MSELL, thrS D j) (Measure.pi D) :=
      (hint_optB_v.const_mul (1 / 3 : ℝ)).add (hint_thr_v.const_mul (1 / 3 : ℝ))
    have hle := integral_mono hint_fp_v hint_rhs_v (fun v => sum_firstPrice_msell_le M D hD0 hDi rkB rkS v)
    rw [integral_add (hint_optB_v.const_mul (1 / 3 : ℝ)) (hint_thr_v.const_mul (1 / 3 : ℝ)),
        integral_const_mul, integral_const_mul] at hle
    exact hle
  have hfub1 : ∫ w, optB M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB
        (run1 M D rkB rkS w.1).r ∂((Measure.pi D).prod (Measure.pi D)) =
      ∫ v, (∫ u, optB M (fun k => u (Sum.inl k)) (run1 M D rkB rkS v).AB
        (run1 M D rkB rkS v).r ∂(Measure.pi D)) ∂(Measure.pi D) := by
    have hint_prod : Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
        optB M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB
          (run1 M D rkB rkS w.1).r) ((Measure.pi D).prod (Measure.pi D)) :=
      integrable_prod_finiteMeasurable hfm
        (fun st (u : B ⊕ S → ℝ) => optB M (fun k => u (Sum.inl k)) st.AB st.r)
        (fun st => optB_integrable M D hDi st.AB st.r)
    exact integral_prod _ hint_prod
  have hfub2 : ∫ w, ∑ j ∈ (run1 M D rkB rkS w.1).MSELL, w.2 (Sum.inr j)
        ∂((Measure.pi D).prod (Measure.pi D)) =
      ∫ v, ∑ j ∈ (run1 M D rkB rkS v).MSELL, thrS D j ∂(Measure.pi D) := by
    rw [integral_prod _ hint_msell]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
    dsimp only
    rw [integral_finsetSum _ (fun j _ => coord_integrable D hDi (Sum.inr j))]
    refine Finset.sum_congr rfl (fun j _ => integral_coord_eq_thrS D j)
  linarith [hsum1, hstep2, hstep3, hfp_eq, hfub1, hfub2]
