-- Prove2me | solution 1 for TwoSidedPI.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T20:50:17.594843+00:00
-- url     : https://prove2.me/submissions/23469115-df04-40bf-b41f-3dc966a88cc0

import Mathlib
import Definitions.hex_66.hex_71.Def_TwoSidedPI_OptB
import Definitions.hex_52.hex_98.Def_TwoSidedPI_Prices
import Definitions.hex_ce.hex_af.Def_TwoSidedPI_Outcome
import Definitions.hex_95.hex_6a.Def_TwoSidedPI_Algorithm1
import Theorems.hex_9b.hex_a3.Thm_TwoSidedPI_lemma_4_base_value
import Theorems.hex_b5.hex_5d.Thm_TwoSidedPI_lemma_4_ineq_4
import Theorems.hex_6e.hex_60.Thm_TwoSidedPI_lemma_4_ineq_5

open MeasureTheory TwoSidedPI

namespace TwoSidedPI_Lemma4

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

/-! ### Basic nonnegativity and integrability -/

lemma coord_integrable {B S : Type*} [Fintype B] [Fintype S]
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hDi : ∀ a, Integrable id (D a)) (a : B ⊕ S) :
    Integrable (fun v : B ⊕ S → ℝ => v a) (Measure.pi D) :=
  (measurePreserving_eval D a).integrable_comp_of_integrable (hDi a)

lemma ae_nonneg_all {B S : Type*} [Fintype B] [Fintype S]
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) :
    ∀ᵐ v ∂(Measure.pi D), ∀ a : B ⊕ S, 0 ≤ v a := by
  have hae : ∀ a : B ⊕ S, ∀ᵐ v ∂(Measure.pi D), 0 ≤ v a := by
    intro a
    have hmp : MeasurePreserving (Function.eval a) (Measure.pi D) (D a) :=
      measurePreserving_eval D a
    have h1 : ∀ᵐ x ∂(D a), 0 ≤ x := by
      rw [ae_iff]
      convert hD0 a using 2
      ext x; simp
    exact hmp.quasiMeasurePreserving.ae h1
  exact ae_all_iff.mpr hae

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

lemma optB_insert_le {B : Type*} [Fintype B] [DecidableEq B]
    (M : Matroid B) (u : B → ℝ) (AB : Finset B) (r : ℕ) (i : B) :
    optB M u (insert i AB) r ≤ optB M u AB r := by
  unfold optB
  classical
  set F1 := Finset.univ.filter
    (fun B' : Finset B => Disjoint B' (insert i AB) ∧ M.Indep ↑(B' ∪ insert i AB) ∧ (B' ∪ insert i AB).card ≤ r)
  set F0 := Finset.univ.filter
    (fun B' : Finset B => Disjoint B' AB ∧ M.Indep ↑(B' ∪ AB) ∧ (B' ∪ AB).card ≤ r)
  have hsub : F1 ⊆ F0 := by
    intro B' hB'
    have hp := (Finset.mem_filter.mp hB').2
    have hu_sub : B' ∪ AB ⊆ B' ∪ insert i AB := Finset.union_subset_union_right (Finset.subset_insert i AB)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.disjoint_of_subset_right (Finset.subset_insert i AB) hp.1,
      hp.2.1.subset (Finset.coe_subset.mpr hu_sub),
      le_trans (Finset.card_le_card hu_sub) hp.2.2⟩
  by_cases h1 : F1.Nonempty
  · have h0 : F0.Nonempty := h1.mono hsub
    rw [dif_pos h1, dif_pos h0]
    exact Finset.sup'_le h1 _ (fun B' hB' => Finset.le_sup' (fun C => ∑ k ∈ C, u k) (hsub hB'))
  · rw [dif_neg h1]
    have hnn := optB_nonneg M u AB r
    unfold optB at hnn
    classical
    exact hnn

lemma priceReal_nonneg {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ)
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) (AB : Finset B) (r : ℕ) (i : B) (j : S) :
    0 ≤ priceReal M D AB r i j := by
  unfold priceReal thrBReal
  have h1 : 0 ≤ ∫ v, (optB M (fun k => v (Sum.inl k)) AB r -
      optB M (fun k => v (Sum.inl k)) (insert i AB) r) ∂(Measure.pi D) :=
    integral_nonneg (fun v => sub_nonneg.mpr (optB_insert_le M _ AB r i))
  have h2 : 0 ≤ thrS D j := thrS_nonneg D hD0 j
  linarith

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

lemma opt_integrable {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hDi : ∀ a, Integrable id (D a)) :
    Integrable (fun v : B ⊕ S → ℝ => opt M v) (Measure.pi D) := by
  have hcoord := coord_integrable D hDi
  unfold opt
  classical
  set F := Finset.univ.filter
    (fun X : Finset B × Finset S => M.Indep ↑X.1 ∧ X.1.card + X.2.card ≤ Fintype.card S)
  by_cases hF : F.Nonempty
  · simp only [dif_pos hF]
    have hsum_int : ∀ X : Finset B × Finset S,
        Integrable (fun v : B ⊕ S → ℝ => ∑ i ∈ X.1, v (Sum.inl i) + ∑ j ∈ X.2, v (Sum.inr j))
          (Measure.pi D) := fun X =>
      (integrable_finsetSum X.1 (fun i _ => hcoord (Sum.inl i))).add
        (integrable_finsetSum X.2 (fun j _ => hcoord (Sum.inr j)))
    have hmeas : AEStronglyMeasurable
        (fun v : B ⊕ S → ℝ => F.sup' hF (fun X => ∑ i ∈ X.1, v (Sum.inl i) + ∑ j ∈ X.2, v (Sum.inr j)))
        (Measure.pi D) := by
      have hm : ∀ (T : Finset (Finset B × Finset S)) (hT : T.Nonempty),
          AEStronglyMeasurable
            (fun v : B ⊕ S → ℝ => T.sup' hT (fun X => ∑ i ∈ X.1, v (Sum.inl i) + ∑ j ∈ X.2, v (Sum.inr j)))
            (Measure.pi D) := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro hT; exact absurd hT Finset.not_nonempty_empty
        | @insert X T' hXT' ih =>
          intro hT
          by_cases hT' : T'.Nonempty
          · have heq : (fun v : B ⊕ S → ℝ =>
                (insert X T').sup' hT (fun Y => ∑ i ∈ Y.1, v (Sum.inl i) + ∑ j ∈ Y.2, v (Sum.inr j))) =
                (fun v => (∑ i ∈ X.1, v (Sum.inl i) + ∑ j ∈ X.2, v (Sum.inr j)) ⊔
                  T'.sup' hT' (fun Y => ∑ i ∈ Y.1, v (Sum.inl i) + ∑ j ∈ Y.2, v (Sum.inr j))) := by
              funext v; exact Finset.sup'_insert hT' _
            rw [heq]
            exact (hsum_int X).aestronglyMeasurable.sup (ih hT')
          · have hT0 : T' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT'
            subst hT0
            simpa using (hsum_int X).aestronglyMeasurable
      exact hm F hF
    have hbound_int : Integrable (fun v : B ⊕ S → ℝ =>
        ∑ i : B, ‖v (Sum.inl i)‖ + ∑ j : S, ‖v (Sum.inr j)‖) (Measure.pi D) :=
      (integrable_finsetSum Finset.univ (fun i _ => (hcoord (Sum.inl i)).norm)).add
        (integrable_finsetSum Finset.univ (fun j _ => (hcoord (Sum.inr j)).norm))
    refine hbound_int.mono' hmeas (Filter.Eventually.of_forall (fun v => ?_))
    rw [Real.norm_eq_abs, abs_le]
    have ⟨X0, hX0⟩ := hF
    have hX_le : ∀ X : Finset B × Finset S,
        |∑ i ∈ X.1, v (Sum.inl i) + ∑ j ∈ X.2, v (Sum.inr j)| ≤
          ∑ i : B, ‖v (Sum.inl i)‖ + ∑ j : S, ‖v (Sum.inr j)‖ := by
      intro X
      calc |∑ i ∈ X.1, v (Sum.inl i) + ∑ j ∈ X.2, v (Sum.inr j)|
          ≤ |∑ i ∈ X.1, v (Sum.inl i)| + |∑ j ∈ X.2, v (Sum.inr j)| := abs_add_le _ _
        _ ≤ (∑ i ∈ X.1, |v (Sum.inl i)|) + (∑ j ∈ X.2, |v (Sum.inr j)|) :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ (∑ i : B, |v (Sum.inl i)|) + (∑ j : S, |v (Sum.inr j)|) :=
            add_le_add (Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _))
              (Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _))
        _ = ∑ i : B, ‖v (Sum.inl i)‖ + ∑ j : S, ‖v (Sum.inr j)‖ := by simp [Real.norm_eq_abs]
    constructor
    · have hle := Finset.le_sup' (fun X : Finset B × Finset S =>
        ∑ i ∈ X.1, v (Sum.inl i) + ∑ j ∈ X.2, v (Sum.inr j)) hX0
      linarith [(abs_le.mp (hX_le X0)).1]
    · exact Finset.sup'_le hF _ (fun X _ => (abs_le.mp (hX_le X)).2)
  · simp only [dif_neg hF]
    exact integrable_const 0

lemma opt_le_optB_add_sellers {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (v : B ⊕ S → ℝ) (hv : ∀ a, 0 ≤ v a) :
    opt M v ≤ optB M (fun k => v (Sum.inl k)) ∅ (Fintype.card S) + ∑ j : S, v (Sum.inr j) := by
  unfold opt
  classical
  set F := Finset.univ.filter
    (fun X : Finset B × Finset S => M.Indep ↑X.1 ∧ X.1.card + X.2.card ≤ Fintype.card S)
  by_cases hF : F.Nonempty
  · rw [dif_pos hF]
    refine Finset.sup'_le hF _ (fun X hX => ?_)
    have hp := (Finset.mem_filter.mp hX).2
    have h1 : ∑ i ∈ X.1, v (Sum.inl i) ≤ optB M (fun k => v (Sum.inl k)) ∅ (Fintype.card S) := by
      unfold optB
      classical
      set FB := Finset.univ.filter
        (fun B' : Finset B => Disjoint B' ∅ ∧ M.Indep ↑(B' ∪ ∅) ∧ (B' ∪ ∅).card ≤ Fintype.card S)
      have hmem : X.1 ∈ FB := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_right _, ?_, ?_⟩
        · simpa using hp.1
        · simpa using le_trans (Nat.le_add_right _ _) hp.2
      have hFB : FB.Nonempty := ⟨X.1, hmem⟩
      rw [dif_pos hFB]
      exact Finset.le_sup' (fun B' => ∑ i ∈ B', v (Sum.inl i)) hmem
    have h2 : ∑ j ∈ X.2, v (Sum.inr j) ≤ ∑ j : S, v (Sum.inr j) :=
      Finset.sum_le_univ_sum_of_nonneg (fun j => hv (Sum.inr j))
    linarith
  · rw [dif_neg hF]
    have h1 := optB_nonneg M (fun k => v (Sum.inl k)) ∅ (Fintype.card S)
    have h2 : 0 ≤ ∑ j : S, v (Sum.inr j) := Finset.sum_nonneg (fun j _ => hv (Sum.inr j))
    linarith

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

lemma integrable_of_finiteMeasurable_fn {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → β} (hg : IsFiniteMeasurable g) (F : β → α → ℝ)
    (hF : ∀ y, Integrable (F y) μ) :
    Integrable (fun x => F (g x) x) μ := by
  classical
  rcases hg with ⟨T, hmem, hmeas⟩
  have heq : (fun x => F (g x) x) = fun x => ∑ y ∈ T, Set.indicator {z | g z = y} (F y) x := by
    funext x
    rw [Finset.sum_eq_single (g x)]
    · simp
    · intro y _ hyx; exact Set.indicator_of_notMem (by simp [Ne.symm hyx]) _
    · intro hx; exact absurd (hmem x) hx
  rw [heq]
  exact integrable_finsetSum T (fun y hy => (hF y).indicator (hmeas y hy))

/-! ### Welfare decomposition invariant -/

def payOf {B S : Type*} [DecidableEq B] (st : State B S) (i : B) : ℝ :=
  ((st.log.filter (fun o => decide (o.buyer = i ∧ o.response = Response.trade))).map Offer.price).sum

def psOf {B S : Type*} [DecidableEq S] (st : State B S) (j : S) : ℝ :=
  (((st.log.filter (fun o => decide (o.seller = j))).getLast?).map Offer.price).getD 0

def pbOf {B S : Type*} [DecidableEq B] (st : State B S) (i : B) : WithTop ℝ :=
  match st.log.find? (fun o => decide (o.buyer = i ∧ o.response ≠ Response.keep)) with
  | some o => (o.price : WithTop ℝ)
  | none => ⊤

lemma surplus_coe (x p : ℝ) : surplus x (p : WithTop ℝ) = max (x - p) 0 := by
  unfold surplus
  have hne : (p : WithTop ℝ) ≠ ⊤ := WithTop.coe_ne_top
  rw [dif_neg hne, WithTop.untop_coe]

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

lemma pbOf_log_append_other {B S : Type*} [DecidableEq B] (st st' : State B S)
    (i k : B) (j : S) (p : ℝ) (resp : Response)
    (hlog : st'.log = st.log ++ [Offer.mk i j p resp])
    (h : ¬ (i = k ∧ resp ≠ Response.keep)) :
    pbOf st' k = pbOf st k := by
  unfold pbOf
  rw [hlog]
  cases hfind : st.log.find? (fun o => decide (o.buyer = k ∧ o.response ≠ Response.keep)) with
  | none => rw [find?_append_of_none hfind]; simp [h]
  | some o => rw [find?_append_of_some hfind]

lemma payOf_log_append_not_trade {B S : Type*} [DecidableEq B] (st st' : State B S)
    (i k : B) (j : S) (p : ℝ) {resp : Response}
    (hlog : st'.log = st.log ++ [Offer.mk i j p resp]) (hresp : resp ≠ Response.trade) :
    payOf st' k = payOf st k := by
  unfold payOf; rw [hlog]; simp [hresp]

lemma payOf_log_append_trade_ne {B S : Type*} [DecidableEq B] (st st' : State B S)
    (i k : B) (j : S) (p : ℝ)
    (hlog : st'.log = st.log ++ [Offer.mk i j p Response.trade]) (hne : i ≠ k) :
    payOf st' k = payOf st k := by
  unfold payOf; rw [hlog]; simp [hne]

lemma payOf_log_append_trade_eq {B S : Type*} [DecidableEq B] (st st' : State B S)
    (i : B) (j : S) (p : ℝ)
    (hlog : st'.log = st.log ++ [Offer.mk i j p Response.trade])
    (hnone : ∀ o ∈ st.log, o.response = Response.trade → o.buyer ≠ i) :
    payOf st' i = p := by
  unfold payOf
  rw [hlog]
  simp only [List.filter_append, List.map_append, List.sum_append]
  have hnil : st.log.filter (fun o => decide (o.buyer = i ∧ o.response = Response.trade)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro o ho; simp only [decide_eq_true_eq, not_and]
    intro hbi htr; exact hnone o ho htr hbi
  rw [hnil]; simp

lemma psOf_log_append_ne {B S : Type*} [DecidableEq S] (st st' : State B S)
    (i : B) (j s : S) (p : ℝ) (resp : Response)
    (hlog : st'.log = st.log ++ [Offer.mk i j p resp]) (hne : j ≠ s) :
    psOf st' s = psOf st s := by
  unfold psOf; rw [hlog]; simp [hne]

lemma psOf_log_append_eq {B S : Type*} [DecidableEq S] (st st' : State B S)
    (i : B) (j : S) (p : ℝ) (resp : Response)
    (hlog : st'.log = st.log ++ [Offer.mk i j p resp]) :
    psOf st' j = p := by
  unfold psOf; rw [hlog]; simp

structure WelfareInv {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (v : B ⊕ S → ℝ) (st : State B S) : Prop where
  disjB : Disjoint st.AB st.MBUY
  disjS : Disjoint st.AS st.MSELL
  tradeBuyer : ∀ o ∈ st.log, o.response = Response.trade → o.buyer ∈ st.AB
  buyerOfferMbuy : ∀ o ∈ st.log, o.response ≠ Response.keep → o.buyer ∉ st.MBUY
  buyerLe : ∑ i ∈ st.AB, payOf st i + ∑ i : B, surplus (v (Sum.inl i)) (pbOf st i) ≤
    ∑ i ∈ st.AB, v (Sum.inl i)
  psNonneg : ∀ j : S, 0 ≤ psOf st j
  asLe : ∀ j ∈ st.AS, psOf st j ≤ v (Sum.inr j)
  soldGe : ∀ j : S, j ∉ st.AS → j ∉ st.MSELL → v (Sum.inr j) ≤ psOf st j

lemma welfareInv_init {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (v : B ⊕ S → ℝ) : WelfareInv v (State.init B S) where
  disjB := Finset.disjoint_empty_left _
  disjS := Finset.disjoint_empty_left _
  tradeBuyer := by intro o ho; simp [State.init] at ho
  buyerOfferMbuy := by intro o ho; simp [State.init] at ho
  buyerLe := by simp [State.init, pbOf, surplus]
  psNonneg := by intro j; simp [psOf, State.init]
  asLe := by intro j hj; simp [State.init] at hj
  soldGe := by intro j _ hjM; simp [State.init] at hjM

lemma welfareInv_step {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (hD0 : ∀ a, D a (Set.Iio 0) = 0)
    (rkB : B → ℕ) (rkS : S → ℕ) (v : B ⊕ S → ℝ) (st : State B S) (h : WelfareInv v st) :
    WelfareInv v (step M D rkB rkS v st) := by
  by_cases hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty
  · set j := pickSeller D rkS st.MSELL hne.2
    set i := pickBuyer M D rkB st.AB st.r st.MBUY hne.1
    set p := priceReal M D st.AB st.r i j
    have hjM : j ∈ st.MSELL := pickSeller_mem D rkS st.MSELL hne.2
    have hiM : i ∈ st.MBUY := pickBuyer_mem M D rkB st.AB st.r st.MBUY hne.1
    have hiAB : i ∉ st.AB := fun hi => Finset.disjoint_left.mp h.disjB hi hiM
    have hjAS : j ∉ st.AS := fun hj => Finset.disjoint_left.mp h.disjS hj hjM
    have hp_nn : 0 ≤ p := priceReal_nonneg M D hD0 st.AB st.r i j
    by_cases hcan : CanAdd M st.AB st.r i
    · by_cases hkeep : p < v (Sum.inr j)
      · rw [step_of_keep M D rkB rkS v st hne rfl rfl rfl hcan hkeep]
        set st' : State B S :=
          { st with AS := insert j st.AS, MSELL := st.MSELL.erase j, r := st.r - 1,
                    log := st.log ++ [Offer.mk i j p Response.keep] }
        refine ⟨h.disjB, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Finset.disjoint_insert_left]
          exact ⟨Finset.notMem_erase j _, Finset.disjoint_of_subset_right (Finset.erase_subset j _) h.disjS⟩
        · intro o ho htr
          simp only [st', List.mem_append, List.mem_singleton] at ho
          rcases ho with ho | rfl
          · exact h.tradeBuyer o ho htr
          · cases htr
        · intro o ho hresp
          simp only [st', List.mem_append, List.mem_singleton] at ho
          rcases ho with ho | rfl
          · exact h.buyerOfferMbuy o ho hresp
          · exact absurd rfl hresp
        · have hpay : ∑ k ∈ st'.AB, payOf st' k = ∑ k ∈ st.AB, payOf st k :=
            Finset.sum_congr rfl (fun k _ => payOf_log_append_not_trade st st' i k j p rfl (by decide))
          have hpb : ∑ k : B, surplus (v (Sum.inl k)) (pbOf st' k) =
              ∑ k : B, surplus (v (Sum.inl k)) (pbOf st k) :=
            Finset.sum_congr rfl (fun k _ => by rw [pbOf_log_append_other st st' i k j p Response.keep rfl (by simp)])
          rw [hpay, hpb]; exact h.buyerLe
        · intro s
          by_cases hsj : s = j
          · subst hsj; rw [psOf_log_append_eq st st' i j p Response.keep rfl]; exact hp_nn
          · rw [psOf_log_append_ne st st' i j s p Response.keep rfl (Ne.symm hsj)]; exact h.psNonneg s
        · intro s hs
          rcases Finset.mem_insert.mp hs with rfl | hs0
          · rw [psOf_log_append_eq st st' i j p Response.keep rfl]; exact le_of_lt hkeep
          · have hsj : s ≠ j := fun heq => hjAS (heq ▸ hs0)
            rw [psOf_log_append_ne st st' i j s p Response.keep rfl (Ne.symm hsj)]; exact h.asLe s hs0
        · intro s hsAS hsM
          have hsj : s ≠ j := fun heq => hsAS (heq ▸ Finset.mem_insert_self j st.AS)
          have hsAS0 : s ∉ st.AS := fun hm => hsAS (Finset.mem_insert_of_mem hm)
          have hsM0 : s ∉ st.MSELL := fun hm => hsM (Finset.mem_erase.mpr ⟨hsj, hm⟩)
          rw [psOf_log_append_ne st st' i j s p Response.keep rfl (Ne.symm hsj)]; exact h.soldGe s hsAS0 hsM0
      · by_cases htrade : p < v (Sum.inl i)
        · rw [step_of_trade M D rkB rkS v st hne rfl rfl rfl hcan hkeep htrade]
          set st' : State B S :=
            { st with AB := insert i st.AB, MBUY := st.MBUY.erase i, MSELL := st.MSELL.erase j,
                      log := st.log ++ [Offer.mk i j p Response.trade] }
          refine ⟨?_, Finset.disjoint_of_subset_right (Finset.erase_subset j _) h.disjS, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [Finset.disjoint_insert_left]
            exact ⟨Finset.notMem_erase i _, Finset.disjoint_of_subset_right (Finset.erase_subset i _) h.disjB⟩
          · intro o ho htr
            simp only [st', List.mem_append, List.mem_singleton, Finset.mem_insert] at ho ⊢
            rcases ho with ho | rfl
            · exact Or.inr (h.tradeBuyer o ho htr)
            · exact Or.inl rfl
          · intro o ho hresp
            simp only [st', List.mem_append, List.mem_singleton] at ho
            rcases ho with ho | rfl
            · exact fun hm => h.buyerOfferMbuy o ho hresp (Finset.mem_of_mem_erase hm)
            · exact Finset.notMem_erase i _
          · have hpay : ∑ k ∈ st'.AB, payOf st' k = p + ∑ k ∈ st.AB, payOf st k := by
              change ∑ k ∈ insert i st.AB, payOf st' k = _
              rw [Finset.sum_insert hiAB]
              have h1 : payOf st' i = p :=
                payOf_log_append_trade_eq st st' i j p rfl (fun o ho htr heq => hiAB (heq ▸ h.tradeBuyer o ho htr))
              have h2 : ∑ k ∈ st.AB, payOf st' k = ∑ k ∈ st.AB, payOf st k :=
                Finset.sum_congr rfl (fun k hk => payOf_log_append_trade_ne st st' i k j p rfl (fun heq => hiAB (heq ▸ hk)))
              rw [h1, h2]
            have hnone : st.log.find? (fun o => decide (o.buyer = i ∧ o.response ≠ Response.keep)) = none := by
              rw [List.find?_eq_none]
              intro o ho; simp only [decide_eq_true_eq, not_and]
              intro hbi hresp; exact h.buyerOfferMbuy o ho hresp (hbi ▸ hiM)
            have hpb_old : pbOf st i = ⊤ := by unfold pbOf; rw [hnone]
            have hpb_new : pbOf st' i = (p : WithTop ℝ) := by
              unfold pbOf; dsimp only [st']; rw [find?_append_of_none hnone]; simp
            have hpb_sum : ∑ k : B, surplus (v (Sum.inl k)) (pbOf st' k) =
                (v (Sum.inl i) - p) + ∑ k : B, surplus (v (Sum.inl k)) (pbOf st k) := by
              have hsplit1 := (Finset.add_sum_erase Finset.univ
                (fun k => surplus (v (Sum.inl k)) (pbOf st' k)) (Finset.mem_univ i)).symm
              have hsplit2 := (Finset.add_sum_erase Finset.univ
                (fun k => surplus (v (Sum.inl k)) (pbOf st k)) (Finset.mem_univ i)).symm
              have hrest : ∑ k ∈ Finset.univ.erase i, surplus (v (Sum.inl k)) (pbOf st' k) =
                  ∑ k ∈ Finset.univ.erase i, surplus (v (Sum.inl k)) (pbOf st k) := by
                refine Finset.sum_congr rfl (fun k hk => ?_)
                have hki : k ≠ i := (Finset.mem_erase.mp hk).1
                rw [pbOf_log_append_other st st' i k j p Response.trade rfl (by simp [Ne.symm hki])]
              have hs1 : surplus (v (Sum.inl i)) (pbOf st' i) = v (Sum.inl i) - p := by
                rw [hpb_new, surplus_coe, max_eq_left (by linarith)]
              have hs2 : surplus (v (Sum.inl i)) (pbOf st i) = 0 := by
                rw [hpb_old]; simp [surplus]
              linarith
            have hval : ∑ k ∈ st'.AB, v (Sum.inl k) = v (Sum.inl i) + ∑ k ∈ st.AB, v (Sum.inl k) := by
              change ∑ k ∈ insert i st.AB, v (Sum.inl k) = _
              rw [Finset.sum_insert hiAB]
            linarith [h.buyerLe]
          · intro s
            by_cases hsj : s = j
            · subst hsj; rw [psOf_log_append_eq st st' i j p Response.trade rfl]; exact hp_nn
            · rw [psOf_log_append_ne st st' i j s p Response.trade rfl (Ne.symm hsj)]; exact h.psNonneg s
          · intro s hs
            have hsj : s ≠ j := fun heq => hjAS (heq ▸ hs)
            rw [psOf_log_append_ne st st' i j s p Response.trade rfl (Ne.symm hsj)]; exact h.asLe s hs
          · intro s hsAS hsM
            by_cases hsj : s = j
            · subst hsj; rw [psOf_log_append_eq st st' i j p Response.trade rfl]; exact not_lt.mp hkeep
            · have hsM0 : s ∉ st.MSELL := fun hm => hsM (Finset.mem_erase.mpr ⟨hsj, hm⟩)
              rw [psOf_log_append_ne st st' i j s p Response.trade rfl (Ne.symm hsj)]; exact h.soldGe s hsAS hsM0
        · rw [step_of_decline M D rkB rkS v st hne rfl rfl rfl hcan hkeep htrade]
          set st' : State B S :=
            { st with MBUY := st.MBUY.erase i, log := st.log ++ [Offer.mk i j p Response.decline] }
          refine ⟨Finset.disjoint_of_subset_right (Finset.erase_subset i _) h.disjB, h.disjS, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro o ho htr
            simp only [st', List.mem_append, List.mem_singleton] at ho
            rcases ho with ho | rfl
            · exact h.tradeBuyer o ho htr
            · cases htr
          · intro o ho hresp
            simp only [st', List.mem_append, List.mem_singleton] at ho
            rcases ho with ho | rfl
            · exact fun hm => h.buyerOfferMbuy o ho hresp (Finset.mem_of_mem_erase hm)
            · exact Finset.notMem_erase i _
          · have hpay : ∑ k ∈ st'.AB, payOf st' k = ∑ k ∈ st.AB, payOf st k :=
              Finset.sum_congr rfl (fun k _ => payOf_log_append_not_trade st st' i k j p rfl (by decide))
            have hnone : st.log.find? (fun o => decide (o.buyer = i ∧ o.response ≠ Response.keep)) = none := by
              rw [List.find?_eq_none]
              intro o ho; simp only [decide_eq_true_eq, not_and]
              intro hbi hresp; exact h.buyerOfferMbuy o ho hresp (hbi ▸ hiM)
            have hpb_old : pbOf st i = ⊤ := by unfold pbOf; rw [hnone]
            have hpb_new : pbOf st' i = (p : WithTop ℝ) := by
              unfold pbOf; dsimp only [st']; rw [find?_append_of_none hnone]; simp
            have hpb_sum : ∑ k : B, surplus (v (Sum.inl k)) (pbOf st' k) =
                ∑ k : B, surplus (v (Sum.inl k)) (pbOf st k) := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              by_cases hki : k = i
              · subst hki
                rw [hpb_new, hpb_old, surplus_coe, max_eq_right (by linarith)]
                simp [surplus]
              · rw [pbOf_log_append_other st st' i k j p Response.decline rfl (by simp [Ne.symm hki])]
            rw [hpay, hpb_sum]; exact h.buyerLe
          · intro s
            by_cases hsj : s = j
            · subst hsj; rw [psOf_log_append_eq st st' i j p Response.decline rfl]; exact hp_nn
            · rw [psOf_log_append_ne st st' i j s p Response.decline rfl (Ne.symm hsj)]; exact h.psNonneg s
          · intro s hs
            have hsj : s ≠ j := fun heq => hjAS (heq ▸ hs)
            rw [psOf_log_append_ne st st' i j s p Response.decline rfl (Ne.symm hsj)]; exact h.asLe s hs
          · intro s hsAS hsM
            have hsj : s ≠ j := fun heq => hsM (heq ▸ hjM)
            rw [psOf_log_append_ne st st' i j s p Response.decline rfl (Ne.symm hsj)]; exact h.soldGe s hsAS hsM
    · rw [step_of_not_canAdd M D rkB rkS v st hne rfl hcan]
      refine ⟨Finset.disjoint_of_subset_right (Finset.erase_subset i _) h.disjB, h.disjS,
        h.tradeBuyer, fun o ho hresp hm => h.buyerOfferMbuy o ho hresp (Finset.mem_of_mem_erase hm),
        h.buyerLe, h.psNonneg, h.asLe, h.soldGe⟩
  · rw [step_of_not_nonempty M D rkB rkS v st hne]
    exact h

lemma welfareInv_run1 {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (hD0 : ∀ a, D a (Set.Iio 0) = 0)
    (rkB : B → ℕ) (rkS : S → ℕ) (v : B ⊕ S → ℝ) :
    WelfareInv v (run1 M D rkB rkS v) := by
  have hiter : ∀ n : ℕ, WelfareInv v ((step M D rkB rkS v)^[n] (State.init B S)) := by
    intro n
    induction n with
    | zero => exact welfareInv_init v
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact welfareInv_step M D hD0 rkB rkS v _ ih
  exact hiter (Fintype.card B + Fintype.card S)

lemma base_add_surplus_le_welfare1 {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (hD0 : ∀ a, D a (Set.Iio 0) = 0)
    (rkB : B → ℕ) (rkS : S → ℕ) (v : B ⊕ S → ℝ) (hv : ∀ a, 0 ≤ v a) :
    (∑ i ∈ (run1 M D rkB rkS v).AB, (mech1 M D rkB rkS v).pay i +
      ∑ j ∈ (run1 M D rkB rkS v).AS, PS M D rkB rkS v j) +
    (∑ j : S, max (v (Sum.inr j) - PS M D rkB rkS v j) 0) +
    (∑ i : B, surplus (v (Sum.inl i)) (PB M D rkB rkS v i)) ≤
    welfare1 M D rkB rkS v := by
  set st := run1 M D rkB rkS v
  have hinv := welfareInv_run1 M D hD0 rkB rkS v
  have hbuyer : ∑ i ∈ st.AB, (mech1 M D rkB rkS v).pay i +
      ∑ i : B, surplus (v (Sum.inl i)) (PB M D rkB rkS v i) ≤ ∑ i ∈ st.AB, v (Sum.inl i) :=
    hinv.buyerLe
  have hseller : ∑ j ∈ st.AS, PS M D rkB rkS v j +
      ∑ j : S, max (v (Sum.inr j) - PS M D rkB rkS v j) 0 ≤
      ∑ j ∈ st.AS ∪ st.MSELL, v (Sum.inr j) := by
    have hlhs : ∑ j ∈ st.AS, PS M D rkB rkS v j +
        ∑ j : S, max (v (Sum.inr j) - PS M D rkB rkS v j) 0 =
        ∑ j : S, ((if j ∈ st.AS then psOf st j else 0) + max (v (Sum.inr j) - psOf st j) 0) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun j : S => j ∈ st.AS) = st.AS := by ext j; simp
      rw [hfilt]; rfl
    have hrhs : ∑ j ∈ st.AS ∪ st.MSELL, v (Sum.inr j) =
        ∑ j : S, if j ∈ st.AS ∪ st.MSELL then v (Sum.inr j) else 0 := by
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun j : S => j ∈ st.AS ∪ st.MSELL) = st.AS ∪ st.MSELL := by
        ext j; simp
      rw [hfilt]
    rw [hlhs, hrhs]
    refine Finset.sum_le_sum (fun j _ => ?_)
    by_cases hjAS : j ∈ st.AS
    · rw [if_pos hjAS, if_pos (Finset.mem_union_left _ hjAS)]
      have hle := hinv.asLe j hjAS
      rw [max_eq_left (by linarith)]
      linarith
    · rw [if_neg hjAS, zero_add]
      by_cases hjM : j ∈ st.MSELL
      · rw [if_pos (Finset.mem_union_right _ hjM)]
        have hnn := hinv.psNonneg j
        exact max_le (by linarith) (hv (Sum.inr j))
      · have hnot : j ∉ st.AS ∪ st.MSELL := by simp [hjAS, hjM]
        rw [if_neg hnot]
        have hge := hinv.soldGe j hjAS hjM
        rw [max_eq_right (by linarith)]
  have hw : welfare1 M D rkB rkS v =
      ∑ i ∈ st.AB, v (Sum.inl i) + ∑ j ∈ st.AS ∪ st.MSELL, v (Sum.inr j) := rfl
  rw [hw]
  linarith [hbuyer, hseller]

end TwoSidedPI_Lemma4

open TwoSidedPI_Lemma4

theorem solution {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (hE : M.E = Set.univ)
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) (hDi : ∀ a, Integrable id (D a))
    (rkB : B → ℕ) (hrkB : Function.Injective rkB) (rkS : S → ℕ) (hrkS : Function.Injective rkS) :
    (1 / 3 : ℝ) * ∫ v, opt M v ∂(Measure.pi D) ≤ ∫ v, welfare1 M D rkB rkS v ∂(Measure.pi D) := by
  have hfm : IsFiniteMeasurable (run1 M D rkB rkS) := isFiniteMeasurable_run1 M D rkB rkS
  have hbase := lemma_4_base_value M hE D hD0 hDi rkB hrkB rkS hrkS
  have hineq4 := lemma_4_ineq_4 M hE D hD0 hDi rkB hrkB rkS hrkS
  have hineq5 := lemma_4_ineq_5 M hE D hD0 hDi rkB hrkB rkS hrkS
  have hint_base : Integrable (fun v =>
      ∑ i ∈ (run1 M D rkB rkS v).AB, (mech1 M D rkB rkS v).pay i +
      ∑ j ∈ (run1 M D rkB rkS v).AS, PS M D rkB rkS v j) (Measure.pi D) :=
    integrable_comp_finiteMeasurable hfm (fun st => ∑ i ∈ st.AB, payOf st i + ∑ j ∈ st.AS, psOf st j)
  have hint_sell : ∀ j : S, Integrable (fun v => max (v (Sum.inr j) - PS M D rkB rkS v j) 0) (Measure.pi D) := by
    intro j
    have hps : Integrable (fun v => PS M D rkB rkS v j) (Measure.pi D) :=
      integrable_comp_finiteMeasurable hfm (fun st => psOf st j)
    exact ((coord_integrable D hDi (Sum.inr j)).sub hps).sup (integrable_const 0)
  have hint_buy : ∀ i : B, Integrable (fun v => surplus (v (Sum.inl i)) (PB M D rkB rkS v i)) (Measure.pi D) := by
    intro i
    refine integrable_of_finiteMeasurable_fn hfm (fun st v => surplus (v (Sum.inl i)) (pbOf st i)) (fun st => ?_)
    cases hpb : pbOf st i with
    | top =>
      have heq : (fun v : B ⊕ S → ℝ => surplus (v (Sum.inl i)) ⊤) = fun _ => 0 := by
        funext v; simp [surplus]
      rw [heq]; exact integrable_const 0
    | coe p =>
      have heq : (fun v : B ⊕ S → ℝ => surplus (v (Sum.inl i)) (p : WithTop ℝ)) =
          fun v => max (v (Sum.inl i) - p) 0 := by
        funext v; exact surplus_coe _ _
      rw [heq]
      exact ((coord_integrable D hDi (Sum.inl i)).sub (integrable_const p)).sup (integrable_const 0)
  have hint_welf : Integrable (fun v => welfare1 M D rkB rkS v) (Measure.pi D) := by
    refine integrable_of_finiteMeasurable_fn hfm
      (fun st v => ∑ i ∈ st.AB, v (Sum.inl i) + ∑ j ∈ st.AS ∪ st.MSELL, v (Sum.inr j)) (fun st => ?_)
    exact (integrable_finsetSum st.AB (fun i _ => coord_integrable D hDi (Sum.inl i))).add
      (integrable_finsetSum (st.AS ∪ st.MSELL) (fun j _ => coord_integrable D hDi (Sum.inr j)))
  have hsum_welf :
      ∫ v, (∑ i ∈ (run1 M D rkB rkS v).AB, (mech1 M D rkB rkS v).pay i +
        ∑ j ∈ (run1 M D rkB rkS v).AS, PS M D rkB rkS v j) ∂(Measure.pi D) +
      (∑ j : S, ∫ v, max (v (Sum.inr j) - PS M D rkB rkS v j) 0 ∂(Measure.pi D)) +
      (∑ i : B, ∫ v, surplus (v (Sum.inl i)) (PB M D rkB rkS v i) ∂(Measure.pi D)) ≤
      ∫ v, welfare1 M D rkB rkS v ∂(Measure.pi D) := by
    rw [← integral_finsetSum Finset.univ (fun j _ => hint_sell j),
        ← integral_finsetSum Finset.univ (fun i _ => hint_buy i)]
    have hint_s_sum := integrable_finsetSum Finset.univ (fun j _ => hint_sell j)
    have hint_b_sum := integrable_finsetSum Finset.univ (fun i _ => hint_buy i)
    have hint_bs : Integrable (fun a =>
        (∑ i ∈ (run1 M D rkB rkS a).AB, (mech1 M D rkB rkS a).pay i +
          ∑ j ∈ (run1 M D rkB rkS a).AS, PS M D rkB rkS a j) +
        ∑ j : S, max (a (Sum.inr j) - PS M D rkB rkS a j) 0) (Measure.pi D) :=
      hint_base.add hint_s_sum
    rw [← integral_add hint_base hint_s_sum, ← integral_add hint_bs hint_b_sum]
    refine integral_mono_ae (hint_bs.add hint_b_sum) hint_welf ?_
    filter_upwards [ae_nonneg_all D hD0] with v hv
    exact base_add_surplus_le_welfare1 M D hD0 rkB rkS v hv
  have hint_sdiff : Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
      ∑ j ∈ Finset.univ \ (run1 M D rkB rkS w.1).MSELL, w.2 (Sum.inr j))
      ((Measure.pi D).prod (Measure.pi D)) :=
    integrable_prod_finiteMeasurable hfm
      (fun st (v' : B ⊕ S → ℝ) => ∑ j ∈ Finset.univ \ st.MSELL, v' (Sum.inr j))
      (fun st => integrable_finsetSum _ (fun j _ => coord_integrable D hDi (Sum.inr j)))
  have hint_msell : Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
      ∑ j ∈ (run1 M D rkB rkS w.1).MSELL, w.2 (Sum.inr j))
      ((Measure.pi D).prod (Measure.pi D)) :=
    integrable_prod_finiteMeasurable hfm
      (fun st (v' : B ⊕ S → ℝ) => ∑ j ∈ st.MSELL, v' (Sum.inr j))
      (fun st => integrable_finsetSum _ (fun j _ => coord_integrable D hDi (Sum.inr j)))
  have hcombine_sellers :
      ∫ w, ∑ j ∈ Finset.univ \ (run1 M D rkB rkS w.1).MSELL, w.2 (Sum.inr j)
        ∂((Measure.pi D).prod (Measure.pi D)) +
      ∫ w, ∑ j ∈ (run1 M D rkB rkS w.1).MSELL, w.2 (Sum.inr j)
        ∂((Measure.pi D).prod (Measure.pi D)) =
      ∫ v, ∑ j : S, v (Sum.inr j) ∂(Measure.pi D) := by
    rw [← integral_add hint_sdiff hint_msell]
    have heq : (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
        (∑ j ∈ Finset.univ \ (run1 M D rkB rkS w.1).MSELL, w.2 (Sum.inr j)) +
        (∑ j ∈ (run1 M D rkB rkS w.1).MSELL, w.2 (Sum.inr j))) =
        fun w => ∑ j : S, w.2 (Sum.inr j) := by
      funext w
      exact Finset.sum_sdiff (Finset.subset_univ _)
    rw [heq]
    have hint_allS : Integrable (fun v : B ⊕ S → ℝ => ∑ j : S, v (Sum.inr j)) (Measure.pi D) :=
      integrable_finsetSum Finset.univ (fun j _ => coord_integrable D hDi (Sum.inr j))
    rw [integral_prod _ (hint_allS.comp_snd (Measure.pi D))]
    simp [integral_const, probReal_univ]
  have hopt_le : ∫ v, opt M v ∂(Measure.pi D) ≤
      ∫ v, optB M (fun k => v (Sum.inl k)) ∅ (Fintype.card S) ∂(Measure.pi D) +
      ∫ v, ∑ j : S, v (Sum.inr j) ∂(Measure.pi D) := by
    have hint_optB := optB_integrable M D hDi ∅ (Fintype.card S)
    have hint_allS : Integrable (fun v : B ⊕ S → ℝ => ∑ j : S, v (Sum.inr j)) (Measure.pi D) :=
      integrable_finsetSum Finset.univ (fun j _ => coord_integrable D hDi (Sum.inr j))
    rw [← integral_add hint_optB hint_allS]
    refine integral_mono_ae (opt_integrable M D hDi) (hint_optB.add hint_allS) ?_
    filter_upwards [ae_nonneg_all D hD0] with v hv
    exact opt_le_optB_add_sellers M v hv
  linarith [hbase, hineq4, hineq5, hsum_welf, hcombine_sellers, hopt_le]
