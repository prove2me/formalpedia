-- Prove2me | solution 1 for TwoSidedPI.lemma_4_ineq_5
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T20:51:18.488387+00:00
-- url     : https://prove2.me/submissions/aa57ac06-18a3-45cb-b4de-3939b28ff77c

import Mathlib
import Definitions.hex_66.hex_71.Def_TwoSidedPI_OptB
import Definitions.hex_52.hex_98.Def_TwoSidedPI_Prices
import Definitions.hex_ce.hex_af.Def_TwoSidedPI_Outcome
import Definitions.hex_95.hex_6a.Def_TwoSidedPI_Algorithm1
import Theorems.hex_dd.hex_7f.Thm_TwoSidedPI_lemma_7
import Theorems.hex_d8.hex_35.Thm_TwoSidedPI_lemma_8

open MeasureTheory TwoSidedPI

namespace TwoSidedPI_Lemma4Ineq5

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

lemma pickSeller_min {B S : Type*} (D : B ⊕ S → Measure ℝ) (rkS : S → ℕ)
    (T : Finset S) (h : T.Nonempty) {j' : S} (hj' : j' ∈ T) :
    toLex (thrS D (pickSeller D rkS T h), rkS (pickSeller D rkS T h)) ≤
      toLex (thrS D j', rkS j') :=
  (Classical.choose_spec (T.exists_min_image (fun j => toLex (thrS D j, rkS j)) h)).2 j' hj'

lemma thrS_pickSeller_le {B S : Type*} (D : B ⊕ S → Measure ℝ) (rkS : S → ℕ)
    (T : Finset S) (h : T.Nonempty) {j' : S} (hj' : j' ∈ T) :
    thrS D (pickSeller D rkS T h) ≤ thrS D j' := by
  rcases Prod.Lex.le_iff.mp (pickSeller_min D rkS T h hj') with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

lemma pickBuyer_mem {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ)
    (AB : Finset B) (r : ℕ) (T : Finset B) (h : T.Nonempty) :
    pickBuyer M D rkB AB r T h ∈ T :=
  (Classical.choose_spec (T.exists_max_image (fun i => toLex (thrB M D AB r i, rkB i)) h)).1

/-! ### Measure-theoretic helpers and coordinate-swap invariance -/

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

lemma optB_measurable {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S]
    (M : Matroid B) (Y : Finset B) (r : ℕ) :
    Measurable (fun v : B ⊕ S → ℝ => optB M (fun k => v (Sum.inl k)) Y r) := by
  unfold optB
  classical
  set F := Finset.univ.filter
    (fun B' : Finset B => Disjoint B' Y ∧ M.Indep ↑(B' ∪ Y) ∧ (B' ∪ Y).card ≤ r)
  by_cases hF : F.Nonempty
  · simp only [dif_pos hF]
    have hsum_meas : ∀ B' : Finset B,
        Measurable (fun v : B ⊕ S → ℝ => ∑ k ∈ B', v (Sum.inl k)) := fun B' =>
      Finset.measurable_sum B' (fun k _ => measurable_pi_apply (Sum.inl k))
    have hm : ∀ (T : Finset (Finset B)) (hT : T.Nonempty),
        Measurable (fun v : B ⊕ S → ℝ => T.sup' hT (fun B' => ∑ k ∈ B', v (Sum.inl k))) := by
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
          exact (hsum_meas B').sup (ih hT')
        · have hT0 : T' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT'
          subst hT0
          simpa using hsum_meas B'
    exact hm F hF
  · simp only [dif_neg hF]
    exact measurable_const

lemma optB_integrable {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hDi : ∀ a, Integrable id (D a)) (Y : Finset B) (r : ℕ) :
    Integrable (fun v : B ⊕ S → ℝ => optB M (fun k => v (Sum.inl k)) Y r) (Measure.pi D) := by
  have hcoord := coord_integrable D hDi
  have hmeas : AEStronglyMeasurable
      (fun v : B ⊕ S → ℝ => optB M (fun k => v (Sum.inl k)) Y r) (Measure.pi D) :=
    (optB_measurable (S := S) M Y r).aestronglyMeasurable
  have hbound_int : Integrable (fun v : B ⊕ S → ℝ => ∑ k : B, ‖v (Sum.inl k)‖) (Measure.pi D) :=
    integrable_finsetSum Finset.univ (fun k _ => (hcoord (Sum.inl k)).norm)
  refine hbound_int.mono' hmeas (Filter.Eventually.of_forall (fun v => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (optB_nonneg M _ Y r)]
  unfold optB
  classical
  set F := Finset.univ.filter
    (fun B' : Finset B => Disjoint B' Y ∧ M.Indep ↑(B' ∪ Y) ∧ (B' ∪ Y).card ≤ r)
  by_cases hF : F.Nonempty
  · rw [dif_pos hF]
    refine Finset.sup'_le hF _ (fun B' _ => ?_)
    calc ∑ k ∈ B', v (Sum.inl k)
        ≤ ∑ k ∈ B', |v (Sum.inl k)| := Finset.sum_le_sum (fun k _ => le_abs_self _)
      _ ≤ ∑ k : B, |v (Sum.inl k)| := Finset.sum_le_univ_sum_of_nonneg (fun k => abs_nonneg _)
      _ = ∑ k : B, ‖v (Sum.inl k)‖ := by simp [Real.norm_eq_abs]
  · rw [dif_neg hF]
    exact Finset.sum_nonneg (fun k _ => norm_nonneg _)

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
      · intro h; exact ⟨fun a => h (Sum.inl a), fun a => h (Sum.inr a)⟩
      · rintro ⟨h1, h2⟩ x; cases x with | inl a => exact h1 a | inr a => exact h2 a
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

/-! ### Surplus helpers -/

lemma surplus_nonneg (x : ℝ) (P : WithTop ℝ) : 0 ≤ surplus x P := by
  unfold surplus
  split_ifs
  · exact le_refl 0
  · exact le_max_right _ _

lemma surplus_antitone {x : ℝ} {P₁ P₂ : WithTop ℝ} (h : P₁ ≤ P₂) :
    surplus x P₂ ≤ surplus x P₁ := by
  unfold surplus
  by_cases h2 : P₂ = ⊤
  · rw [dif_pos h2]
    split_ifs
    · exact le_refl 0
    · exact le_max_right _ _
  · rw [dif_neg h2]
    have h1 : P₁ ≠ ⊤ := fun htop => h2 (top_unique (htop ▸ h))
    rw [dif_neg h1]
    have hle : P₁.untop h1 ≤ P₂.untop h2 := by
      rw [← WithTop.coe_le_coe, WithTop.coe_untop, WithTop.coe_untop]
      exact h
    exact max_le_max_right 0 (by linarith)

lemma surplus_coe (x p : ℝ) : surplus x (p : WithTop ℝ) = max (x - p) 0 := by
  unfold surplus
  have hne : (p : WithTop ℝ) ≠ ⊤ := WithTop.coe_ne_top
  rw [dif_neg hne, WithTop.untop_coe]

lemma integrable_surplus_const {B S : Type*} [Fintype B] [Fintype S]
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hDi : ∀ a, Integrable id (D a)) (i : B) (P : WithTop ℝ) :
    Integrable (fun v : B ⊕ S → ℝ => surplus (v (Sum.inl i)) P) (Measure.pi D) := by
  cases P with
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

/-! ### Measurable optimal buyer set `optBSet` -/

noncomputable def optBSet {B : Type*} [Fintype B] [DecidableEq B]
    (M : Matroid B) (u : B → ℝ) (AB : Finset B) (r : ℕ) : Finset B := by
  classical
  let F := Finset.univ.filter
    (fun B' : Finset B => Disjoint B' AB ∧ M.Indep ↑(B' ∪ AB) ∧ (B' ∪ AB).card ≤ r)
  exact (F.toList.find? (fun B' => decide (∑ k ∈ B', u k = optB M u AB r))).getD ∅

lemma optBSet_spec {B : Type*} [Fintype B] [DecidableEq B]
    (M : Matroid B) (u : B → ℝ) (AB : Finset B) (r : ℕ)
    (hind : M.Indep ↑AB) (hcard : AB.card ≤ r) :
    Disjoint (optBSet M u AB r) AB ∧
    M.Indep ↑((optBSet M u AB r) ∪ AB) ∧
    ((optBSet M u AB r) ∪ AB).card ≤ r ∧
    ∑ k ∈ optBSet M u AB r, u k = optB M u AB r := by
  unfold optBSet
  classical
  set F := Finset.univ.filter
    (fun B' : Finset B => Disjoint B' AB ∧ M.Indep ↑(B' ∪ AB) ∧ (B' ∪ AB).card ≤ r)
  have hmem0 : (∅ : Finset B) ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_left _, ?_, ?_⟩
    · simpa using hind
    · simpa using hcard
  have hF : F.Nonempty := ⟨∅, hmem0⟩
  have ⟨B0, hB0F, hB0eq⟩ := Finset.exists_mem_eq_sup' hF (fun B' => ∑ k ∈ B', u k)
  have hopt : optB M u AB r = F.sup' hF (fun B' => ∑ k ∈ B', u k) := by
    unfold optB
    classical
    rw [dif_pos hF]
  have hB0val : ∑ k ∈ B0, u k = optB M u AB r := by rw [hopt, hB0eq]
  cases hfind : F.toList.find? (fun B' => decide (∑ k ∈ B', u k = optB M u AB r)) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind B0 (Finset.mem_toList.mpr hB0F)
    simp [hB0val] at hnone
  | some Bstar =>
    dsimp only
    rw [hfind]
    simp only [Option.getD_some]
    have hmemL := List.mem_of_find?_eq_some hfind
    have hmemF := Finset.mem_toList.mp hmemL
    have hprop := (Finset.mem_filter.mp hmemF).2
    have hsum : ∑ k ∈ Bstar, u k = optB M u AB r := by simpa using List.find?_some hfind
    exact ⟨hprop.1, hprop.2.1, hprop.2.2, hsum⟩

lemma measurableSet_mem_optBSet {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S]
    (M : Matroid B) (AB : Finset B) (r : ℕ) (i : B) :
    MeasurableSet {v : B ⊕ S → ℝ | i ∈ optBSet M (fun k => v (Sum.inl k)) AB r} := by
  classical
  have hpred : ∀ C : Finset B,
      MeasurableSet {v : B ⊕ S → ℝ | ∑ k ∈ C, v (Sum.inl k) = optB M (fun k => v (Sum.inl k)) AB r} := by
    intro C
    exact measurableSet_eq_fun
      (Finset.measurable_sum C (fun k _ => measurable_pi_apply (Sum.inl k)))
      (optB_measurable (S := S) M AB r)
  have hlist : ∀ L : List (Finset B),
      MeasurableSet {v : B ⊕ S → ℝ | i ∈ (L.find? (fun C =>
        decide (∑ k ∈ C, v (Sum.inl k) = optB M (fun k => v (Sum.inl k)) AB r))).getD ∅} := by
    intro L
    induction L with
    | nil =>
      simp
    | cons C Cs ih =>
      have heq : {v : B ⊕ S → ℝ | i ∈ ((C :: Cs).find? (fun D =>
            decide (∑ k ∈ D, v (Sum.inl k) = optB M (fun k => v (Sum.inl k)) AB r))).getD ∅} =
          ({v | ∑ k ∈ C, v (Sum.inl k) = optB M (fun k => v (Sum.inl k)) AB r} ∩ {v | i ∈ C}) ∪
          ({v | ∑ k ∈ C, v (Sum.inl k) = optB M (fun k => v (Sum.inl k)) AB r}ᶜ ∩
            {v | i ∈ (Cs.find? (fun D =>
              decide (∑ k ∈ D, v (Sum.inl k) = optB M (fun k => v (Sum.inl k)) AB r))).getD ∅}) := by
        ext v
        simp only [List.find?_cons, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
        by_cases hC : ∑ k ∈ C, v (Sum.inl k) = optB M (fun k => v (Sum.inl k)) AB r
        · simp [hC]
        · simp [hC]
      rw [heq]
      exact ((hpred C).inter (MeasurableSet.const _)).union ((hpred C).compl.inter ih)
  unfold optBSet
  classical
  exact hlist _

/-! ### Buyer invariants, halting, and independence from `v_i` -/

def pbOf {B S : Type*} [DecidableEq B] (st : State B S) (i : B) : WithTop ℝ :=
  match st.log.find? (fun o => decide (o.buyer = i ∧ o.response ≠ Response.keep)) with
  | some o => (o.price : WithTop ℝ)
  | none => ⊤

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
  | none =>
    rw [find?_append_of_none hfind]
    simp [h]
  | some o =>
    rw [find?_append_of_some hfind]

structure BuyerInv {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (st : State B S) : Prop where
  disjB : Disjoint st.AB st.MBUY
  indep : M.Indep ↑st.AB
  cardEq : st.AB.card + st.MSELL.card = st.r
  noOfferInMbuy : ∀ o ∈ st.log, o.response ≠ Response.keep → o.buyer ∉ st.MBUY
  pbLeMin : ∀ i : B, i ∉ st.AB → i ∉ st.MBUY →
    pbOf st i ≤ st.MSELL.inf (fun j => price M D st.AB st.r i j)

lemma buyerInv_init {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) :
    BuyerInv M D (State.init B S) where
  disjB := Finset.disjoint_empty_left _
  indep := by simp [State.init]
  cardEq := by simp [State.init]
  noOfferInMbuy := by intro o ho; simp [State.init] at ho
  pbLeMin := by intro i _ hiM; simp [State.init] at hiM

lemma buyerInv_step {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (hE : M.E = Set.univ)
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) (hDi : ∀ a, Integrable id (D a))
    (rkB : B → ℕ) (rkS : S → ℕ) (v : B ⊕ S → ℝ) (st : State B S)
    (h : BuyerInv M D st) :
    BuyerInv M D (step M D rkB rkS v st) := by
  by_cases hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty
  · set j := pickSeller D rkS st.MSELL hne.2
    set i := pickBuyer M D rkB st.AB st.r st.MBUY hne.1
    set p := priceReal M D st.AB st.r i j
    have hjM : j ∈ st.MSELL := pickSeller_mem D rkS st.MSELL hne.2
    have hiM : i ∈ st.MBUY := pickBuyer_mem M D rkB st.AB st.r st.MBUY hne.1
    have hiAB : i ∉ st.AB := fun hi => Finset.disjoint_left.mp h.disjB hi hiM
    by_cases hcan : CanAdd M st.AB st.r i
    · by_cases hkeep : p < v (Sum.inr j)
      · rw [step_of_keep M D rkB rkS v st hne rfl rfl rfl hcan hkeep]
        refine ⟨h.disjB, h.indep, ?_, ?_, ?_⟩
        · dsimp only
          have hpos : 1 ≤ st.MSELL.card := Finset.card_pos.mpr hne.2
          have herase : (st.MSELL.erase j).card = st.MSELL.card - 1 := Finset.card_erase_of_mem hjM
          have hce := h.cardEq
          change st.AB.card + (st.MSELL.erase j).card = st.r - 1
          omega
        · intro o ho hresp
          simp only [List.mem_append, List.mem_singleton] at ho
          rcases ho with ho | rfl
          · exact h.noOfferInMbuy o ho hresp
          · exact absurd rfl hresp
        · intro k hkAB hkM
          dsimp only at hkAB hkM ⊢
          rw [pbOf_log_append_other st _ i k j p Response.keep rfl (by simp)]
          exact le_trans (h.pbLeMin k hkAB hkM)
            (lemma_7 M hE D hD0 hDi k st.MSELL (st.MSELL.erase j) (Finset.erase_subset j _)
              st.AB st.AB st.r (st.r - 1) (Finset.Subset.refl _) (Nat.sub_le _ _) hkAB)
      · by_cases htrade : p < v (Sum.inl i)
        · rw [step_of_trade M D rkB rkS v st hne rfl rfl rfl hcan hkeep htrade]
          refine ⟨?_, hcan.1, ?_, ?_, ?_⟩
          · rw [Finset.disjoint_insert_left]
            exact ⟨Finset.notMem_erase i _, Finset.disjoint_of_subset_right (Finset.erase_subset i _) h.disjB⟩
          · dsimp only
            have hpos : 1 ≤ st.MSELL.card := Finset.card_pos.mpr hne.2
            have hins : (insert i st.AB).card = st.AB.card + 1 := Finset.card_insert_of_notMem hiAB
            have herase : (st.MSELL.erase j).card = st.MSELL.card - 1 := Finset.card_erase_of_mem hjM
            have hce := h.cardEq
            change (insert i st.AB).card + (st.MSELL.erase j).card = st.r
            omega
          · intro o ho hresp
            simp only [List.mem_append, List.mem_singleton] at ho
            rcases ho with ho | rfl
            · exact fun hm => h.noOfferInMbuy o ho hresp (Finset.mem_of_mem_erase hm)
            · exact Finset.notMem_erase i _
          · intro k hkAB hkM
            dsimp only at hkAB hkM ⊢
            have hki : k ≠ i := fun heq => hkAB (heq ▸ Finset.mem_insert_self i st.AB)
            have hkAB0 : k ∉ st.AB := fun hm => hkAB (Finset.mem_insert_of_mem hm)
            have hkM0 : k ∉ st.MBUY := fun hm => hkM (Finset.mem_erase.mpr ⟨hki, hm⟩)
            rw [pbOf_log_append_other st _ i k j p Response.trade rfl (by simp [Ne.symm hki])]
            exact le_trans (h.pbLeMin k hkAB0 hkM0)
              (lemma_7 M hE D hD0 hDi k st.MSELL (st.MSELL.erase j) (Finset.erase_subset j _)
                st.AB (insert i st.AB) st.r st.r (Finset.subset_insert i _) (le_refl _) hkAB)
        · rw [step_of_decline M D rkB rkS v st hne rfl rfl rfl hcan hkeep htrade]
          refine ⟨Finset.disjoint_of_subset_right (Finset.erase_subset i _) h.disjB,
            h.indep, h.cardEq, ?_, ?_⟩
          · intro o ho hresp
            simp only [List.mem_append, List.mem_singleton] at ho
            rcases ho with ho | rfl
            · exact fun hm => h.noOfferInMbuy o ho hresp (Finset.mem_of_mem_erase hm)
            · exact Finset.notMem_erase i _
          · intro k hkAB hkM
            dsimp only at hkAB hkM ⊢
            by_cases hki : k = i
            · subst hki
              have hnone : st.log.find? (fun o => decide (o.buyer = i ∧ o.response ≠ Response.keep)) = none := by
                rw [List.find?_eq_none]
                intro o ho
                simp only [decide_eq_true_eq, not_and]
                intro hbi hresp
                exact h.noOfferInMbuy o ho hresp (hbi ▸ hiM)
              have hpb : pbOf
                  { st with MBUY := st.MBUY.erase i,
                            log := st.log ++ [Offer.mk i j p Response.decline] } i = (p : WithTop ℝ) := by
                unfold pbOf
                dsimp only
                rw [find?_append_of_none hnone]
                simp
              change pbOf { st with MBUY := st.MBUY.erase i, log := st.log ++ [Offer.mk i j p Response.decline] } i ≤ _
              rw [hpb]
              refine Finset.le_inf (fun j' hj' => ?_)
              unfold price
              classical
              rw [if_pos hcan, WithTop.coe_le_coe]
              unfold priceReal
              have hp_eq : p = (1 / 3 : ℝ) * (thrBReal M D st.AB st.r i + thrS D (pickSeller D rkS st.MSELL hne.2)) := rfl
              have hle := thrS_pickSeller_le D rkS st.MSELL hne.2 hj'
              linarith
            · have hkM0 : k ∉ st.MBUY := fun hm => hkM (Finset.mem_erase.mpr ⟨hki, hm⟩)
              rw [pbOf_log_append_other st _ i k j p Response.decline rfl (by simp [Ne.symm hki])]
              exact h.pbLeMin k hkAB hkM0
    · rw [step_of_not_canAdd M D rkB rkS v st hne rfl hcan]
      refine ⟨Finset.disjoint_of_subset_right (Finset.erase_subset i _) h.disjB,
        h.indep, h.cardEq, ?_, ?_⟩
      · intro o ho hresp hm
        exact h.noOfferInMbuy o ho hresp (Finset.mem_of_mem_erase hm)
      · intro k hkAB hkM
        dsimp only at hkAB hkM ⊢
        by_cases hki : k = i
        · subst hki
          have hinf : st.MSELL.inf (fun j' => price M D st.AB st.r i j') = ⊤ := by
            refine top_unique (Finset.le_inf (fun j' _ => ?_))
            unfold price
            classical
            rw [if_neg hcan]
          rw [hinf]
          exact le_top
        · have hkM0 : k ∉ st.MBUY := fun hm => hkM (Finset.mem_erase.mpr ⟨hki, hm⟩)
          exact h.pbLeMin k hkAB hkM0
  · rw [step_of_not_nonempty M D rkB rkS v st hne]
    exact h

lemma buyerInv_run1 {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (hE : M.E = Set.univ)
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) (hDi : ∀ a, Integrable id (D a))
    (rkB : B → ℕ) (rkS : S → ℕ) (v : B ⊕ S → ℝ) :
    BuyerInv M D (run1 M D rkB rkS v) := by
  have hiter : ∀ n : ℕ, BuyerInv M D ((step M D rkB rkS v)^[n] (State.init B S)) := by
    intro n
    induction n with
    | zero => exact buyerInv_init M D
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact buyerInv_step M hE D hD0 hDi rkB rkS v _ ih
  exact hiter (Fintype.card B + Fintype.card S)

lemma run1_halted {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ) (v : B ⊕ S → ℝ) :
    (run1 M D rkB rkS v).MBUY = ∅ ∨ (run1 M D rkB rkS v).MSELL = ∅ := by
  have hiter : ∀ n : ℕ,
      let st := (step M D rkB rkS v)^[n] (State.init B S)
      st.MBUY.card + st.MSELL.card + n ≤ Fintype.card B + Fintype.card S ∨
      st.MBUY = ∅ ∨ st.MSELL = ∅ := by
    intro n
    induction n with
    | zero =>
      left
      simp [State.init]
    | succ k ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply']
      set st := (step M D rkB rkS v)^[k] (State.init B S)
      by_cases hne : st.MBUY.Nonempty ∧ st.MSELL.Nonempty
      · rcases ih with hcard | h1 | h2
        · set j := pickSeller D rkS st.MSELL hne.2
          set i := pickBuyer M D rkB st.AB st.r st.MBUY hne.1
          have hjM : j ∈ st.MSELL := pickSeller_mem D rkS st.MSELL hne.2
          have hiM : i ∈ st.MBUY := pickBuyer_mem M D rkB st.AB st.r st.MBUY hne.1
          have hposB : 1 ≤ st.MBUY.card := Finset.card_pos.mpr hne.1
          have hposS : 1 ≤ st.MSELL.card := Finset.card_pos.mpr hne.2
          have heraseB : (st.MBUY.erase i).card = st.MBUY.card - 1 := Finset.card_erase_of_mem hiM
          have heraseS : (st.MSELL.erase j).card = st.MSELL.card - 1 := Finset.card_erase_of_mem hjM
          left
          by_cases hcan : CanAdd M st.AB st.r i
          · set p := priceReal M D st.AB st.r i j
            by_cases hk : p < v (Sum.inr j)
            · rw [step_of_keep M D rkB rkS v st hne rfl rfl rfl hcan hk]
              change st.MBUY.card + (st.MSELL.erase j).card + (k + 1) ≤ _; omega
            · by_cases ht : p < v (Sum.inl i)
              · rw [step_of_trade M D rkB rkS v st hne rfl rfl rfl hcan hk ht]
                change (st.MBUY.erase i).card + (st.MSELL.erase j).card + (k + 1) ≤ _; omega
              · rw [step_of_decline M D rkB rkS v st hne rfl rfl rfl hcan hk ht]
                change (st.MBUY.erase i).card + st.MSELL.card + (k + 1) ≤ _; omega
          · rw [step_of_not_canAdd M D rkB rkS v st hne rfl hcan]
            change (st.MBUY.erase i).card + st.MSELL.card + (k + 1) ≤ _; omega
        · exact absurd h1 (Finset.nonempty_iff_ne_empty.mp hne.1)
        · exact absurd h2 (Finset.nonempty_iff_ne_empty.mp hne.2)
      · rw [step_of_not_nonempty M D rkB rkS v st hne]
        right
        by_cases hB : st.MBUY.Nonempty
        · right; exact Finset.not_nonempty_iff_eq_empty.mp (fun hS => hne ⟨hB, hS⟩)
        · left; exact Finset.not_nonempty_iff_eq_empty.mp hB
  rcases hiter (Fintype.card B + Fintype.card S) with hcard | h1 | h2
  · left
    have h0 : (run1 M D rkB rkS v).MBUY.card = 0 := by unfold run1; omega
    exact Finset.card_eq_zero.mp h0
  · exact Or.inl h1
  · exact Or.inr h2

lemma pb_le_min_run1 {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (hE : M.E = Set.univ)
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) (hDi : ∀ a, Integrable id (D a))
    (rkB : B → ℕ) (rkS : S → ℕ) (v : B ⊕ S → ℝ) (i : B)
    (hi : i ∉ (run1 M D rkB rkS v).AB) :
    PB M D rkB rkS v i ≤
      (run1 M D rkB rkS v).MSELL.inf (fun j =>
        price M D (run1 M D rkB rkS v).AB (run1 M D rkB rkS v).r i j) := by
  rcases run1_halted M D rkB rkS v with hB | hS
  · exact (buyerInv_run1 M hE D hD0 hDi rkB rkS v).pbLeMin i hi (by rw [hB]; simp)
  · rw [hS]; simp

lemma pb_update_buyer {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (D : B ⊕ S → Measure ℝ) (rkB : B → ℕ) (rkS : S → ℕ)
    (v : B ⊕ S → ℝ) (i : B) (y : ℝ) :
    PB M D rkB rkS v i = PB M D rkB rkS (Function.update v (Sum.inl i) y) i := by
  set v' := Function.update v (Sum.inl i) y
  have hiter : ∀ n : ℕ,
      let st1 := (step M D rkB rkS v)^[n] (State.init B S)
      let st2 := (step M D rkB rkS v')^[n] (State.init B S)
      (st1 = st2 ∧ ∀ o ∈ st1.log, o.buyer = i → o.response = Response.keep) ∨
      (∃ o1 o2, st1.log.find? (fun o => decide (o.buyer = i ∧ o.response ≠ Response.keep)) = some o1 ∧
                st2.log.find? (fun o => decide (o.buyer = i ∧ o.response ≠ Response.keep)) = some o2 ∧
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
            have hvj : v' (Sum.inr j0) = v (Sum.inr j0) :=
              Function.update_of_ne (by simp) y v
            by_cases hk : p0 < v (Sum.inr j0)
            · have hk' : p0 < v' (Sum.inr j0) := hvj ▸ hk
              left
              rw [step_of_keep M D rkB rkS v st1 hne rfl rfl rfl hcan hk,
                  step_of_keep M D rkB rkS v' st1 hne rfl rfl rfl hcan hk']
              refine ⟨rfl, fun o ho hbi => ?_⟩
              simp only [List.mem_append, List.mem_singleton] at ho
              rcases ho with ho | rfl
              · exact hno o ho hbi
              · rfl
            · have hk' : ¬ p0 < v' (Sum.inr j0) := hvj ▸ hk
              by_cases hi0 : i0 = i
              · right
                have hnone : st1.log.find? (fun o => decide (o.buyer = i ∧ o.response ≠ Response.keep)) = none := by
                  rw [List.find?_eq_none]
                  intro o ho
                  simp only [decide_eq_true_eq, not_and]
                  intro hbi hresp
                  exact hresp (hno o ho hbi)
                have hstep_find : ∀ (b : B ⊕ S → ℝ), ¬ p0 < b (Sum.inr j0) →
                    ∃ o, (step M D rkB rkS b st1).log.find?
                        (fun o => decide (o.buyer = i ∧ o.response ≠ Response.keep)) = some o ∧
                      o.price = p0 := by
                  intro b hkb
                  have hi0' : pickBuyer M D rkB st1.AB st1.r st1.MBUY hne.1 = i := hi0
                  by_cases ht : p0 < b (Sum.inl i0)
                  · rw [step_of_trade M D rkB rkS b st1 hne rfl rfl rfl hcan hkb ht]
                    refine ⟨Offer.mk i0 j0 p0 Response.trade, ?_, rfl⟩
                    dsimp only; rw [find?_append_of_none hnone]
                    simp [hi0', i0, j0, p0]
                  · rw [step_of_decline M D rkB rkS b st1 hne rfl rfl rfl hcan hkb ht]
                    refine ⟨Offer.mk i0 j0 p0 Response.decline, ?_, rfl⟩
                    dsimp only; rw [find?_append_of_none hnone]
                    simp [hi0', i0, j0, p0]
                rcases hstep_find v hk with ⟨o1, ho1, hp1⟩
                rcases hstep_find v' hk' with ⟨o2, ho2, hp2⟩
                exact ⟨o1, o2, ho1, ho2, hp1.trans hp2.symm⟩
              · left
                have hvi : v' (Sum.inl i0) = v (Sum.inl i0) :=
                  Function.update_of_ne (fun h => hi0 (Sum.inl.inj h)) y v
                by_cases ht : p0 < v (Sum.inl i0)
                · have ht' : p0 < v' (Sum.inl i0) := hvi ▸ ht
                  rw [step_of_trade M D rkB rkS v st1 hne rfl rfl rfl hcan hk ht,
                      step_of_trade M D rkB rkS v' st1 hne rfl rfl rfl hcan hk' ht']
                  refine ⟨rfl, fun o ho hbi => ?_⟩
                  simp only [List.mem_append, List.mem_singleton] at ho
                  rcases ho with ho | rfl
                  · exact hno o ho hbi
                  · exact absurd hbi hi0
                · have ht' : ¬ p0 < v' (Sum.inl i0) := hvi ▸ ht
                  rw [step_of_decline M D rkB rkS v st1 hne rfl rfl rfl hcan hk ht,
                      step_of_decline M D rkB rkS v' st1 hne rfl rfl rfl hcan hk' ht']
                  refine ⟨rfl, fun o ho hbi => ?_⟩
                  simp only [List.mem_append, List.mem_singleton] at ho
                  rcases ho with ho | rfl
                  · exact hno o ho hbi
                  · exact absurd hbi hi0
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
  · unfold PB run1; rw [hst]
  · unfold PB run1; rw [h1, h2]; simp [hp]

/-! ### Pointwise buyer surplus lower bound on `optBSet` -/

lemma sum_surplus_optBSet_ge {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (hE : M.E = Set.univ)
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) (hDi : ∀ a, Integrable id (D a))
    (rkB : B → ℕ) (rkS : S → ℕ) (v v' : B ⊕ S → ℝ) :
    ∑ i ∈ optBSet M (fun k => v' (Sum.inl k)) (run1 M D rkB rkS v).AB (run1 M D rkB rkS v).r,
      surplus (v' (Sum.inl i))
        ((run1 M D rkB rkS v).MSELL.inf (fun j =>
          price M D (run1 M D rkB rkS v).AB (run1 M D rkB rkS v).r i j)) ≥
    optB M (fun k => v' (Sum.inl k)) (run1 M D rkB rkS v).AB (run1 M D rkB rkS v).r
    - (1 / 3 : ℝ) * ∫ u, optB M (fun k => u (Sum.inl k)) (run1 M D rkB rkS v).AB
        (run1 M D rkB rkS v).r ∂(Measure.pi D)
    - (1 / 3 : ℝ) * ∑ j ∈ (run1 M D rkB rkS v).MSELL, thrS D j := by
  set st := run1 M D rkB rkS v
  have hinv := buyerInv_run1 M hE D hD0 hDi rkB rkS v
  have hce : st.AB.card + st.MSELL.card = st.r := hinv.cardEq
  have hcardAB : st.AB.card ≤ st.r := by omega
  set V := optBSet M (fun k => v' (Sum.inl k)) st.AB st.r
  have ⟨hdisj, hind, hcard, hsumV⟩ := optBSet_spec M (fun k => v' (Sum.inl k)) st.AB st.r hinv.indep hcardAB
  have hVcard_le : V.card ≤ st.MSELL.card := by
    have hu : (V ∪ st.AB).card = V.card + st.AB.card := Finset.card_union_of_disjoint hdisj
    have hcard' : (V ∪ st.AB).card ≤ st.r := hcard
    omega
  by_cases hVne : V.Nonempty
  · have hSne : st.MSELL.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hVne) hVcard_le)
    set mS : ℝ := st.MSELL.inf' hSne (thrS D)
    have hcan : ∀ i ∈ V, CanAdd M st.AB st.r i := by
      intro i hi
      have hsub : insert i st.AB ⊆ V ∪ st.AB :=
        Finset.insert_subset (Finset.mem_union_left st.AB hi) Finset.subset_union_right
      exact ⟨hind.subset (Finset.coe_subset.mpr hsub), le_trans (Finset.card_le_card hsub) hcard⟩
    have hinf_eq : ∀ i ∈ V,
        st.MSELL.inf (fun j => price M D st.AB st.r i j) =
        (((1 / 3 : ℝ) * (thrBReal M D st.AB st.r i + mS) : ℝ) : WithTop ℝ) := by
      intro i hi
      apply le_antisymm
      · rcases Finset.exists_mem_eq_inf' hSne (thrS D) with ⟨j0, hj0, hmS⟩
        have hle := Finset.inf_le (f := fun j => price M D st.AB st.r i j) hj0
        have hpr : price M D st.AB st.r i j0 =
            (((1 / 3 : ℝ) * (thrBReal M D st.AB st.r i + mS) : ℝ) : WithTop ℝ) := by
          unfold price
          classical
          rw [if_pos (hcan i hi)]
          unfold priceReal
          rw [← hmS]
        rwa [hpr] at hle
      · refine Finset.le_inf (fun j hj => ?_)
        unfold price
        classical
        rw [if_pos (hcan i hi), WithTop.coe_le_coe]
        unfold priceReal
        have hjle : mS ≤ thrS D j := Finset.inf'_le (thrS D) hj
        linarith
    have hsurp_ge : ∑ i ∈ V, surplus (v' (Sum.inl i)) (st.MSELL.inf (fun j => price M D st.AB st.r i j)) ≥
        ∑ i ∈ V, v' (Sum.inl i) -
        (1 / 3 : ℝ) * ∑ i ∈ V, thrBReal M D st.AB st.r i -
        (1 / 3 : ℝ) * (V.card : ℝ) * mS := by
      have h1 : ∀ i ∈ V, surplus (v' (Sum.inl i)) (st.MSELL.inf (fun j => price M D st.AB st.r i j)) ≥
          v' (Sum.inl i) - (1 / 3 : ℝ) * thrBReal M D st.AB st.r i - (1 / 3 : ℝ) * mS := by
        intro i hi
        rw [hinf_eq i hi, surplus_coe]
        have hle := le_max_left (v' (Sum.inl i) - (1 / 3 : ℝ) * (thrBReal M D st.AB st.r i + mS)) 0
        linarith
      have hsum := Finset.sum_le_sum h1
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
      linarith
    have hthrB_sum : ∑ i ∈ V, thrBReal M D st.AB st.r i ≤
        ∫ u, optB M (fun k => u (Sum.inl k)) st.AB st.r ∂(Measure.pi D) := by
      have hint_i : ∀ i ∈ V, Integrable (fun u : B ⊕ S → ℝ =>
          optB M (fun k => u (Sum.inl k)) st.AB st.r -
          optB M (fun k => u (Sum.inl k)) (insert i st.AB) st.r) (Measure.pi D) := fun i _ =>
        (optB_integrable M D hDi st.AB st.r).sub (optB_integrable M D hDi (insert i st.AB) st.r)
      have hsum_int : ∑ i ∈ V, thrBReal M D st.AB st.r i =
          ∫ u, ∑ i ∈ V, (optB M (fun k => u (Sum.inl k)) st.AB st.r -
            optB M (fun k => u (Sum.inl k)) (insert i st.AB) st.r) ∂(Measure.pi D) := by
        unfold thrBReal
        exact (integral_finsetSum V hint_i).symm
      rw [hsum_int]
      refine integral_mono_ae (integrable_finsetSum V hint_i) (optB_integrable M D hDi st.AB st.r) ?_
      filter_upwards [ae_nonneg_pi D hD0] with u hu
      have h8 := lemma_8 M hE (fun k => u (Sum.inl k)) hu st.r st.AB V hdisj.symm
        (by rw [Finset.union_comm]; exact hind) (by rw [Finset.union_comm]; exact hcard)
      have hcoe_sum : ∀ (T : Finset B) (f : B → ℝ),
          ∑ i ∈ T, ((f i : ℝ) : WithTop ℝ) = ((∑ i ∈ T, f i : ℝ) : WithTop ℝ) := by
        intro T f
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, ih, WithTop.coe_add]
      have hlhs : ∑ i ∈ V, thrPt M (fun k => u (Sum.inl k)) st.AB st.r i =
          ((∑ i ∈ V, (optB M (fun k => u (Sum.inl k)) st.AB st.r -
            optB M (fun k => u (Sum.inl k)) (insert i st.AB) st.r) : ℝ) : WithTop ℝ) := by
        rw [← hcoe_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        unfold thrPt
        classical
        rw [if_pos (hcan i hi)]
      rw [hlhs, WithTop.coe_le_coe] at h8
      exact h8
    have hmS_nn : 0 ≤ mS :=
      Finset.le_inf' hSne (thrS D) (fun j _ => thrS_nonneg D hD0 j)
    have hmS_le : (V.card : ℝ) * mS ≤ ∑ j ∈ st.MSELL, thrS D j := by
      calc (V.card : ℝ) * mS
          ≤ (st.MSELL.card : ℝ) * mS := by
            have hcast : (V.card : ℝ) ≤ (st.MSELL.card : ℝ) := Nat.cast_le.mpr hVcard_le
            exact mul_le_mul_of_nonneg_right hcast hmS_nn
        _ = ∑ _j ∈ st.MSELL, mS := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ st.MSELL, thrS D j := Finset.sum_le_sum (fun j hj => Finset.inf'_le (thrS D) hj)
    rw [hsumV] at hsurp_ge
    linarith
  · have hV0 : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hVne
    change ∑ k ∈ V, v' (Sum.inl k) = optB M (fun k => v' (Sum.inl k)) st.AB st.r at hsumV
    rw [hV0] at hsumV ⊢
    simp only [Finset.sum_empty] at hsumV ⊢
    have hopt_nn : 0 ≤ ∫ u, optB M (fun k => u (Sum.inl k)) st.AB st.r ∂(Measure.pi D) :=
      integral_nonneg (fun u => optB_nonneg M _ st.AB st.r)
    have hthr_nn : 0 ≤ ∑ j ∈ st.MSELL, thrS D j :=
      Finset.sum_nonneg (fun j _ => thrS_nonneg D hD0 j)
    linarith

end TwoSidedPI_Lemma4Ineq5

open TwoSidedPI_Lemma4Ineq5

theorem solution {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (M : Matroid B) (hE : M.E = Set.univ)
    (D : B ⊕ S → Measure ℝ) [∀ a, IsProbabilityMeasure (D a)]
    (hD0 : ∀ a, D a (Set.Iio 0) = 0) (hDi : ∀ a, Integrable id (D a))
    (rkB : B → ℕ) (hrkB : Function.Injective rkB) (rkS : S → ℕ) (hrkS : Function.Injective rkS) :
    ∑ i : B, ∫ v, surplus (v (Sum.inl i)) (PB M D rkB rkS v i) ∂(Measure.pi D) ≥
      (2 / 3 : ℝ) * ∫ w, optB M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB
          (run1 M D rkB rkS w.1).r ∂((Measure.pi D).prod (Measure.pi D))
      - (1 / 3 : ℝ) * ∫ w, ∑ j ∈ (run1 M D rkB rkS w.1).MSELL, w.2 (Sum.inr j)
          ∂((Measure.pi D).prod (Measure.pi D)) := by
  have hfm : IsFiniteMeasurable (run1 M D rkB rkS) := isFiniteMeasurable_run1 M D rkB rkS
  have hint_term : ∀ i : B, Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
      if i ∈ optBSet M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB (run1 M D rkB rkS w.1).r
      then surplus (w.2 (Sum.inl i))
        ((run1 M D rkB rkS w.1).MSELL.inf (fun j =>
          price M D (run1 M D rkB rkS w.1).AB (run1 M D rkB rkS w.1).r i j))
      else 0) ((Measure.pi D).prod (Measure.pi D)) := by
    intro i
    refine integrable_prod_finiteMeasurable hfm
      (fun st (v' : B ⊕ S → ℝ) => if i ∈ optBSet M (fun k => v' (Sum.inl k)) st.AB st.r then
        surplus (v' (Sum.inl i)) (st.MSELL.inf (fun j => price M D st.AB st.r i j)) else 0)
      (fun st => ?_)
    have heq : (fun v' : B ⊕ S → ℝ =>
        if i ∈ optBSet M (fun k => v' (Sum.inl k)) st.AB st.r then
          surplus (v' (Sum.inl i)) (st.MSELL.inf (fun j => price M D st.AB st.r i j)) else 0) =
        Set.indicator {v' | i ∈ optBSet M (fun k => v' (Sum.inl k)) st.AB st.r}
          (fun v' => surplus (v' (Sum.inl i)) (st.MSELL.inf (fun j => price M D st.AB st.r i j))) := by
      funext v'
      by_cases h : i ∈ optBSet M (fun k => v' (Sum.inl k)) st.AB st.r <;> simp [h]
    rw [heq]
    exact (integrable_surplus_const D hDi i _).indicator (measurableSet_mem_optBSet M st.AB st.r i)
  have hstep1 : ∀ i : B,
      ∫ v, surplus (v (Sum.inl i)) (PB M D rkB rkS v i) ∂(Measure.pi D) ≥
        ∫ w, (if i ∈ optBSet M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB (run1 M D rkB rkS w.1).r
          then surplus (w.2 (Sum.inl i))
            ((run1 M D rkB rkS w.1).MSELL.inf (fun j =>
              price M D (run1 M D rkB rkS w.1).AB (run1 M D rkB rkS w.1).r i j))
          else 0) ∂((Measure.pi D).prod (Measure.pi D)) := by
    intro i
    have hint_v : Integrable (fun v => surplus (v (Sum.inl i)) (PB M D rkB rkS v i)) (Measure.pi D) := by
      classical
      rcases hfm with ⟨T, hmem, hmeas⟩
      have heq : (fun v => surplus (v (Sum.inl i)) (PB M D rkB rkS v i)) =
          fun v => ∑ st ∈ T, Set.indicator {z | run1 M D rkB rkS z = st}
            (fun z => surplus (z (Sum.inl i)) (pbOf st i)) v := by
        funext v
        rw [Finset.sum_eq_single (run1 M D rkB rkS v)]
        · rw [Set.indicator_of_mem (show v ∈ {z | run1 M D rkB rkS z = run1 M D rkB rkS v} from rfl)]; rfl
        · intro st _ hne; exact Set.indicator_of_notMem (by simp [Ne.symm hne]) _
        · intro hnot; exact absurd (hmem v) hnot
      rw [heq]
      exact integrable_finsetSum T (fun st hst => (integrable_surplus_const D hDi i _).indicator (hmeas st hst))
    have hint_lhs : Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
        surplus (w.1 (Sum.inl i)) (PB M D rkB rkS w.1 i)) ((Measure.pi D).prod (Measure.pi D)) :=
      hint_v.comp_fst (Measure.pi D)
    have hmp := measurePreserving_swapCoord D (Sum.inl i)
    have hint_rhs_sw : Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
        if i ∈ optBSet M (fun k => (swapCoord (Sum.inl i) w).2 (Sum.inl k))
            (run1 M D rkB rkS (swapCoord (Sum.inl i) w).1).AB
            (run1 M D rkB rkS (swapCoord (Sum.inl i) w).1).r
        then surplus ((swapCoord (Sum.inl i) w).2 (Sum.inl i))
          ((run1 M D rkB rkS (swapCoord (Sum.inl i) w).1).MSELL.inf (fun j =>
            price M D (run1 M D rkB rkS (swapCoord (Sum.inl i) w).1).AB
              (run1 M D rkB rkS (swapCoord (Sum.inl i) w).1).r i j))
        else 0) ((Measure.pi D).prod (Measure.pi D)) :=
      hmp.integrable_comp_of_integrable (hint_term i)
    have hpt : ∀ w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ),
        (if i ∈ optBSet M (fun k => (swapCoord (Sum.inl i) w).2 (Sum.inl k))
            (run1 M D rkB rkS (swapCoord (Sum.inl i) w).1).AB
            (run1 M D rkB rkS (swapCoord (Sum.inl i) w).1).r
        then surplus ((swapCoord (Sum.inl i) w).2 (Sum.inl i))
          ((run1 M D rkB rkS (swapCoord (Sum.inl i) w).1).MSELL.inf (fun j =>
            price M D (run1 M D rkB rkS (swapCoord (Sum.inl i) w).1).AB
              (run1 M D rkB rkS (swapCoord (Sum.inl i) w).1).r i j))
        else 0) ≤ surplus (w.1 (Sum.inl i)) (PB M D rkB rkS w.1 i) := by
      intro w
      set sw := swapCoord (Sum.inl i) w
      by_cases hiV : i ∈ optBSet M (fun k => sw.2 (Sum.inl k)) (run1 M D rkB rkS sw.1).AB
          (run1 M D rkB rkS sw.1).r
      · rw [if_pos hiV]
        have hinv := buyerInv_run1 M hE D hD0 hDi rkB rkS sw.1
        have hcardAB : (run1 M D rkB rkS sw.1).AB.card ≤ (run1 M D rkB rkS sw.1).r := by
          have := hinv.cardEq; omega
        have hspec := optBSet_spec M (fun k => sw.2 (Sum.inl k))
          (run1 M D rkB rkS sw.1).AB (run1 M D rkB rkS sw.1).r hinv.indep hcardAB
        have hiAB : i ∉ (run1 M D rkB rkS sw.1).AB :=
          fun hmem => Finset.disjoint_left.mp hspec.1 hiV hmem
        have hcoord : sw.2 (Sum.inl i) = w.1 (Sum.inl i) := by simp [sw, swapCoord]
        have hpb_eq : PB M D rkB rkS w.1 i = PB M D rkB rkS sw.1 i := by
          dsimp only [sw, swapCoord]
          exact pb_update_buyer M D rkB rkS w.1 i (w.2 (Sum.inl i))
        have hpb_le : PB M D rkB rkS sw.1 i ≤
            (run1 M D rkB rkS sw.1).MSELL.inf (fun j =>
              price M D (run1 M D rkB rkS sw.1).AB (run1 M D rkB rkS sw.1).r i j) :=
          pb_le_min_run1 M hE D hD0 hDi rkB rkS sw.1 i hiAB
        rw [hcoord, hpb_eq]
        exact surplus_antitone hpb_le
      · rw [if_neg hiV]
        exact surplus_nonneg _ _
    have hmono := integral_mono hint_rhs_sw hint_lhs hpt
    have hlhs_eq : ∫ w, surplus (w.1 (Sum.inl i)) (PB M D rkB rkS w.1 i)
          ∂((Measure.pi D).prod (Measure.pi D)) =
        ∫ v, surplus (v (Sum.inl i)) (PB M D rkB rkS v i) ∂(Measure.pi D) := by
      rw [integral_prod _ hint_lhs]
      simp [integral_const, probReal_univ]
    have hrhs_eq : ∫ w, (if i ∈ optBSet M (fun k => (swapCoord (Sum.inl i) w).2 (Sum.inl k))
            (run1 M D rkB rkS (swapCoord (Sum.inl i) w).1).AB
            (run1 M D rkB rkS (swapCoord (Sum.inl i) w).1).r
        then surplus ((swapCoord (Sum.inl i) w).2 (Sum.inl i))
          ((run1 M D rkB rkS (swapCoord (Sum.inl i) w).1).MSELL.inf (fun j =>
            price M D (run1 M D rkB rkS (swapCoord (Sum.inl i) w).1).AB
              (run1 M D rkB rkS (swapCoord (Sum.inl i) w).1).r i j))
        else 0) ∂((Measure.pi D).prod (Measure.pi D)) =
      ∫ w, (if i ∈ optBSet M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB (run1 M D rkB rkS w.1).r
        then surplus (w.2 (Sum.inl i))
          ((run1 M D rkB rkS w.1).MSELL.inf (fun j =>
            price M D (run1 M D rkB rkS w.1).AB (run1 M D rkB rkS w.1).r i j))
        else 0) ∂((Measure.pi D).prod (Measure.pi D)) := by
      have hmap := hmp.map_eq
      have haesm : AEStronglyMeasurable
          (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
            if i ∈ optBSet M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB (run1 M D rkB rkS w.1).r
            then surplus (w.2 (Sum.inl i))
              ((run1 M D rkB rkS w.1).MSELL.inf (fun j =>
                price M D (run1 M D rkB rkS w.1).AB (run1 M D rkB rkS w.1).r i j))
            else 0)
          (((Measure.pi D).prod (Measure.pi D)).map (swapCoord (Sum.inl i))) := by
        rw [hmap]; exact (hint_term i).aestronglyMeasurable
      have him := integral_map hmp.measurable.aemeasurable haesm
      rw [hmap] at him
      exact him.symm
    linarith [hmono, hlhs_eq, hrhs_eq]
  have hsum1 : ∑ i : B, ∫ v, surplus (v (Sum.inl i)) (PB M D rkB rkS v i) ∂(Measure.pi D) ≥
      ∑ i : B, ∫ w, (if i ∈ optBSet M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB (run1 M D rkB rkS w.1).r
        then surplus (w.2 (Sum.inl i))
          ((run1 M D rkB rkS w.1).MSELL.inf (fun j =>
            price M D (run1 M D rkB rkS w.1).AB (run1 M D rkB rkS w.1).r i j))
        else 0) ∂((Measure.pi D).prod (Measure.pi D)) :=
    Finset.sum_le_sum (fun i _ => hstep1 i)
  rw [← integral_finsetSum Finset.univ (fun i _ => hint_term i)] at hsum1
  have hint_optB_prod : Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
      optB M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB (run1 M D rkB rkS w.1).r)
      ((Measure.pi D).prod (Measure.pi D)) :=
    integrable_prod_finiteMeasurable hfm
      (fun st (v' : B ⊕ S → ℝ) => optB M (fun k => v' (Sum.inl k)) st.AB st.r)
      (fun st => optB_integrable M D hDi st.AB st.r)
  have hint_optB_v : Integrable (fun v =>
      ∫ u, optB M (fun k => u (Sum.inl k)) (run1 M D rkB rkS v).AB
        (run1 M D rkB rkS v).r ∂(Measure.pi D)) (Measure.pi D) :=
    integrable_comp_finiteMeasurable hfm
      (fun st => ∫ u, optB M (fun k => u (Sum.inl k)) st.AB st.r ∂(Measure.pi D))
  have hint_optB_fst : Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
      ∫ u, optB M (fun k => u (Sum.inl k)) (run1 M D rkB rkS w.1).AB
        (run1 M D rkB rkS w.1).r ∂(Measure.pi D)) ((Measure.pi D).prod (Measure.pi D)) :=
    hint_optB_v.comp_fst (Measure.pi D)
  have hint_thr_v : Integrable (fun v =>
      ∑ j ∈ (run1 M D rkB rkS v).MSELL, thrS D j) (Measure.pi D) :=
    integrable_comp_finiteMeasurable hfm (fun st => ∑ j ∈ st.MSELL, thrS D j)
  have hint_thr_fst : Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
      ∑ j ∈ (run1 M D rkB rkS w.1).MSELL, thrS D j) ((Measure.pi D).prod (Measure.pi D)) :=
    hint_thr_v.comp_fst (Measure.pi D)
  have hint_sub1 : Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
      optB M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB (run1 M D rkB rkS w.1).r
        - (1 / 3 : ℝ) * ∫ u, optB M (fun k => u (Sum.inl k)) (run1 M D rkB rkS w.1).AB
            (run1 M D rkB rkS w.1).r ∂(Measure.pi D)) ((Measure.pi D).prod (Measure.pi D)) :=
    hint_optB_prod.sub (hint_optB_fst.const_mul (1 / 3 : ℝ))
  have hstep2 : ∫ w, (optB M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB (run1 M D rkB rkS w.1).r
        - (1 / 3 : ℝ) * ∫ u, optB M (fun k => u (Sum.inl k)) (run1 M D rkB rkS w.1).AB
            (run1 M D rkB rkS w.1).r ∂(Measure.pi D)
        - (1 / 3 : ℝ) * ∑ j ∈ (run1 M D rkB rkS w.1).MSELL, thrS D j)
        ∂((Measure.pi D).prod (Measure.pi D)) ≤
      ∫ w, ∑ i : B, (if i ∈ optBSet M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB (run1 M D rkB rkS w.1).r
        then surplus (w.2 (Sum.inl i))
          ((run1 M D rkB rkS w.1).MSELL.inf (fun j =>
            price M D (run1 M D rkB rkS w.1).AB (run1 M D rkB rkS w.1).r i j))
        else 0) ∂((Measure.pi D).prod (Measure.pi D)) := by
    refine integral_mono
      (hint_sub1.sub (hint_thr_fst.const_mul (1 / 3 : ℝ)))
      (integrable_finsetSum Finset.univ (fun i _ => hint_term i)) (fun w => ?_)
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i : B =>
        i ∈ optBSet M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB (run1 M D rkB rkS w.1).r) =
        optBSet M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB (run1 M D rkB rkS w.1).r := by
      ext i; simp
    rw [hfilt]
    exact sum_surplus_optBSet_ge M hE D hD0 hDi rkB rkS w.1 w.2
  rw [integral_sub hint_sub1 (hint_thr_fst.const_mul (1 / 3 : ℝ)),
      integral_sub hint_optB_prod (hint_optB_fst.const_mul (1 / 3 : ℝ)),
      integral_const_mul, integral_const_mul] at hstep2
  have hfub1 : ∫ w, (∫ u, optB M (fun k => u (Sum.inl k)) (run1 M D rkB rkS w.1).AB
        (run1 M D rkB rkS w.1).r ∂(Measure.pi D)) ∂((Measure.pi D).prod (Measure.pi D)) =
      ∫ w, optB M (fun k => w.2 (Sum.inl k)) (run1 M D rkB rkS w.1).AB
        (run1 M D rkB rkS w.1).r ∂((Measure.pi D).prod (Measure.pi D)) := by
    rw [integral_prod _ hint_optB_fst, integral_prod _ hint_optB_prod]
    simp [integral_const, probReal_univ]
  have hfub2 : ∫ w, ∑ j ∈ (run1 M D rkB rkS w.1).MSELL, thrS D j
        ∂((Measure.pi D).prod (Measure.pi D)) =
      ∫ w, ∑ j ∈ (run1 M D rkB rkS w.1).MSELL, w.2 (Sum.inr j)
        ∂((Measure.pi D).prod (Measure.pi D)) := by
    have hint_msell : Integrable (fun w : (B ⊕ S → ℝ) × (B ⊕ S → ℝ) =>
        ∑ j ∈ (run1 M D rkB rkS w.1).MSELL, w.2 (Sum.inr j)) ((Measure.pi D).prod (Measure.pi D)) :=
      integrable_prod_finiteMeasurable hfm
        (fun st (v' : B ⊕ S → ℝ) => ∑ j ∈ st.MSELL, v' (Sum.inr j))
        (fun st => integrable_finsetSum _ (fun j _ => coord_integrable D hDi (Sum.inr j)))
    rw [integral_prod _ hint_thr_fst, integral_prod _ hint_msell]
    simp only [integral_const, probReal_univ, one_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
    dsimp only
    rw [integral_finsetSum _ (fun j _ => coord_integrable D hDi (Sum.inr j))]
    exact Finset.sum_congr rfl (fun j _ => (integral_coord_eq_thrS D j).symm)
  rw [hfub1, hfub2] at hstep2
  linarith [hsum1, hstep2]
