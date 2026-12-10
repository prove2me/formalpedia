-- Prove2me | solution 1 for OnlineWass.one_step_dual
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T04:52:35.099777+00:00
-- url     : https://prove2.me/submissions/5546a03b-adf1-4f29-9130-f2d0fb212fc6

import Mathlib
import Definitions.hex_33.hex_98.Def_OnlineWass_Model
import Definitions.hex_d8.hex_3f.Def_OnlineWass_igd

open MeasureTheory

namespace OnlineWassPortOneStep

open OnlineWass

private lemma dist_f_g_le {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    {x : Fin k → ℝ} (hx : x ∈ M.X) (θ θ' : Θ) :
    |M.f x θ - M.f x θ'| ≤ dist θ θ' ∧ ∀ i : Fin m, |M.g x θ i - M.g x θ' i| ≤ dist θ θ' := by
  have hbdd : BddAbove ((fun y => ‖((M.f y θ, M.g y θ) : ℝ × (Fin m → ℝ)) - (M.f y θ', M.g y θ')‖) '' M.X) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_sub, Real.norm_eq_abs]
      linarith [abs_sub (M.f y θ) (M.f y θ'), hA.abs_f_le y hy θ, hA.abs_f_le y hy θ']
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i
      simp only [Prod.snd_sub, Pi.sub_apply, Real.norm_eq_abs]; rw [abs_le]
      constructor <;> linarith [hA.g_nonneg y hy θ i, hA.g_le_one y hy θ i, hA.g_nonneg y hy θ' i, hA.g_le_one y hy θ' i]
  have hle : ‖((M.f x θ, M.g x θ) : ℝ × (Fin m → ℝ)) - (M.f x θ', M.g x θ')‖ ≤ dist θ θ' := by
    rw [hρ θ θ']; exact le_csSup hbdd ⟨x, hx, rfl⟩
  rw [Prod.norm_def, max_le_iff] at hle
  refine ⟨by simpa [Real.norm_eq_abs] using hle.1, fun i => ?_⟩
  have hi := (norm_le_pi_norm (M.g x θ - M.g x θ') i).trans hle.2
  simpa [Real.norm_eq_abs] using hi

private lemma secondCountable_of_distEqRho {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) :
    SecondCountableTopology Θ := by
  have : CompactSpace M.X := isCompact_iff_compactSpace.mp hA.isCompact_X
  let Φ : Θ → C(M.X, ℝ × (Fin m → ℝ)) := fun θ =>
    ⟨fun x => (M.f x.1 θ, M.g x.1 θ),
      ((hA.continuousOn_f θ).domRestrict).prodMk (continuous_pi fun i => (hA.continuousOn_g θ i).domRestrict)⟩
  have hIso : Isometry Φ := by
    rw [isometry_iff_dist_eq]; intro θ θ'
    rw [ContinuousMap.dist_eq_iSup, hρ θ θ']
    have hEq : Set.range (fun x : M.X => dist (Φ θ x) (Φ θ' x)) =
        (fun x => ‖((M.f x θ, M.g x θ) : ℝ × (Fin m → ℝ)) - (M.f x θ', M.g x θ')‖) '' M.X := by
      ext r; constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, by dsimp only; rw [dist_eq_norm]; rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, by dsimp only; rw [dist_eq_norm]; rfl⟩
    rw [← hEq, sSup_range]
  exact hIso.isUniformInducing.isInducing.secondCountableTopology

private lemma continuous_g_comp {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (i : Fin m) :
    Continuous (fun z : M.X × Θ => M.g z.1.1 z.2 i) := by
  rw [Metric.continuous_iff]
  intro ⟨⟨x, hx⟩, θ⟩ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hA.continuousOn_g θ i) x hx (ε / 2) (by positivity)
  refine ⟨min δ (ε / 2), lt_min hδ_pos (by positivity), fun ⟨⟨y, hy⟩, θ'⟩ hlt => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hlt
  have h1 : |M.g y θ i - M.g x θ i| < ε / 2 := by
    have := hδ y hy (lt_of_lt_of_le hlt.1 (min_le_left _ _))
    simpa [Real.dist_eq] using this
  have h2 : |M.g y θ' i - M.g y θ i| < ε / 2 :=
    lt_of_le_of_lt ((dist_f_g_le M hA hρ hy θ' θ).2 i) (lt_of_lt_of_le hlt.2 (min_le_right _ _))
  rw [Real.dist_eq]
  calc |M.g y θ' i - M.g x θ i| = |(M.g y θ' i - M.g y θ i) + (M.g y θ i - M.g x θ i)| := by ring_nf
    _ ≤ |M.g y θ' i - M.g y θ i| + |M.g y θ i - M.g x θ i| := abs_add_le _ _
    _ < ε := by linarith

private lemma price_nonneg {k m T : ℕ} {Θ : Type*} (M : Model k m Θ)
    (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (γ : Fin T → Fin m → ℝ)
    (H : Fin T → Θ) (t : ℕ) : 0 ≤ price M sel γ H t := by
  induction t with
  | zero => simp [price]
  | succ t ih =>
    intro i; simp only [price]; split_ifs
    · exact le_max_right _ _
    · exact ih i

private lemma price_le_of_bdd {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hT : 0 < T)
    (γ : Fin T → Fin m → ℝ) (hγ0 : ∀ t i, 0 ≤ γ t i)
    (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (hsel : IsTieBreak M sel)
    (H : Fin T → Θ) (s : ℕ) (i : Fin m) :
    price M sel γ H s i ≤ (s : ℝ) / √(T : ℝ) := by
  induction s with
  | zero => simp [price]
  | succ s ih =>
    simp only [price]; split_ifs with hs
    · have hxt : sel (price M sel γ H s) (H ⟨s, hs⟩) ∈ M.X :=
        hsel.mem _ (price_nonneg M sel γ H s) _
      have hdiff : M.g (sel (price M sel γ H s) (H ⟨s, hs⟩)) (H ⟨s, hs⟩) i - γ ⟨s, hs⟩ i ≤ 1 := by
        linarith [hA.g_le_one _ hxt (H ⟨s, hs⟩) i, hγ0 ⟨s, hs⟩ i]
      have hsqrt_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
      refine max_le ?_ (by positivity)
      have hstep : 1 / √(T : ℝ) * (M.g (sel (price M sel γ H s) (H ⟨s, hs⟩)) (H ⟨s, hs⟩) i - γ ⟨s, hs⟩ i) ≤
          1 / √(T : ℝ) := by
        have := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 1 / √(T : ℝ) by positivity)
        linarith
      push_cast
      rw [add_div]
      linarith
    · have hsqrt_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
      have hle : (s : ℝ) / √(T : ℝ) ≤ ((s + 1 : ℕ) : ℝ) / √(T : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ s) hsqrt_pos.le
      exact ih.trans hle

private lemma measurable_g_pair {k m : ℕ} {Θ α : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [MeasurableSpace α]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    {x : α → Fin k → ℝ} (hx_meas : Measurable x) (hx_mem : ∀ a, x a ∈ M.X)
    {θ : α → Θ} (hθ_meas : Measurable θ) (i : Fin m) :
    Measurable (fun a => M.g (x a) (θ a) i) := by
  have : SecondCountableTopology Θ := secondCountable_of_distEqRho M hA hρ
  have hx' : Measurable (fun a => (⟨x a, hx_mem a⟩ : M.X)) := hx_meas.subtype_mk
  exact (continuous_g_comp M hA hρ i).measurable.comp (hx'.prodMk hθ_meas)

private lemma measurable_price {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    (γ : Fin T → Fin m → ℝ) (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (hsel : IsTieBreak M sel)
    (t : ℕ) : Measurable (fun H : Fin T → Θ => price M sel γ H t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    simp only [price]
    split_ifs with ht
    · refine measurable_pi_lambda _ fun i => ?_
      have hsel_t : Measurable (fun H : Fin T → Θ => sel (price M sel γ H t) (H ⟨t, ht⟩)) :=
        hsel.measurable.comp (ih.prodMk (measurable_pi_apply (⟨t, ht⟩ : Fin T)))
      have hmem_t : ∀ H : Fin T → Θ, sel (price M sel γ H t) (H ⟨t, ht⟩) ∈ M.X := fun H =>
        hsel.mem _ (price_nonneg M sel γ H t) _
      have hg_t := measurable_g_pair M hA hρ hsel_t hmem_t (measurable_pi_apply (⟨t, ht⟩ : Fin T)) i
      exact (((measurable_pi_apply i).comp ih).add
        (measurable_const.mul (hg_t.sub measurable_const))).max measurable_const
    · exact ih

private lemma price_congr_lt {k m T : ℕ} {Θ : Type*}
    (M : Model k m Θ) (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (γ : Fin T → Fin m → ℝ)
    {H H' : Fin T → Θ} (s : ℕ) (h : ∀ j : Fin T, (j : ℕ) < s → H j = H' j) :
    price M sel γ H s = price M sel γ H' s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hprev : price M sel γ H s = price M sel γ H' s :=
      ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    simp only [price]
    split_ifs with hs
    · have hHs : H ⟨s, hs⟩ = H' ⟨s, hs⟩ := h ⟨s, hs⟩ (Nat.lt_succ_self s)
      rw [hprev, hHs]
    · exact hprev

private lemma price_update_self {k m T : ℕ} {Θ : Type*}
    (M : Model k m Θ) (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (γ : Fin T → Fin m → ℝ)
    (H : Fin T → Θ) (t : Fin T) (θ : Θ) :
    price M sel γ (Function.update H t θ) t = price M sel γ H t :=
  price_congr_lt M sel γ t fun _ hj => Function.update_of_ne (Fin.ne_of_lt hj) θ H

private lemma map_update_pi {T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] (t : Fin T) :
    ((Measure.pi P).prod (P t)).map (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2) =
      Measure.pi P := by
  have hmeas_upd : Measurable (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2) := by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases hjt : j = t
    · subst hjt
      have : (fun z : (Fin T → Θ) × Θ => Function.update z.1 j z.2 j) = Prod.snd := by
        ext z; simp
      rw [this]; exact measurable_snd
    · have : (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2 j) = fun z => z.1 j := by
        ext z; simp [Function.update_of_ne hjt]
      rw [this]; exact (measurable_pi_apply j).comp measurable_fst
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas_upd (MeasurableSet.univ_pi hs)]
  let s' : Fin T → Set Θ := Function.update s t Set.univ
  have hpre : (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi s') ×ˢ (s t) := by
    ext ⟨H, θ⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h t⟩
      by_cases hjt : j = t
      · subst hjt; simp [s']
      · simp only [s', Function.update_of_ne hjt]
        simpa [Function.update_of_ne hjt] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hjt : j = t
      · subst hjt; simpa using h2
      · rw [Function.update_of_ne hjt]
        simpa [s', Function.update_of_ne hjt] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => P j (s' j)) (Finset.mem_univ t),
      ← Finset.mul_prod_erase Finset.univ (fun j => P j (s j)) (Finset.mem_univ t)]
  have hst : P t (s' t) = 1 := by simp [s']
  rw [hst, one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j ≠ t := (Finset.mem_erase.mp hj).1
  simp [s', Function.update_of_ne hne]

private lemma integral_pi_eq_integral_update {T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] (t : Fin T)
    {F : (Fin T → Θ) → ℝ} (hF : Integrable F (Measure.pi P)) :
    ∫ H, F H ∂Measure.pi P = ∫ H, (∫ θ, F (Function.update H t θ) ∂P t) ∂Measure.pi P := by
  have hmeas_upd : Measurable (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2) := by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases hjt : j = t
    · subst hjt
      have : (fun z : (Fin T → Θ) × Θ => Function.update z.1 j z.2 j) = Prod.snd := by ext z; simp
      rw [this]; exact measurable_snd
    · have : (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2 j) = fun z => z.1 j := by
        ext z; simp [Function.update_of_ne hjt]
      rw [this]; exact (measurable_pi_apply j).comp measurable_fst
  have hmap := map_update_pi P t
  have hF_aesm : AEStronglyMeasurable F
      (((Measure.pi P).prod (P t)).map (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2)) := by
    rw [hmap]; exact hF.aestronglyMeasurable
  have hF_comp : Integrable (fun z : (Fin T → Θ) × Θ => F (Function.update z.1 t z.2))
      ((Measure.pi P).prod (P t)) := by
    have hF' : Integrable F (((Measure.pi P).prod (P t)).map (fun z => Function.update z.1 t z.2)) := by
      rw [hmap]; exact hF
    exact (integrable_map_measure hF_aesm hmeas_upd.aemeasurable).mp hF'
  calc ∫ H, F H ∂Measure.pi P
      = ∫ H, F H ∂(((Measure.pi P).prod (P t)).map (fun z => Function.update z.1 t z.2)) := by rw [hmap]
    _ = ∫ z, F (Function.update z.1 t z.2) ∂((Measure.pi P).prod (P t)) :=
        integral_map hmeas_upd.aemeasurable hF_aesm
    _ = ∫ H, (∫ θ, F (Function.update H t θ) ∂P t) ∂Measure.pi P :=
        integral_prod _ hF_comp

end OnlineWassPortOneStep

open OnlineWass

theorem solution {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (hT : 0 < T)
    (γ : Fin T → Fin m → ℝ) (hγ0 : ∀ t i, 0 ≤ γ t i) (hγ1 : ∀ t i, γ t i ≤ 1)
    (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (hsel : IsTieBreak M sel)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] (t : Fin T) :
    (∀ H : Fin T → Θ,
      ∑ i, price M sel γ H (t + 1) i ^ 2 ≤
        ∑ i, price M sel γ H t i ^ 2 +
          (1 / (T : ℝ)) * ∑ i, (M.g (virtualAction M sel γ H t) (H t) i - γ t i) ^ 2 -
          (2 / √(T : ℝ)) * ∑ i, price M sel γ H t i *
            (γ t i - M.g (virtualAction M sel γ H t) (H t) i)) ∧
    ∫ H, ∑ i, price M sel γ H t i *
          (γ t i - ∫ θ, M.g (sel (price M sel γ H t) θ) θ i ∂P t) ∂Measure.pi P ≤
      (√(T : ℝ) / 2) *
          (∫ H, ∑ i, price M sel γ H t i ^ 2 ∂Measure.pi P -
            ∫ H, ∑ i, price M sel γ H (t + 1) i ^ 2 ∂Measure.pi P) +
        (m : ℝ) / (2 * √(T : ℝ)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrt_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hpath : ∀ H : Fin T → Θ,
      ∑ i, price M sel γ H (t + 1) i ^ 2 ≤
        ∑ i, price M sel γ H t i ^ 2 +
          (1 / (T : ℝ)) * ∑ i, (M.g (virtualAction M sel γ H t) (H t) i - γ t i) ^ 2 -
          (2 / √(T : ℝ)) * ∑ i, price M sel γ H t i *
            (γ t i - M.g (virtualAction M sel γ H t) (H t) i) := by
    intro H
    have hcoord : ∀ i : Fin m,
        price M sel γ H (t + 1) i ^ 2 ≤
          price M sel γ H t i ^ 2 +
            (1 / (T : ℝ)) * (M.g (virtualAction M sel γ H t) (H t) i - γ t i) ^ 2 -
            (2 / √(T : ℝ)) * (price M sel γ H t i *
              (γ t i - M.g (virtualAction M sel γ H t) (H t) i)) := by
      intro i
      have hp_step : price M sel γ H (t + 1) i =
          max (price M sel γ H t i +
            (1 / √(T : ℝ)) * (M.g (virtualAction M sel γ H t) (H t) i - γ t i)) 0 := by
        simp [price, t.2, virtualAction]
      rw [hp_step]
      set a := price M sel γ H t i +
          (1 / √(T : ℝ)) * (M.g (virtualAction M sel γ H t) (H t) i - γ t i)
      have hmax_sq : (max a 0) ^ 2 ≤ a ^ 2 := by
        rcases le_or_gt 0 a with h | h
        · rw [max_eq_left h]
        · rw [max_eq_right h.le, zero_pow (by norm_num)]; exact sq_nonneg a
      have ha_sq : a ^ 2 =
          price M sel γ H t i ^ 2 +
            (1 / (T : ℝ)) * (M.g (virtualAction M sel γ H t) (H t) i - γ t i) ^ 2 -
            (2 / √(T : ℝ)) * (price M sel γ H t i *
              (γ t i - M.g (virtualAction M sel γ H t) (H t) i)) := by
        dsimp [a]
        have hsq : (1 / √(T : ℝ)) ^ 2 = 1 / (T : ℝ) := by
          rw [div_pow, one_pow, Real.sq_sqrt hT_pos.le]
        linear_combination (M.g (virtualAction M sel γ H t) (H t) i - γ t i) ^ 2 * hsq
      linarith
    calc ∑ i, price M sel γ H (t + 1) i ^ 2
        ≤ ∑ i, (price M sel γ H t i ^ 2 +
            (1 / (T : ℝ)) * (M.g (virtualAction M sel γ H t) (H t) i - γ t i) ^ 2 -
            (2 / √(T : ℝ)) * (price M sel γ H t i *
              (γ t i - M.g (virtualAction M sel γ H t) (H t) i))) :=
          Finset.sum_le_sum fun i _ => hcoord i
      _ = ∑ i, price M sel γ H t i ^ 2 +
            (1 / (T : ℝ)) * ∑ i, (M.g (virtualAction M sel γ H t) (H t) i - γ t i) ^ 2 -
            (2 / √(T : ℝ)) * ∑ i, price M sel γ H t i *
              (γ t i - M.g (virtualAction M sel γ H t) (H t) i) := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨hpath, ?_⟩
  -- Integrability of the three terms in the pathwise inequality.
  have hmeas_pt : ∀ s : ℕ, Measurable (fun H : Fin T → Θ => price M sel γ H s) := fun s =>
    OnlineWassPortOneStep.measurable_price M hA hρ γ sel hsel s
  have hint_sq : ∀ s : ℕ, Integrable (fun H : Fin T → Θ => ∑ i, price M sel γ H s i ^ 2) (Measure.pi P) := by
    intro s
    refine integrable_finsetSum _ fun i _ => ?_
    refine Integrable.of_bound (((measurable_pi_apply i).comp (hmeas_pt s)).pow_const 2).aestronglyMeasurable
      (((s : ℝ) / √(T : ℝ)) ^ 2) (Filter.Eventually.of_forall fun H => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (OnlineWassPortOneStep.price_nonneg M sel γ H s i)
      (OnlineWassPortOneStep.price_le_of_bdd M hA hT γ hγ0 sel hsel H s i) 2
  have hv_meas : Measurable (fun H : Fin T → Θ => virtualAction M sel γ H t) :=
    hsel.measurable.comp ((hmeas_pt t).prodMk (measurable_pi_apply t))
  have hv_mem : ∀ H : Fin T → Θ, virtualAction M sel γ H t ∈ M.X := fun H =>
    hsel.mem _ (OnlineWassPortOneStep.price_nonneg M sel γ H t) _
  have hint_cross : Integrable (fun H : Fin T → Θ =>
      ∑ i, price M sel γ H t i * (γ t i - M.g (virtualAction M sel γ H t) (H t) i)) (Measure.pi P) := by
    refine integrable_finsetSum _ fun i _ => ?_
    have hg_meas := OnlineWassPortOneStep.measurable_g_pair M hA hρ hv_meas hv_mem (measurable_pi_apply t) i
    refine Integrable.of_bound
      (((measurable_pi_apply i).comp (hmeas_pt t)).mul (measurable_const.sub hg_meas)).aestronglyMeasurable
      ((t : ℝ) / √(T : ℝ)) (Filter.Eventually.of_forall fun H => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (OnlineWassPortOneStep.price_nonneg M sel γ H t i)]
    have hdiff : |γ t i - M.g (virtualAction M sel γ H t) (H t) i| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hγ0 t i, hγ1 t i, hA.g_nonneg _ (hv_mem H) (H t) i, hA.g_le_one _ (hv_mem H) (H t) i]
    have hp := OnlineWassPortOneStep.price_le_of_bdd M hA hT γ hγ0 sel hsel H t i
    have hnn := OnlineWassPortOneStep.price_nonneg M sel γ H t i
    calc price M sel γ H t i * |γ t i - M.g (virtualAction M sel γ H t) (H t) i|
        ≤ price M sel γ H t i * 1 := mul_le_mul_of_nonneg_left hdiff hnn
      _ = price M sel γ H t i := mul_one _
      _ ≤ (t : ℝ) / √(T : ℝ) := hp
  -- Bound the squared difference term by `m / T` pathwise and integrate.
  have hpath' : ∀ H : Fin T → Θ,
      (2 / √(T : ℝ)) * (∑ i, price M sel γ H t i * (γ t i - M.g (virtualAction M sel γ H t) (H t) i)) ≤
        (∑ i, price M sel γ H t i ^ 2 - ∑ i, price M sel γ H (t + 1) i ^ 2) + (m : ℝ) / (T : ℝ) := by
    intro H
    have hsq_le : ∑ i, (M.g (virtualAction M sel γ H t) (H t) i - γ t i) ^ 2 ≤ (m : ℝ) := by
      calc ∑ i, (M.g (virtualAction M sel γ H t) (H t) i - γ t i) ^ 2
          ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            have habs : |M.g (virtualAction M sel γ H t) (H t) i - γ t i| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith [hγ0 t i, hγ1 t i, hA.g_nonneg _ (hv_mem H) (H t) i, hA.g_le_one _ (hv_mem H) (H t) i]
            have hsq1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
            simpa [sq_abs] using hsq1
        _ = (m : ℝ) := by simp
    have h1 := hpath H
    have h2 : (1 / (T : ℝ)) * ∑ i, (M.g (virtualAction M sel γ H t) (H t) i - γ t i) ^ 2 ≤ (m : ℝ) / (T : ℝ) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hsq_le hT_pos.le
    linarith
  have hint_sub : Integrable (fun H : Fin T → Θ =>
      ∑ i, price M sel γ H t i ^ 2 - ∑ i, price M sel γ H (t + 1) i ^ 2) (Measure.pi P) :=
    (hint_sq t).sub (hint_sq (t + 1))
  have hint_le := integral_mono (hint_cross.const_mul (2 / √(T : ℝ)))
    (hint_sub.add (integrable_const ((m : ℝ) / (T : ℝ)))) hpath'
  dsimp only [Pi.add_apply] at hint_le
  rw [integral_const_mul, integral_add hint_sub (integrable_const _),
      integral_sub (hint_sq t) (hint_sq (t + 1)), integral_const, smul_eq_mul] at hint_le
  have hmeas_one : (Measure.pi P).real Set.univ = 1 := by simp [Measure.real]
  rw [hmeas_one, one_mul] at hint_le
  -- Rewrite the LHS using independence of `price t` from `H t` via `integral_pi_eq_integral_update`.
  have hF_eq :
      ∫ H, ∑ i, price M sel γ H t i * (γ t i - M.g (virtualAction M sel γ H t) (H t) i) ∂Measure.pi P =
      ∫ H, ∑ i, price M sel γ H t i * (γ t i - ∫ θ, M.g (sel (price M sel γ H t) θ) θ i ∂P t) ∂Measure.pi P := by
    rw [OnlineWassPortOneStep.integral_pi_eq_integral_update P t hint_cross]
    refine integral_congr_ae (Filter.Eventually.of_forall fun H => ?_)
    have hpt_upd : ∀ θ : Θ,
        ∑ i, price M sel γ (Function.update H t θ) t i *
            (γ t i - M.g (virtualAction M sel γ (Function.update H t θ) t) (Function.update H t θ t) i) =
        ∑ i, price M sel γ H t i * (γ t i - M.g (sel (price M sel γ H t) θ) θ i) := fun θ => by
      simp only [virtualAction, OnlineWassPortOneStep.price_update_self, Function.update_self]
    simp_rw [hpt_upd]
    have hint_g_θ : ∀ i : Fin m, Integrable (fun θ => M.g (sel (price M sel γ H t) θ) θ i) (P t) := fun i => by
      have hsel_θ : Measurable (fun θ : Θ => sel (price M sel γ H t) θ) :=
        hsel.measurable.comp (measurable_const.prodMk measurable_id)
      have hmem_θ : ∀ θ : Θ, sel (price M sel γ H t) θ ∈ M.X := fun θ =>
        hsel.mem _ (OnlineWassPortOneStep.price_nonneg M sel γ H t) θ
      exact Integrable.of_bound
        (OnlineWassPortOneStep.measurable_g_pair M hA hρ hsel_θ hmem_θ measurable_id i).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun θ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hA.g_nonneg _ (hmem_θ θ) θ i)]
          exact hA.g_le_one _ (hmem_θ θ) θ i)
    have hint_term : ∀ i : Fin m,
        Integrable (fun θ => price M sel γ H t i * (γ t i - M.g (sel (price M sel γ H t) θ) θ i)) (P t) :=
      fun i => ((integrable_const (γ t i)).sub (hint_g_θ i)).const_mul _
    rw [integral_finsetSum _ fun i _ => hint_term i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_sub (integrable_const _) (hint_g_θ i), integral_const, smul_eq_mul]
    have hPt_one : (P t).real Set.univ = 1 := by simp [Measure.real]
    rw [hPt_one, one_mul]
  rw [hF_eq] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (show 0 ≤ √(T : ℝ) / 2 by positivity)
  have hcancel1 : (√(T : ℝ) / 2) * (2 / √(T : ℝ)) = 1 := by field_simp [hsqrt_pos.ne']
  have hcancel2 : (√(T : ℝ) / 2) * ((m : ℝ) / (T : ℝ)) = (m : ℝ) / (2 * √(T : ℝ)) := by
    field_simp [hsqrt_pos.ne', hT_pos.ne']
    rw [Real.sq_sqrt hT_pos.le]; ring
  rw [← mul_assoc, hcancel1, one_mul, mul_add, hcancel2] at hmul
  exact hmul
