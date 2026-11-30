-- Prove2me | solution 1 for BulowKlemperer429.Bundling.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:37:33.888965+00:00
-- url     : https://prove2.me/submissions/aecf319c-1345-4bdc-8e75-d47b48773ecf

import Mathlib
import Definitions.hex_f4.hex_78.Def_BulowKlemperer429_Bundling_ScalarAuction
open MeasureTheory
open scoped NNReal ENNReal
set_option autoImplicit false
namespace BK_L21
open BulowKlemperer429.Bundling
noncomputable def thr (a : ℝ≥0 → ℝ) (θ : ℝ) : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : θ < a t), (t : ℝ≥0∞)
lemma thr_mono (a : ℝ≥0 → ℝ) : Monotone (thr a) := fun θ θ' h => by
  unfold thr; exact le_iInf₂ fun t ht =>
    iInf₂_le (f := fun (t : ℝ≥0) (_ : θ < a t) => (t : ℝ≥0∞)) t (lt_of_le_of_lt h ht)
lemma thr_le (a : ℝ≥0 → ℝ) {θ : ℝ} {t : ℝ≥0} (ht : θ < a t) : thr a θ ≤ t :=
  iInf₂_le (f := fun (t : ℝ≥0) (_ : θ < a t) => (t : ℝ≥0∞)) t ht
lemma le_thr (a : ℝ≥0 → ℝ) (ha : Monotone a) {θ : ℝ} {s : ℝ≥0} (hθ : a s ≤ θ) :
    (s : ℝ≥0∞) ≤ thr a θ := by
  refine le_iInf₂ fun t ht => ?_
  rw [ENNReal.coe_le_coe]
  by_contra h
  push Not at h
  have := ha h.le
  linarith
noncomputable def G (a : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ≥0∞ := ∫⁻ θ in Set.Ico 0 (a s), thr a θ
lemma G_le (a : ℝ≥0 → ℝ) (s : ℝ≥0) : G a s ≤ (s : ℝ≥0∞) * ENNReal.ofReal (a s) := by
  unfold G
  calc ∫⁻ θ in Set.Ico 0 (a s), thr a θ ≤ ∫⁻ _ in Set.Ico 0 (a s), (s : ℝ≥0∞) :=
        setLIntegral_mono measurable_const fun θ hθ => thr_le a hθ.2
    _ = _ := by rw [setLIntegral_const, Real.volume_Ico, sub_zero]
lemma G_ne_top (a : ℝ≥0 → ℝ) (s : ℝ≥0) : G a s ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (G_le a s)
lemma G_diff (a : ℝ≥0 → ℝ) (ha : Monotone a) (ha0 : ∀ t, 0 ≤ a t) {t s : ℝ≥0} (hts : t ≤ s) :
    G a t + ENNReal.ofReal (t * (a s - a t)) ≤ G a s := by
  have hat := ha hts
  unfold G
  rw [← Set.Ico_union_Ico_eq_Ico (ha0 t) hat,
    lintegral_union measurableSet_Ico (Set.Ico_disjoint_Ico_same)]
  gcongr
  calc ENNReal.ofReal (t * (a s - a t)) = ∫⁻ _ in Set.Ico (a t) (a s), (t : ℝ≥0∞) := by
        rw [setLIntegral_const, Real.volume_Ico, ENNReal.ofReal_mul (NNReal.coe_nonneg t), ENNReal.ofReal_coe_nnreal,
          mul_comm]
    _ ≤ _ := setLIntegral_mono ((thr_mono a).measurable) fun θ hθ => le_thr a ha hθ.1
lemma g_diff (a : ℝ≥0 → ℝ) (ha : Monotone a) (ha0 : ∀ t, 0 ≤ a t) {t s : ℝ≥0} (hts : t ≤ s) :
    (G a t).toReal + t * (a s - a t) ≤ (G a s).toReal := by
  have h := G_diff a ha ha0 hts
  have hnn : 0 ≤ (t : ℝ) * (a s - a t) := mul_nonneg t.2 (by linarith [ha hts])
  have := ENNReal.toReal_mono (G_ne_top a s) h
  rwa [ENNReal.toReal_add (G_ne_top a t) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hnn] at this
lemma pay_le (a p : ℝ≥0 → ℝ) (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ t, a t ≤ 1)
    (hIR : ∀ t : ℝ≥0, 0 ≤ (t : ℝ) * a t - p t)
    (hIC : ∀ s t : ℝ≥0, (s : ℝ) * a t - p t ≤ s * a s - p s) (s : ℝ≥0) :
    p s ≤ (G a s).toReal := by
  have ha : Monotone a := by
    intro t s hts
    have h1 := hIC s t
    have h2 := hIC t s
    by_contra h
    push Not at h
    rcases eq_or_lt_of_le hts with h' | h'
    · rw [h'] at h; exact lt_irrefl _ h
    · have : (0 : ℝ) < ((s : ℝ) - t) * (a t - a s) :=
        mul_pos (by simpa using h') (by linarith)
      nlinarith
  set D : ℝ≥0 → ℝ := fun x => p x - (G a x).toReal
  have hD0 : D 0 ≤ 0 := by
    have := hIR 0
    simp only [NNReal.coe_zero, zero_mul, zero_sub] at this
    simp only [D]; linarith [ENNReal.toReal_nonneg (a := G a 0)]
  have hstep : ∀ t₀ t₁ : ℝ≥0, t₀ ≤ t₁ → D t₁ - D t₀ ≤ ((t₁ : ℝ) - t₀) * (a t₁ - a t₀) := by
    intro t₀ t₁ h
    have h1 := hIC t₁ t₀
    have h2 := g_diff a ha ha0 h
    simp only [D]
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((s : ℝ) / ε)
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg s.2 hε.le) hn
  have hn0 : (n : ℝ≥0) ≠ 0 := by
    have : n ≠ 0 := by rintro rfl; simp at hnpos
    exact_mod_cast this
  set t : ℕ → ℝ≥0 := fun k => s * k / n
  have ht_mono : ∀ k, t k ≤ t (k + 1) := fun k => by
    simp only [t]; gcongr; simp
  have ht_diff : ∀ k, ((t (k + 1) : ℝ) - t k) = s / n := fun k => by
    simp only [t]; push_cast; field_simp; ring
  have hsum := Finset.sum_range_sub (fun k => D (t k)) n
  have hsum2 := Finset.sum_range_sub (fun k => a (t k)) n
  have hle : ∑ k ∈ Finset.range n, (D (t (k + 1)) - D (t k)) ≤
      ∑ k ∈ Finset.range n, ((s : ℝ) / n) * (a (t (k + 1)) - a (t k)) := by
    apply Finset.sum_le_sum; intro k _
    have := hstep _ _ (ht_mono k)
    rwa [ht_diff] at this
  rw [← Finset.mul_sum, hsum2, hsum] at hle
  have htn : t n = s := by simp only [t]; field_simp
  have ht0 : t 0 = 0 := by simp [t]
  rw [htn, ht0] at hle
  have hb : (s : ℝ) / n * (a s - a 0) ≤ s / n := by
    have : a s - a 0 ≤ 1 := by linarith [ha1 s, ha0 0]
    calc (s : ℝ) / n * (a s - a 0) ≤ s / n * 1 :=
          mul_le_mul_of_nonneg_left this (div_nonneg s.2 hnpos.le)
      _ = s / n := mul_one _
  have hsn : (s : ℝ) / n ≤ ε := by
    rw [div_lt_iff₀ hε] at hn
    rw [div_le_iff₀ hnpos]; linarith
  simp only [D] at hle hD0
  linarith
lemma oneD (F : Measure ℝ≥0) [IsProbabilityMeasure F] (a p : ℝ≥0 → ℝ) (ham : Measurable a)
    (ha0 : ∀ t, 0 ≤ a t) (ha1 : ∀ t, a t ≤ 1)
    (hIR : ∀ t : ℝ≥0, 0 ≤ (t : ℝ) * a t - p t)
    (hIC : ∀ s t : ℝ≥0, (s : ℝ) * a t - p t ≤ s * a s - p s) :
    ∫⁻ x, ENNReal.ofReal (p x) ∂F ≤ postedRevenue F := by
  have ha : Monotone a := by
    intro t s hts
    have h1 := hIC s t
    have h2 := hIC t s
    by_contra h
    push Not at h
    rcases eq_or_lt_of_le hts with h' | h'
    · rw [h'] at h; exact lt_irrefl _ h
    · have : (0 : ℝ) < ((s : ℝ) - t) * (a t - a s) :=
        mul_pos (by simpa using h') (by linarith)
      nlinarith
  set r := postedRevenue F
  have hr : ∀ τ : ℝ≥0, (τ : ℝ≥0∞) * F {x | τ ≤ x} ≤ r := fun τ =>
    le_iSup (fun t : ℝ≥0 => (t : ℝ≥0∞) * F {x | t ≤ x}) τ
  let f : ℝ≥0 → ℝ → ℝ≥0∞ := fun x θ => if 0 ≤ θ ∧ θ < a x then thr a θ else 0
  have hf : Measurable (Function.uncurry f) := by
    refine Measurable.ite ?_ ((thr_mono a).measurable.comp measurable_snd) measurable_const
    exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (ham.comp measurable_fst))
  have hG : ∀ x, G a x = ∫⁻ θ, f x θ := fun x => by
    unfold G
    rw [← lintegral_indicator measurableSet_Ico]
    congr 1; funext θ; simp only [f, Set.indicator, Set.mem_Ico]
  calc ∫⁻ x, ENNReal.ofReal (p x) ∂F ≤ ∫⁻ x, G a x ∂F := by
        refine lintegral_mono fun x => ?_
        calc ENNReal.ofReal (p x) ≤ ENNReal.ofReal (G a x).toReal :=
              ENNReal.ofReal_le_ofReal (pay_le a p ha0 ha1 hIR hIC x)
          _ = G a x := ENNReal.ofReal_toReal (G_ne_top a x)
    _ = ∫⁻ x, (∫⁻ θ : ℝ, f x θ) ∂F := by simp_rw [hG]
    _ = ∫⁻ θ : ℝ, (∫⁻ x, f x θ ∂F) := lintegral_lintegral_swap hf.aemeasurable
    _ ≤ ∫⁻ θ : ℝ, (Set.Ico (0 : ℝ) 1).indicator (fun _ => r) θ := by
        refine lintegral_mono fun θ => ?_
        have hS : MeasurableSet {x : ℝ≥0 | 0 ≤ θ ∧ θ < a x} :=
          (MeasurableSet.const (0 ≤ θ)).inter (measurableSet_lt measurable_const ham)
        have hfx : (fun x => f x θ) = {x : ℝ≥0 | 0 ≤ θ ∧ θ < a x}.indicator (fun _ => thr a θ) := by
          funext x; simp only [f, Set.indicator, Set.mem_ofPred_eq]
        rw [hfx, lintegral_indicator_const hS]
        by_cases hθ : θ ∈ Set.Ico (0 : ℝ) 1
        · rw [Set.indicator_of_mem hθ]
          by_cases htop : thr a θ = ⊤
          · have : {x : ℝ≥0 | 0 ≤ θ ∧ θ < a x} = ∅ := by
              ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨_, hx⟩
              have := thr_le a hx
              rw [htop] at this
              exact ENNReal.coe_ne_top (top_le_iff.1 this)
            rw [this, measure_empty, mul_zero]; exact bot_le
          · set τ := (thr a θ).toNNReal
            have hτ : (τ : ℝ≥0∞) = thr a θ := ENNReal.coe_toNNReal htop
            rw [← hτ]
            calc (τ : ℝ≥0∞) * F {x : ℝ≥0 | 0 ≤ θ ∧ θ < a x} ≤ τ * F {x | τ ≤ x} := by
                  refine mul_le_mul_right (measure_mono fun x hx => ?_) _
                  have := thr_le a hx.2
                  rw [← hτ] at this
                  exact ENNReal.coe_le_coe.1 this
              _ ≤ r := hr τ
        · rw [Set.indicator_of_notMem hθ]
          have : {x : ℝ≥0 | 0 ≤ θ ∧ θ < a x} = ∅ := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨h0, hx⟩
            exact hθ ⟨h0, lt_of_lt_of_le hx (ha1 x)⟩
          rw [this, measure_empty, mul_zero]
    _ = r := by
        rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico]; simp
end BK_L21
namespace BK_L21
open BulowKlemperer429.Bundling
lemma brev_le {ι : Type} [Fintype ι] (ν : ι → Measure ℝ≥0) [∀ j, IsProbabilityMeasure (ν j)] :
    BREV ν ≤ (Fintype.card ι : ℝ≥0∞) * SREV ν := by
  unfold BREV SREV postedRevenue bundleLaw
  refine iSup_le fun t => ?_
  have hT : Measurable (totalValue : (ι → ℝ≥0) → ℝ≥0) := by unfold totalValue; fun_prop
  rw [Measure.map_apply hT (show MeasurableSet {x : ℝ≥0 | t ≤ x} from measurableSet_Ici)]
  by_cases ht : t = 0
  · simp [ht]
  set m := Fintype.card ι
  have hsub : totalValue ⁻¹' {x | t ≤ x} ⊆ ⋃ j, (fun v : ι → ℝ≥0 => v j) ⁻¹' {x | t / m ≤ x} := by
    intro v hv
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hv
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq]
    by_contra hcon
    push Not at hcon
    rcases isEmpty_or_nonempty ι with hι | hι
    · have : totalValue v = 0 := by unfold totalValue; simp
      rw [this] at hv
      exact ht (le_antisymm hv bot_le)
    · have hm : (m : ℝ≥0) ≠ 0 := by
        simp only [m, ne_eq, Nat.cast_eq_zero]; exact Fintype.card_ne_zero
      have : totalValue v < t := by
        unfold totalValue
        calc ∑ j, v j < ∑ _j : ι, t / m := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
                fun j _ => hcon j
          _ = t := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp; rfl
      exact absurd hv (not_le.2 this)
  calc (t : ℝ≥0∞) * Measure.pi ν (totalValue ⁻¹' {x | t ≤ x})
      ≤ t * Measure.pi ν (⋃ j, (fun v : ι → ℝ≥0 => v j) ⁻¹' {x | t / m ≤ x}) := by
        gcongr
    _ ≤ t * ∑ j, Measure.pi ν ((fun v : ι → ℝ≥0 => v j) ⁻¹' {x | t / m ≤ x}) := by
        gcongr; exact measure_iUnion_fintype_le _ _
    _ = t * ∑ j, ν j {x | t / m ≤ x} := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (measurePreserving_eval ν j).measure_preimage measurableSet_Ici.nullMeasurableSet
    _ ≤ (m : ℝ≥0∞) * ∑ j, ⨆ s : ℝ≥0, (s : ℝ≥0∞) * ν j {x | s ≤ x} := by
        rcases isEmpty_or_nonempty ι with hι | hι
        · simp
        have hm : (m : ℝ≥0) ≠ 0 := by
          simp only [m, ne_eq, Nat.cast_eq_zero]; exact Fintype.card_ne_zero
        have ht' : (t : ℝ≥0∞) = (m : ℝ≥0∞) * ((t / m : ℝ≥0) : ℝ≥0∞) := by
          rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]; congr 1; field_simp
        rw [ht', mul_assoc, Finset.mul_sum]
        gcongr with j
        exact le_iSup (fun s : ℝ≥0 => (s : ℝ≥0∞) * ν j {x | s ≤ x}) (t / m)
lemma lintegral_update {ι : Type} [Fintype ι] [DecidableEq ι] (ν : ι → Measure ℝ≥0)
    [∀ j, IsProbabilityMeasure (ν j)] (j : ι) (F : (ι → ℝ≥0) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ v, ∫⁻ x, F (Function.update v j x) ∂ν j ∂Measure.pi ν = ∫⁻ v, F v ∂Measure.pi ν := by
  have h1 : (∫⋯∫⁻_{j}, F ∂ν) = fun v => ∫⁻ x, F (Function.update v j x) ∂ν j :=
    lmarginal_singleton F j
  have hG : Measurable (fun v => ∫⁻ x, F (Function.update v j x) ∂ν j) := by
    rw [← h1]; exact hF.lmarginal ν
  apply lintegral_eq_of_lmarginal_eq {j} hG hF
  rw [h1, lmarginal_singleton]
  funext v
  simp only [Function.update_idem]
  rw [lintegral_const]
  simp
lemma revk_le (k : ℕ) (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    REVk k F ≤ (k : ℝ≥0∞) * postedRevenue F := by
  classical
  unfold REVk
  refine iSup₂_le fun A hA => ?_
  obtain ⟨hmeas, hnn, hsum, hIR, hIC⟩ := hA
  unfold scalarAuctionRevenue
  calc ∑ i, ∫⁻ v, ENNReal.ofReal (A.payment v i) ∂Measure.pi (fun _ : Fin k => F)
      ≤ ∑ _i : Fin k, postedRevenue F := Finset.sum_le_sum fun i _ => ?_
    _ = (k : ℝ≥0∞) * postedRevenue F := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [← lintegral_update (fun _ : Fin k => F) i _ (hmeas i).2.ennreal_ofReal]
  calc ∫⁻ v, ∫⁻ x, ENNReal.ofReal (A.payment (Function.update v i x) i) ∂F
        ∂Measure.pi (fun _ : Fin k => F)
      ≤ ∫⁻ _v, postedRevenue F ∂Measure.pi (fun _ : Fin k => F) := by
        refine lintegral_mono fun v => ?_
        refine oneD F (fun x => A.allocation (Function.update v i x) i)
          (fun x => A.payment (Function.update v i x) i)
          ((hmeas i).1.comp (measurable_update v)) (fun x => (hnn _ i).1) (fun x => ?_)
          (fun x => ?_) (fun s t => ?_)
        · calc A.allocation (Function.update v i x) i
              ≤ ∑ j, A.allocation (Function.update v i x) j :=
                Finset.single_le_sum (f := fun j => A.allocation (Function.update v i x) j)
                  (fun j _ => (hnn _ j).1) (Finset.mem_univ i)
            _ ≤ 1 := hsum _
        · have := hIR (Function.update v i x) i
          simpa using this
        · have := hIC (Function.update v i s) i t
          simpa [Function.update_idem] using this
    _ = postedRevenue F := by simp
def IsWin {k : ℕ} (y : Fin k → ℝ≥0) (i : Fin k) : Prop := (∀ j, y j ≤ y i) ∧ ∀ j, j < i → y j < y i
noncomputable def othersMax {k : ℕ} (y : Fin k → ℝ≥0) (i : Fin k) : ℝ≥0 :=
  Finset.univ.sup fun j => if j = i then 0 else y j
noncomputable def spa (k : ℕ) : ScalarAuction k := by
  classical
  exact { allocation := fun y i => if IsWin y i then 1 else 0,
          payment := fun y i => if IsWin y i then (othersMax y i : ℝ) else 0 }
lemma win_unique {k : ℕ} (y : Fin k → ℝ≥0) {i j : Fin k} (hi : IsWin y i) (hj : IsWin y j) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (hj.2 i h) (not_lt.2 (hi.1 j))
  · exact h
  · exact absurd (hi.2 j h) (not_lt.2 (hj.1 i))
lemma win_exists {k : ℕ} (hk : 0 < k) (y : Fin k → ℝ≥0) : ∃ i, IsWin y i := by
  classical
  obtain ⟨i1, -, hi1⟩ := Finset.exists_max_image Finset.univ y ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  set S := Finset.univ.filter fun j => ∀ l, y l ≤ y j
  have hS : S.Nonempty := ⟨i1, by simp [S]; exact fun l => hi1 l (Finset.mem_univ l)⟩
  refine ⟨S.min' hS, ?_, ?_⟩
  · have := S.min'_mem hS
    simp only [S, Finset.mem_filter] at this
    exact this.2
  · intro j hj
    by_contra hc
    push Not at hc
    have hjS : j ∈ S := by
      have := S.min'_mem hS
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
      exact fun l => (this l).trans hc
    exact absurd (S.min'_le j hjS) (not_le.2 hj)
lemma le_othersMax {k : ℕ} (y : Fin k → ℝ≥0) {i j : Fin k} (h : j ≠ i) : y j ≤ othersMax y i := by
  unfold othersMax
  have := Finset.le_sup (f := fun j => if j = i then 0 else y j) (Finset.mem_univ j)
  simpa [h] using this
lemma othersMax_le_of_win {k : ℕ} (y : Fin k → ℝ≥0) {i : Fin k} (h : IsWin y i) :
    othersMax y i ≤ y i := by
  unfold othersMax
  refine Finset.sup_le fun j _ => ?_
  split_ifs
  · exact bot_le
  · exact h.1 j
lemma win_of_gt {k : ℕ} (y : Fin k → ℝ≥0) {i : Fin k} (h : othersMax y i < y i) : IsWin y i := by
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · by_cases hj : j = i
    · rw [hj]
    · exact ((le_othersMax y hj).trans h.le)
  · exact lt_of_le_of_lt (le_othersMax y (ne_of_lt hj)) h
lemma othersMax_update {k : ℕ} (y : Fin k → ℝ≥0) (i : Fin k) (t : ℝ≥0) :
    othersMax (Function.update y i t) i = othersMax y i := by
  unfold othersMax
  congr 1; funext j
  split_ifs with h
  · rfl
  · simp [Function.update_of_ne h]
lemma secondHighest_eq {k : ℕ} (y : Fin k → ℝ≥0) {i0 : Fin k} (h : IsWin y i0) :
    secondHighest y = othersMax y i0 := by
  classical
  apply le_antisymm
  · unfold secondHighest
    refine Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
    split_ifs with hij
    · exact bot_le
    · by_cases hi : i = i0
      · subst hi
        exact (min_le_right _ _).trans (le_othersMax y (Ne.symm hij))
      · exact (min_le_left _ _).trans (le_othersMax y hi)
  · unfold othersMax secondHighest
    refine Finset.sup_le fun j _ => ?_
    split_ifs with hj
    · exact bot_le
    · have h1 := Finset.le_sup (f := fun j => if i0 = j then (0 : ℝ≥0) else min (y i0) (y j))
        (Finset.mem_univ j)
      have h2 := Finset.le_sup (f := fun i => Finset.univ.sup fun j =>
        if i = j then (0 : ℝ≥0) else min (y i) (y j)) (Finset.mem_univ i0)
      simp only [Ne.symm hj, if_false, min_eq_right (h.1 j)] at h1
      convert h1.trans h2 using 2
lemma measurableSet_win {k : ℕ} (i : Fin k) : MeasurableSet {y : Fin k → ℝ≥0 | IsWin y i} := by
  have : {y : Fin k → ℝ≥0 | IsWin y i} =
      (⋂ j, {y : Fin k → ℝ≥0 | y j ≤ y i}) ∩ ⋂ j, {y : Fin k → ℝ≥0 | j < i → y j < y i} := by
    ext y; simp [IsWin]
  rw [this]
  refine (MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j)
    (measurable_pi_apply i)).inter (MeasurableSet.iInter fun j => ?_)
  by_cases hj : j < i
  · simpa [hj] using measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  · simp [hj]
lemma measurable_othersMax {k : ℕ} (i : Fin k) :
    Measurable fun y : Fin k → ℝ≥0 => othersMax y i := by
  classical
  unfold othersMax
  have : ∀ s : Finset (Fin k), Measurable fun y : Fin k → ℝ≥0 =>
      s.sup fun j => if j = i then 0 else y j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sup_insert]
      refine Measurable.sup ?_ ih
      split_ifs
      · exact measurable_const
      · exact measurable_pi_apply a
  exact this _
lemma spa_admissible (k : ℕ) : (spa k).IsAdmissible := by
  classical
  refine ⟨fun i => ⟨?_, ?_⟩, fun v i => ⟨?_, ?_⟩, fun v => ?_, fun v i => ?_, fun v i t => ?_⟩
  · exact Measurable.ite (measurableSet_win i) measurable_const measurable_const
  · exact Measurable.ite (measurableSet_win i)
      (measurable_coe_nnreal_real.comp (measurable_othersMax i)) measurable_const
  · show 0 ≤ (if IsWin v i then (1 : ℝ) else 0); split_ifs <;> norm_num
  · show 0 ≤ (if IsWin v i then (othersMax v i : ℝ) else 0); split_ifs
    · exact NNReal.coe_nonneg _
    · exact le_rfl
  · show ∑ i, (if IsWin v i then (1 : ℝ) else 0) ≤ 1
    rw [Finset.sum_boole]
    have : (Finset.univ.filter fun i => IsWin v i).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb => win_unique v (by simpa using ha) (by simpa using hb)
    exact_mod_cast this
  · show 0 ≤ (v i : ℝ) * (if IsWin v i then (1 : ℝ) else 0) -
      (if IsWin v i then (othersMax v i : ℝ) else 0)
    split_ifs with h
    · have := othersMax_le_of_win v h
      simp only [mul_one, sub_nonneg]; exact_mod_cast this
    · simp
  · show (v i : ℝ) * (if IsWin (Function.update v i t) i then (1 : ℝ) else 0) -
        (if IsWin (Function.update v i t) i then (othersMax (Function.update v i t) i : ℝ) else 0) ≤
      (v i : ℝ) * (if IsWin v i then (1 : ℝ) else 0) -
        (if IsWin v i then (othersMax v i : ℝ) else 0)
    rw [othersMax_update]
    have hR : 0 ≤ (v i : ℝ) * (if IsWin v i then (1 : ℝ) else 0) -
        (if IsWin v i then (othersMax v i : ℝ) else 0) := by
      split_ifs with h
      · have := othersMax_le_of_win v h
        simp only [mul_one, sub_nonneg]; exact_mod_cast this
      · simp
    by_cases hgt : othersMax v i < v i
    · have hw := win_of_gt v hgt
      simp only [if_pos hw, mul_one]
      split_ifs
      · simp
      · simp only [mul_zero, sub_zero, sub_nonneg]; exact_mod_cast hgt.le
    · push Not at hgt
      have hgt' : (v i : ℝ) ≤ othersMax v i := by exact_mod_cast hgt
      refine le_trans ?_ hR
      split_ifs <;> simp; linarith
lemma spa_revenue (k : ℕ) (hk : 0 < k) (F : Measure ℝ≥0) :
    scalarAuctionRevenue F (spa k) =
      ∫⁻ y, (secondHighest y : ℝ≥0∞) ∂Measure.pi (fun _ : Fin k => F) := by
  classical
  unfold scalarAuctionRevenue
  rw [← lintegral_finsetSum _ fun i _ => ?_]
  · refine lintegral_congr fun y => ?_
    obtain ⟨i0, h0⟩ := win_exists hk y
    rw [Finset.sum_eq_single i0]
    · show ENNReal.ofReal (if IsWin y i0 then (othersMax y i0 : ℝ) else 0) = _
      rw [if_pos h0, ENNReal.ofReal_coe_nnreal, secondHighest_eq y h0]
    · intro b _ hb
      show ENNReal.ofReal (if IsWin y b then (othersMax y b : ℝ) else 0) = 0
      rw [if_neg fun hw => hb (win_unique y hw h0)]; simp
    · simp
  · exact ((spa_admissible k).1 i).2.ennreal_ofReal
end BK_L21
theorem solution {ι : Type} [Fintype ι]
    (ν : ι → Measure ℝ≥0) [∀ j, IsProbabilityMeasure (ν j)]
    (hfinite : ∀ j, BulowKlemperer429.Bundling.postedRevenue (ν j) < ⊤) (k : ℕ) (hk : 2 ≤ k) :
    BulowKlemperer429.Bundling.BREV ν ≤ (Fintype.card ι : ℝ≥0∞) * BulowKlemperer429.Bundling.SREV ν ∧
    (Fintype.card ι : ℝ≥0∞) * BulowKlemperer429.Bundling.SREV ν < ⊤ ∧
    BulowKlemperer429.Bundling.BSPA k ν ≤ BulowKlemperer429.Bundling.BREVk k ν ∧
    BulowKlemperer429.Bundling.BREVk k ν ≤ (k : ℝ≥0∞) * BulowKlemperer429.Bundling.BREV ν := by
  have hF : IsProbabilityMeasure (BulowKlemperer429.Bundling.bundleLaw ν) := by
    unfold BulowKlemperer429.Bundling.bundleLaw
    exact Measure.isProbabilityMeasure_map (by unfold BulowKlemperer429.Bundling.totalValue; fun_prop)
  refine ⟨BK_L21.brev_le ν, ?_, ?_, ?_⟩
  · refine ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ?_
    unfold BulowKlemperer429.Bundling.SREV
    exact ENNReal.sum_lt_top.2 fun j _ => hfinite j
  · unfold BulowKlemperer429.Bundling.BREVk BulowKlemperer429.Bundling.REVk
      BulowKlemperer429.Bundling.BSPA
    rw [← BK_L21.spa_revenue k (by omega)]
    exact le_iSup₂ (f := fun (A : BulowKlemperer429.Bundling.ScalarAuction k) (_ : A.IsAdmissible) =>
      BulowKlemperer429.Bundling.scalarAuctionRevenue _ A) _ (BK_L21.spa_admissible k)
  · exact BK_L21.revk_le k _
