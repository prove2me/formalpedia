-- Prove2me | solution 1 for BramsonQueueing.Instability.no_simultaneous_completions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:19:33.806411+00:00
-- url     : https://prove2.me/submissions/7dd6fbe7-68de-485a-8d42-30b1351adc27

import Mathlib
import Definitions.hex_90.hex_f2.Def_BramsonQueueing_Instability_LuKumarRun

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace BQ2_SSL
open BramsonQueueing.Instability

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
  {d : LuKumarParameters}

lemma tail (p : LuKumarPrimitives Ω d) (k : Fin 4) (n : ℕ) (x : ℝ) :
    ℙ {ω | x < p.V k n ω} = ENNReal.ofReal (Real.exp (-(max x 0) / d.m k)) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_left hx]; exact p.exponential k n x hx
  · rw [max_eq_right hx.le]
    simp only [neg_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one]
    have hm : MeasurableSet {ω | x < p.V k n ω} :=
      measurableSet_lt measurable_const (p.service_measurable k n)
    have h0 : ∀ᵐ ω, x < p.V k n ω := by
      filter_upwards [p.service_positive] with ω h
      exact hx.trans (h k n)
    rw [ae_iff] at h0
    exact (prob_compl_eq_zero_iff hm).1 (by simpa [Set.compl_ofPred] using h0)

lemma map_Ioi (p : LuKumarPrimitives Ω d) (k : Fin 4) (n : ℕ) (x : ℝ) :
    (Measure.map (p.V k n) ℙ) (Ioi x) = ENNReal.ofReal (Real.exp (-(max x 0) / d.m k)) := by
  rw [Measure.map_apply (p.service_measurable k n) measurableSet_Ioi]
  exact tail p k n x

lemma identDistrib (p : LuKumarPrimitives Ω d) (k : Fin 4) (n : ℕ) :
    IdentDistrib (p.V k n) (p.V k 0) ℙ ℙ where
  aemeasurable_fst := (p.service_measurable k n).aemeasurable
  aemeasurable_snd := (p.service_measurable k 0).aemeasurable
  map_eq := by
    have : IsProbabilityMeasure (Measure.map (p.V k n) ℙ) :=
      Measure.isProbabilityMeasure_map (p.service_measurable k n).aemeasurable
    have : IsProbabilityMeasure (Measure.map (p.V k 0) ℙ) :=
      Measure.isProbabilityMeasure_map (p.service_measurable k 0).aemeasurable
    refine Measure.ext_of_Iic _ _ (fun a => ?_)
    rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
      prob_compl_eq_one_sub measurableSet_Ioi, map_Ioi, map_Ioi]

lemma lintegral_V (p : LuKumarPrimitives Ω d) (k : Fin 4) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (p.V k n ω) = ENNReal.ofReal (d.m k) := by
  have hm := d.m_pos k
  have hnn : 0 ≤ᵐ[ℙ] p.V k n := by
    filter_upwards [p.service_positive] with ω h using (h k n).le
  rw [lintegral_eq_lintegral_meas_lt ℙ hnn (p.service_measurable k n).aemeasurable]
  have h1 : ∫⁻ t in Ioi (0:ℝ), ℙ {a | t < p.V k n a}
      = ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp ((-(d.m k)⁻¹) * t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [tail, max_eq_left (le_of_lt ht)]
    congr 2; field_simp
  have hneg : -(d.m k)⁻¹ < 0 := by simp [hm]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi hneg 0)
    (Eventually.of_forall (fun _ => (Real.exp_pos _).le)), integral_exp_mul_Ioi hneg 0]
  congr 1; field_simp; simp

lemma integrable_V (p : LuKumarPrimitives Ω d) (k : Fin 4) (n : ℕ) :
    Integrable (p.V k n) ℙ := by
  have hnn : 0 ≤ᵐ[ℙ] p.V k n := by
    filter_upwards [p.service_positive] with ω h using (h k n).le
  refine ⟨(p.service_measurable k n).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn, lintegral_V]
  exact ENNReal.ofReal_lt_top

lemma integral_V (p : LuKumarPrimitives Ω d) (k : Fin 4) (n : ℕ) :
    ∫ ω, p.V k n ω = d.m k := by
  have hnn : 0 ≤ᵐ[ℙ] p.V k n := by
    filter_upwards [p.service_positive] with ω h using (h k n).le
  rw [integral_eq_lintegral_of_nonneg_ae hnn (p.service_measurable k n).aestronglyMeasurable,
    lintegral_V, ENNReal.toReal_ofReal (d.m_pos k).le]

lemma exp_atomless (p : LuKumarPrimitives Ω d) (k : Fin 4) (n : ℕ) (x : ℝ) :
    ℙ {ω | p.V k n ω = x} = 0 := by
  have hident := identDistrib p k n

  set μ := Measure.map (p.V k n) ℙ with hμ
  have : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (p.service_measurable k n).aemeasurable
  have hpre : ℙ {ω | p.V k n ω = x} = μ {x} := by
    rw [hμ, Measure.map_apply (p.service_measurable k n) (measurableSet_singleton x)]; rfl
  rw [hpre]

  have hcont : Continuous (fun y : ℝ => Real.exp (-(max y 0) / d.m k)) := by fun_prop
  have hlim : Tendsto (fun ε : ℝ => μ (Ioi (x - ε))) (nhdsWithin 0 (Ioi 0))
      (nhds (ENNReal.ofReal (Real.exp (-(max x 0) / d.m k)))) := by
    have : Tendsto (fun ε : ℝ => x - ε) (nhdsWithin 0 (Ioi 0)) (nhds x) := by
      have h : Tendsto (fun ε : ℝ => x - ε) (nhds 0) (nhds (x - 0)) :=
        (continuous_const.sub continuous_id).tendsto 0
      simpa using h.mono_left nhdsWithin_le_nhds
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp ((hcont.tendsto x).comp this)
    refine h2.congr (fun ε => ?_)
    simp only [Function.comp, hμ, map_Ioi]
  have hle : ∀ ε > 0, μ {x} ≤ μ (Ioi (x - ε)) - μ (Ioi x) := by
    intro ε hε
    rw [ENNReal.le_sub_iff_add_le_right (measure_ne_top _ _) (measure_mono (Ioi_subset_Ioi
      (by linarith)))]
    rw [← measure_union (by simp) measurableSet_Ioi]
    apply measure_mono
    intro y hy
    rcases hy with hy | hy
    · simp only [mem_singleton_iff] at hy; subst hy; simp; linarith
    · simp only [mem_Ioi] at hy ⊢; linarith
  have hlim2 : Tendsto (fun ε : ℝ => μ (Ioi (x - ε)) - μ (Ioi x)) (nhdsWithin 0 (Ioi 0))
      (nhds 0) := by
    have := ENNReal.Tendsto.sub hlim (tendsto_const_nhds (x := μ (Ioi x))) (Or.inr (measure_ne_top _ _))
    have e : ENNReal.ofReal (Real.exp (-(max x 0) / d.m k)) - μ (Ioi x) = 0 := by
      rw [hμ, map_Ioi, tsub_self]
    rwa [e] at this
  refine le_antisymm (ge_of_tendsto hlim2 ?_) bot_le
  filter_upwards [self_mem_nhdsWithin] with ε hε using hle ε hε

end BQ2_SSL

namespace BQ2_NSC

open MeasureTheory ProbabilityTheory Filter Set BramsonQueueing.Instability
open scoped ENNReal Topology

def arr (A : ℝ → ℕ) (C : Fin 4 → ℝ → ℕ) (k : Fin 4) (t : ℝ) : ℕ :=
  if k = 0 then A t else if k = 1 then C 0 t else if k = 2 then C 1 t else C 2 t

noncomputable def S (V : Fin 4 → ℕ → ℝ) (k : Fin 4) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, V k i

noncomputable def alloc (Z : ℝ → Fin 4 → ℕ) (k : Fin 4) (t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t, serviceRate (Z s) k

structure Good (Z : ℝ → Fin 4 → ℕ) (C : Fin 4 → ℝ → ℕ) (A : ℝ → ℕ) (V : Fin 4 → ℕ → ℝ)
    (z₀ : Fin 4 → ℕ) : Prop where
  Zmeas : Measurable Z
  Amono : Monotone A
  Vpos : ∀ k n, 0 < V k n
  Cmono : ∀ k, MonotoneOn (C k) (Ici 0)
  Zrc : ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt Z (Ici t) t
  cons : ∀ t : ℝ, 0 ≤ t → ∀ k, Z t k + C k t = z₀ k + arr A C k t
  clock : ∀ t : ℝ, 0 ≤ t → ∀ k, S V k (C k t) ≤ alloc Z k t ∧ alloc Z k t < S V k (C k t + 1)

lemma rate01 (z : Fin 4 → ℕ) (k : Fin 4) : serviceRate z k = 0 ∨ serviceRate z k = 1 := by
  unfold serviceRate; split_ifs <;> simp

lemma rate_nonneg (z : Fin 4 → ℕ) (k : Fin 4) : 0 ≤ serviceRate z k := by
  rcases rate01 z k with h | h <;> rw [h] <;> norm_num

lemma rate_le_one (z : Fin 4 → ℕ) (k : Fin 4) : serviceRate z k ≤ 1 := by
  rcases rate01 z k with h | h <;> rw [h] <;> norm_num

variable {Z : ℝ → Fin 4 → ℕ} {C : Fin 4 → ℝ → ℕ} {A : ℝ → ℕ} {V : Fin 4 → ℕ → ℝ}
  {z₀ : Fin 4 → ℕ}

lemma rate_meas (hZ : Measurable Z) (k : Fin 4) : Measurable (fun s => serviceRate (Z s) k) :=
  (measurable_of_countable (fun z : Fin 4 → ℕ => serviceRate z k)).comp hZ

lemma rate_ii (hZ : Measurable Z) (k : Fin 4) (a b : ℝ) :
    IntervalIntegrable (fun s => serviceRate (Z s) k) volume a b := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun
    (rate_meas hZ k).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun s => ?_)
  simp only [Real.norm_eq_abs, abs_one]
  rw [abs_of_nonneg (rate_nonneg _ _)]; exact rate_le_one _ _

lemma alloc_zero (k : Fin 4) : alloc Z k 0 = 0 := by simp [alloc]

lemma piece (hZ : Measurable Z) (k : Fin 4) {a b : ℝ} (hab : a ≤ b) (z : Fin 4 → ℕ)
    (hz : ∀ s ∈ Ico a b, Z s = z) :
    alloc Z k b - alloc Z k a = serviceRate z k * (b - a) := by
  unfold alloc
  rw [intervalIntegral.integral_interval_sub_left (rate_ii hZ k 0 b) (rate_ii hZ k 0 a)]
  have : ∫ s in a..b, serviceRate (Z s) k = ∫ _ in a..b, serviceRate z k := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ b := by
      rw [ae_iff]; simp
    filter_upwards [hne] with x hx hxI
    rw [uIoc_of_le hab] at hxI
    rw [hz x ⟨hxI.1.le, lt_of_le_of_ne hxI.2 hx⟩]
  rw [this, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

lemma S_succ (k : Fin 4) (n : ℕ) : S V k (n + 1) = S V k n + V k n := by
  simp [S, Finset.sum_range_succ]

lemma S_strictMono (hV : ∀ k n, 0 < V k n) (k : Fin 4) : StrictMono (S V k) := by
  apply strictMono_nat_of_lt_succ
  intro n; rw [S_succ]; linarith [hV k n]

lemma S_mono (hV : ∀ k n, 0 < V k n) (k : Fin 4) : Monotone (S V k) :=
  (S_strictMono hV k).monotone

lemma rightConst (h : Good Z C A V z₀) {t : ℝ} (ht : 0 ≤ t) :
    ∃ δ > 0, ∀ s ∈ Ico t (t + δ), Z s = Z t := by
  have h1 : ∀ᶠ s in 𝓝[≥] t, Z s = Z t :=
    (h.Zrc t ht).eventually (isOpen_discrete {Z t} |>.mem_nhds rfl)
  rcases (mem_nhdsGE_iff_exists_Ico_subset).1 h1 with ⟨u, hu, hsub⟩
  refine ⟨u - t, by simpa using hu, fun s hs => hsub ?_⟩
  simpa using hs

lemma leftConstNat (f : ℝ → ℕ) (hf : MonotoneOn f (Ici 0)) {t : ℝ} (ht : 0 < t) :
    ∃ s₀ ∈ Ico 0 t, ∀ s ∈ Ico s₀ t, f s = f s₀ := by
  set T := f '' Ico 0 t
  have hne : T.Nonempty := ⟨f 0, 0, ⟨le_rfl, ht⟩, rfl⟩
  have hbdd : BddAbove T := ⟨f t, by
    rintro _ ⟨s, hs, rfl⟩; exact hf hs.1 (show (0:ℝ) ≤ t from ht.le) hs.2.le⟩
  obtain ⟨s₀, hs₀, hfs₀⟩ := Nat.sSup_mem hne hbdd
  refine ⟨s₀, hs₀, fun s hs => le_antisymm ?_ (hf hs₀.1 (le_trans hs₀.1 hs.1) hs.1)⟩
  rw [hfs₀]; exact le_csSup hbdd ⟨s, ⟨le_trans hs₀.1 hs.1, hs.2⟩, rfl⟩

lemma leftConst (h : Good Z C A V z₀) {t : ℝ} (ht : 0 < t) :
    ∃ s₀ ∈ Ico 0 t, ∀ s ∈ Ico s₀ t, Z s = Z s₀ ∧ A s = A s₀ ∧ ∀ k, C k s = C k s₀ := by
  obtain ⟨a, ha, hA⟩ := leftConstNat A (h.Amono.monotoneOn _) ht
  obtain ⟨b0, hb0, h0⟩ := leftConstNat (C 0) (h.Cmono 0) ht
  obtain ⟨b1, hb1, h1⟩ := leftConstNat (C 1) (h.Cmono 1) ht
  obtain ⟨b2, hb2, h2⟩ := leftConstNat (C 2) (h.Cmono 2) ht
  obtain ⟨b3, hb3, h3⟩ := leftConstNat (C 3) (h.Cmono 3) ht
  set s₀ := max a (max b0 (max b1 (max b2 b3)))
  have hs₀ : s₀ ∈ Ico 0 t := ⟨le_trans ha.1 (le_max_left _ _), by
    simp only [s₀, max_lt_iff]; exact ⟨ha.2, hb0.2, hb1.2, hb2.2, hb3.2⟩⟩
  have key : ∀ s ∈ Ico s₀ t, A s = A s₀ ∧ ∀ k, C k s = C k s₀ := by
    intro s hs
    have hle : ∀ x ∈ Ico s₀ t, a ≤ x ∧ b0 ≤ x ∧ b1 ≤ x ∧ b2 ≤ x ∧ b3 ≤ x := by
      intro x hx; have := hx.1; simp only [s₀, max_le_iff] at this; exact this
    obtain ⟨ea, e0, e1, e2, e3⟩ := hle s hs
    obtain ⟨fa, f0, f1, f2, f3⟩ := hle s₀ ⟨le_rfl, hs₀.2⟩
    refine ⟨by rw [hA s ⟨ea, hs.2⟩, hA s₀ ⟨fa, hs₀.2⟩], fun k => ?_⟩
    fin_cases k
    · simp only [Fin.zero_eta]; rw [h0 s ⟨e0, hs.2⟩, h0 s₀ ⟨f0, hs₀.2⟩]
    · simp only [Fin.mk_one]; rw [h1 s ⟨e1, hs.2⟩, h1 s₀ ⟨f1, hs₀.2⟩]
    · show C 2 s = C 2 s₀; rw [h2 s ⟨e2, hs.2⟩, h2 s₀ ⟨f2, hs₀.2⟩]
    · show C 3 s = C 3 s₀; rw [h3 s ⟨e3, hs.2⟩, h3 s₀ ⟨f3, hs₀.2⟩]
  refine ⟨s₀, hs₀, fun s hs => ⟨?_, key s hs⟩⟩
  obtain ⟨hAs, hCs⟩ := key s hs
  funext k
  have e1 := h.cons s (le_trans hs₀.1 hs.1) k
  have e2 := h.cons s₀ hs₀.1 k
  have harr : arr A C k s = arr A C k s₀ := by simp only [arr, hAs, hCs]
  rw [harr, hCs k] at e1; omega

lemma Z_eq_of_counts (h : Good Z C A V z₀) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : A t = A s) (hC : ∀ k, C k t = C k s) : Z t = Z s := by
  funext k
  have e1 := h.cons t ht k
  have e2 := h.cons s hs k
  have harr : arr A C k t = arr A C k s := by simp only [arr, hA, hC]
  rw [harr, hC k] at e1; omega

lemma jump (h : Good Z C A V z₀) {t s₀ : ℝ} (ht : 0 < t) (hs₀ : s₀ ∈ Ico 0 t)
    (hc : ∀ s ∈ Ico s₀ t, Z s = Z s₀ ∧ A s = A s₀ ∧ ∀ k, C k s = C k s₀) (k : Fin 4)
    (hjk : C k s₀ < C k t) :
    serviceRate (Z s₀) k = 1 ∧ alloc Z k t = S V k (C k t) := by
  have hpiece : ∀ s ∈ Ico s₀ t, alloc Z k t - alloc Z k s = serviceRate (Z s₀) k * (t - s) := by
    intro s hs
    exact piece h.Zmeas k hs.2.le (Z s₀) (fun u hu => (hc u ⟨le_trans hs.1 hu.1, hu.2⟩).1)
  have hS : S V k (C k s₀ + 1) ≤ S V k (C k t) := S_mono h.Vpos k hjk
  have hct := (h.clock t ht.le k).1
  have hrate : serviceRate (Z s₀) k = 1 := by
    rcases rate01 (Z s₀) k with h0 | h1
    · exfalso
      have := hpiece s₀ ⟨le_rfl, hs₀.2⟩
      rw [h0, zero_mul, sub_eq_zero] at this
      have := (h.clock s₀ hs₀.1 k).2
      linarith
    · exact h1
  refine ⟨hrate, le_antisymm ?_ hct⟩
  refine le_trans ?_ hS
  refine le_of_forall_pos_lt_add (fun ε hε => ?_)
  set s := max s₀ (t - ε / 2)
  have hs : s ∈ Ico s₀ t := ⟨le_max_left _ _, max_lt hs₀.2 (by linarith)⟩
  have e := hpiece s hs
  rw [hrate, one_mul] at e
  have hcl := (h.clock s (le_trans hs₀.1 hs.1) k).2
  rw [(hc s hs).2.2 k] at hcl
  have : t - s ≤ ε / 2 := by have := le_max_right s₀ (t - ε / 2); linarith
  linarith

lemma S_mem (G : AddSubgroup ℝ) (k : Fin 4) (i : ℕ)
    (hGV : ∀ j m, (j, m) ≠ (k, i) → V j m ∈ G) (j : Fin 4) (m : ℕ) (hm : j = k → m ≤ i) :
    S V j m ∈ G := by
  unfold S
  refine G.sum_mem (fun l hl => hGV j l ?_)
  intro he
  simp only [Prod.mk.injEq] at he
  have := hm he.1
  have := Finset.mem_range.1 hl
  omega

lemma rate_mul_mem (G : AddSubgroup ℝ) (z : Fin 4 → ℕ) (j : Fin 4) {t : ℝ} (ht : t ∈ G) :
    serviceRate z j * t ∈ G := by
  rcases rate01 z j with h | h <;> rw [h]
  · simpa using G.zero_mem
  · simpa using ht

lemma inv_main (h : Good Z C A V z₀) (G : AddSubgroup ℝ) (k : Fin 4) (i : ℕ)
    (hGV : ∀ j m, (j, m) ≠ (k, i) → V j m ∈ G)
    (hGA : ∀ t : ℝ, 0 < t → (∀ s ∈ Ico (0:ℝ) t, A s < A t) → t ∈ G) :
    ∀ t : ℝ, 0 ≤ t → C k t ≤ i → ∀ j, alloc Z j t - serviceRate (Z t) j * t ∈ G := by
  by_contra hcon
  push Not at hcon
  set F := {t : ℝ | 0 ≤ t ∧ C k t ≤ i ∧ ∃ j, alloc Z j t - serviceRate (Z t) j * t ∉ G}
  obtain ⟨t₁, ht₁0, ht₁i, ht₁⟩ := hcon
  have hF1 : t₁ ∈ F := ⟨ht₁0, ht₁i, ht₁⟩
  have hbdd : BddBelow F := ⟨0, fun x hx => hx.1⟩
  set τ := sInf F
  have hτ0 : 0 ≤ τ := le_csInf ⟨t₁, hF1⟩ (fun x hx => hx.1)
  have hτle : ∀ f ∈ F, τ ≤ f := fun f hf => csInf_le hbdd hf
  have hCτ : C k τ ≤ i := le_trans (h.Cmono k hτ0 ht₁0 (hτle t₁ hF1)) ht₁i
  have hbelow : ∀ s, 0 ≤ s → s < τ → ∀ j, alloc Z j s - serviceRate (Z s) j * s ∈ G := by
    intro s hs hsτ j
    by_contra hj
    have : s ∈ F := ⟨hs, le_trans (h.Cmono k hs hτ0 hsτ.le) hCτ, j, hj⟩
    linarith [hτle s this]

  have hInvτ : ∀ j, alloc Z j τ - serviceRate (Z τ) j * τ ∈ G := by
    rcases eq_or_lt_of_le hτ0 with h0 | hpos
    · intro j; rw [← h0, alloc_zero]; simpa using G.zero_mem
    obtain ⟨s₀, hs₀, hc⟩ := leftConst h hpos
    have hleft : ∀ j, alloc Z j τ - serviceRate (Z s₀) j * τ ∈ G := by
      intro j
      have e := piece h.Zmeas j hs₀.2.le (Z s₀) (fun u hu => (hc u hu).1)
      have hm := hbelow s₀ hs₀.1 hs₀.2 j
      have : alloc Z j τ - serviceRate (Z s₀) j * τ
          = alloc Z j s₀ - serviceRate (Z s₀) j * s₀ := by linarith
      rw [this]; exact hm
    by_cases hZ : Z τ = Z s₀
    · rw [hZ]; exact hleft
    have hτG : τ ∈ G := by
      by_cases hAeq : A τ = A s₀
      · have : ∃ j, C j τ ≠ C j s₀ := by
          by_contra hn; push Not at hn
          exact hZ (Z_eq_of_counts h hs₀.1 hτ0 hAeq hn)
        obtain ⟨j, hj⟩ := this
        have hlt : C j s₀ < C j τ :=
          lt_of_le_of_ne (h.Cmono j hs₀.1 hτ0 hs₀.2.le) (Ne.symm hj)
        obtain ⟨hr, ha⟩ := jump h hpos hs₀ hc j hlt
        have hSm : S V j (C j τ) ∈ G :=
          S_mem G k i hGV j _ (fun hjk => by subst hjk; exact hCτ)
        have h1 := hleft j
        rw [hr, ha, one_mul] at h1
        have := G.sub_mem hSm h1
        simpa using this
      · apply hGA τ hpos
        intro s hs
        have hle : A s₀ ≤ A τ := h.Amono hs₀.2.le
        have hlt : A s₀ < A τ := lt_of_le_of_ne hle (Ne.symm hAeq)
        rcases lt_or_ge s s₀ with hss | hss
        · exact lt_of_le_of_lt (h.Amono hss.le) hlt
        · rw [(hc s ⟨hss, hs.2⟩).2.1]; exact hlt
    intro j
    have e1 := hleft j
    have e2 := rate_mul_mem G (Z s₀) j hτG
    have e3 := rate_mul_mem G (Z τ) j hτG
    have := G.sub_mem (G.add_mem e1 e2) e3
    convert this using 1; ring

  obtain ⟨δ, hδ, hconst⟩ := rightConst h hτ0
  obtain ⟨f, hfF, hfδ⟩ : ∃ f ∈ F, f < τ + δ := exists_lt_of_csInf_lt ⟨t₁, hF1⟩ (by linarith)
  have hτf := hτle f hfF
  obtain ⟨_, _, j, hj⟩ := hfF
  apply hj
  have hZf : Z f = Z τ := hconst f ⟨hτf, hfδ⟩
  have e := piece h.Zmeas j hτf (Z τ) (fun u hu => hconst u ⟨hu.1, lt_trans hu.2 hfδ⟩)
  have : alloc Z j f - serviceRate (Z f) j * f = alloc Z j τ - serviceRate (Z τ) j * τ := by
    rw [hZf]; linarith
  rw [this]; exact hInvτ j

lemma coincidence (h : Good Z C A V z₀) (G : Fin 4 → ℕ → AddSubgroup ℝ)
    (hGV : ∀ k i j m, (j, m) ≠ (k, i) → V j m ∈ G k i)
    (hGA : ∀ k i, ∀ t : ℝ, 0 < t → (∀ s ∈ Ico (0:ℝ) t, A s < A t) → t ∈ G k i)
    (k l : Fin 4) (hkl : k ≠ l) (t : ℝ) (ht : 0 < t)
    (hk : ∀ s ∈ Ico (0:ℝ) t, C k s < C k t) (hl : ∀ s ∈ Ico (0:ℝ) t, C l s < C l t) :
    ∃ k i, V k i ∈ G k i := by
  obtain ⟨s₀, hs₀, hc⟩ := leftConst h ht
  have hk0 := hk s₀ hs₀
  have hl0 := hl s₀ hs₀
  set n := C k t
  obtain ⟨i, hi⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  refine ⟨k, i, ?_⟩
  have hinv := inv_main h (G k i) k i (hGV k i) (hGA k i) s₀ hs₀.1 (by omega)
  have hleft : ∀ j, alloc Z j t - serviceRate (Z s₀) j * t ∈ G k i := by
    intro j
    have e := piece h.Zmeas j hs₀.2.le (Z s₀) (fun u hu => (hc u hu).1)
    have : alloc Z j t - serviceRate (Z s₀) j * t
        = alloc Z j s₀ - serviceRate (Z s₀) j * s₀ := by linarith
    rw [this]; exact hinv j
  obtain ⟨hrl, hal⟩ := jump h ht hs₀ hc l hl0
  obtain ⟨hrk, hak⟩ := jump h ht hs₀ hc k hk0
  have hSl : S V l (C l t) ∈ G k i := S_mem (G k i) k i (hGV k i) l _ (fun e => absurd e.symm hkl)
  have htG : t ∈ G k i := by
    have h1 := hleft l
    rw [hrl, hal, one_mul] at h1
    simpa using (G k i).sub_mem hSl h1
  have hSk : S V k n ∈ G k i := by
    have h1 := hleft k
    rw [hrk, hak, one_mul] at h1
    simpa using (G k i).add_mem h1 htG
  rw [hi, S_succ] at hSk
  have hSi : S V k i ∈ G k i := S_mem (G k i) k i (hGV k i) k i (fun _ => le_rfl)
  simpa using (G k i).sub_mem hSk hSi

end BQ2_NSC

namespace BQ2_NSC

open MeasureTheory ProbabilityTheory Filter Set BramsonQueueing.Instability
open scoped ENNReal Topology

noncomputable def epochF (path : ℝ → ℕ) (q : ℕ) : ℝ :=
  (⨅ r : ℚ, if 0 ≤ r ∧ q ≤ path r then ENNReal.ofReal r else ⊤).toReal

lemma epochF_meas (q : ℕ) : Measurable (fun path : ℝ → ℕ => epochF path q) := by
  unfold epochF
  refine Measurable.ennreal_toReal (Measurable.iInf fun r => ?_)
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases h : (0:ℚ) ≤ r
  · simp only [h, true_and]
    exact measurableSet_le measurable_const (measurable_pi_apply _)
  · simp [h]

lemma epochF_jump {path : ℝ → ℕ} (hm : Monotone path) {t : ℝ} (ht : 0 < t)
    (hj : ∀ s ∈ Ico (0:ℝ) t, path s < path t) : epochF path (path t) = t := by
  unfold epochF
  have key : (⨅ r : ℚ, if 0 ≤ r ∧ path t ≤ path r then ENNReal.ofReal r else ⊤)
      = ENNReal.ofReal t := by
    apply le_antisymm
    · refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + ε by linarith [show (0:ℝ) < ε from hε])
      have hq0 : (0:ℚ) ≤ q := by exact_mod_cast (le_of_lt (lt_trans ht hq1))
      refine le_trans (iInf_le _ q) ?_
      rw [if_pos ⟨hq0, hm hq1.le⟩]
      rw [show ENNReal.ofReal t + (ε : ℝ≥0∞) = ENNReal.ofReal (t + ε) by
        rw [ENNReal.ofReal_add ht.le (NNReal.coe_nonneg ε)]; simp]
      exact ENNReal.ofReal_le_ofReal hq2.le
    · refine le_iInf (fun r => ?_)
      split_ifs with h
      · apply ENNReal.ofReal_le_ofReal
        by_contra hlt; push Not at hlt
        have := hj r ⟨by exact_mod_cast h.1, hlt⟩
        omega
      · exact le_top
  rw [key, ENNReal.toReal_ofReal ht.le]

abbrev ι := (Fin 4 × ℕ) ⊕ ℕ

noncomputable def genW (w : (ℝ → ℕ) × (Fin 4 × ℕ → ℝ)) : ι → ℝ :=
  Sum.elim w.2 (epochF w.1)

lemma genW_meas (j : ι) : Measurable (fun w : (ℝ → ℕ) × (Fin 4 × ℕ → ℝ) => genW w j) := by
  rcases j with g | q
  · exact (measurable_pi_apply g).comp measurable_snd
  · exact (epochF_meas q).comp measurable_fst

noncomputable def Φ (c : ι →₀ ℤ) (w : (ℝ → ℕ) × (Fin 4 × ℕ → ℝ)) : ℝ :=
  c.sum (fun j a => a • genW w j)

lemma Φ_meas (c : ι →₀ ℤ) : Measurable (Φ c) := by
  unfold Φ Finsupp.sum
  refine Finset.measurable_sum _ (fun j _ => ?_)
  simp only [zsmul_eq_mul]
  exact measurable_const.mul (genW_meas j)

lemma null_of_indep {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (Y1 : Ω → β) (Y2 : Ω → γ)
    (hX : Measurable X) (h1 : Measurable Y1) (h2 : Measurable Y2)
    (hi1 : IndepFun Y1 (fun ω => (X ω, Y2 ω)) μ) (hi2 : IndepFun X Y2 μ)
    (hat : ∀ x, μ {ω | X ω = x} = 0) (F : β × γ → ℝ) (hF : Measurable F) :
    μ {ω | X ω = F (Y1 ω, Y2 ω)} = 0 := by
  set D := {q : β × (ℝ × γ) | q.2.1 = F (q.1, q.2.2)}
  have hD : MeasurableSet D :=
    measurableSet_eq_fun (measurable_fst.comp measurable_snd)
      (hF.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hXY : Measurable (fun ω => (X ω, Y2 ω)) := hX.prodMk h2
  have hT : Measurable (fun ω => (Y1 ω, (X ω, Y2 ω))) := h1.prodMk hXY
  have hpre : {ω | X ω = F (Y1 ω, Y2 ω)} = (fun ω => (Y1 ω, (X ω, Y2 ω))) ⁻¹' D := rfl
  rw [hpre, ← Measure.map_apply hT hD,
    (indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable hXY.aemeasurable).1 hi1,
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable h2.aemeasurable).1 hi2,
    Measure.prod_apply hD]
  have hz : ∀ b, ((μ.map X).prod (μ.map Y2)) (Prod.mk b ⁻¹' D) = 0 := by
    intro b
    have hDb : MeasurableSet (Prod.mk b ⁻¹' D) := measurable_prodMk_left hD
    rw [Measure.prod_apply_symm hDb]
    have hz2 : ∀ c, (μ.map X) ((fun x => (x, c)) ⁻¹' (Prod.mk b ⁻¹' D)) = 0 := by
      intro c
      have : (fun x => (x, c)) ⁻¹' (Prod.mk b ⁻¹' D) = {F (b, c)} := by
        ext x; simp [D]
      rw [this, Measure.map_apply hX (measurableSet_singleton _)]
      exact hat _
    simp [hz2]
  simp [hz]

lemma indep_parts {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {d : LuKumarParameters} (p : LuKumarPrimitives Ω d) (k : Fin 4) (i : ℕ) :
    IndepFun (p.V k i) (fun ω (g : Fin 4 × ℕ) => if g = (k, i) then 0 else p.V g.1 g.2 ω) ℙ := by
  have hI := p.services_independent.iIndep
  have hle : ∀ kn : Fin 4 × ℕ, MeasurableSpace.comap (p.V kn.1 kn.2) inferInstance
      ≤ (inferInstance : MeasurableSpace Ω) :=
    fun kn => (p.service_measurable kn.1 kn.2).comap_le
  have h := indep_iSup_of_disjoint hle hI (S := {(k, i)}) (T := {(k, i)}ᶜ) disjoint_compl_right
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h ?_) ?_
  · set M := ⨆ j ∈ ({(k, i)} : Set (Fin 4 × ℕ))ᶜ, MeasurableSpace.comap (p.V j.1 j.2) inferInstance
    have hmeas : @Measurable Ω (Fin 4 × ℕ → ℝ) M _
        (fun ω (g : Fin 4 × ℕ) => if g = (k, i) then 0 else p.V g.1 g.2 ω) := by
      refine (@measurable_pi_iff Ω (Fin 4 × ℕ) (fun _ => ℝ) M _ _).2 (fun g => ?_)
      by_cases hg : g = (k, i)
      · simp only [hg, if_true]; exact @measurable_const _ _ _ M _
      · simp only [hg, if_false]
        exact (comap_measurable (p.V g.1 g.2)).mono
          (le_iSup₂_of_le (f := fun j (_ : j ∈ ({(k, i)} : Set (Fin 4 × ℕ))ᶜ) =>
            MeasurableSpace.comap (p.V j.1 j.2) inferInstance) g hg le_rfl) le_rfl
    exact hmeas.comap_le
  · exact le_iSup₂_of_le (f := fun j (_ : j ∈ ({(k, i)} : Set (Fin 4 × ℕ))) =>
          MeasurableSpace.comap (p.V j.1 j.2) inferInstance) (k, i) rfl le_rfl

noncomputable def Wmap {Ω : Type*} [MeasureSpace Ω] {d : LuKumarParameters}
    (p : LuKumarPrimitives Ω d) (k : Fin 4) (i : ℕ) (ω : Ω) :
    (ℝ → ℕ) × (Fin 4 × ℕ → ℝ) :=
  (fun t => p.A t ω, fun g => if g = (k, i) then 0 else p.V g.1 g.2 ω)

noncomputable def Gω {Ω : Type*} [MeasureSpace Ω] {d : LuKumarParameters}
    (p : LuKumarPrimitives Ω d) (k : Fin 4) (i : ℕ) (ω : Ω) : AddSubgroup ℝ :=
  (Submodule.span ℤ (Set.range (genW (Wmap p k i ω)))).toAddSubgroup

lemma null_main {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {d : LuKumarParameters} (p : LuKumarPrimitives Ω d) (k : Fin 4) (i : ℕ) :
    ℙ {ω | p.V k i ω ∈ Gω p k i ω} = 0 := by
  have hA : Measurable (fun ω => fun t => p.A t ω) :=
    measurable_pi_lambda _ (fun t => p.arrival_measurable.comp (measurable_const.prodMk measurable_id))
  have hV' : Measurable (fun ω (g : Fin 4 × ℕ) => if g = (k, i) then 0 else p.V g.1 g.2 ω) := by
    refine measurable_pi_iff.2 (fun g => ?_)
    by_cases hg : g = (k, i)
    · simp only [hg, if_true]; exact measurable_const
    · simp only [hg, if_false]; exact p.service_measurable _ _
  have hφ : Measurable (fun vf : Fin 4 → ℕ → ℝ =>
      (vf k i, fun g : Fin 4 × ℕ => if g = (k, i) then (0:ℝ) else vf g.1 g.2)) := by
    refine ((measurable_pi_apply i).comp (measurable_pi_apply k)).prodMk ?_
    refine measurable_pi_iff.2 (fun g => ?_)
    by_cases hg : g = (k, i)
    · simp only [hg, if_true]; exact measurable_const
    · simp only [hg, if_false]
      exact (measurable_pi_apply g.2).comp (measurable_pi_apply g.1)
  have hi1 := p.arrivals_services_independent.comp measurable_id hφ
  have hsub : {ω | p.V k i ω ∈ Gω p k i ω} ⊆
      ⋃ c : ι →₀ ℤ, {ω | p.V k i ω = Φ c ((fun t => p.A t ω),
        (fun g : Fin 4 × ℕ => if g = (k, i) then 0 else p.V g.1 g.2 ω))} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Gω, Submodule.mem_toAddSubgroup,
      Finsupp.mem_span_range_iff_exists_finsupp] at hω
    obtain ⟨c, hc⟩ := hω
    exact Set.mem_iUnion.2 ⟨c, hc.symm⟩
  refine measure_mono_null hsub (measure_iUnion_null (fun c => ?_))
  exact null_of_indep ℙ (p.V k i) (fun ω => fun t => p.A t ω) _ (p.service_measurable k i) hA hV'
    hi1 (indep_parts p k i) (fun x => BQ2_SSL.exp_atomless p k i x) (Φ c) (Φ_meas c)

end BQ2_NSC

open BramsonQueueing.Instability MeasureTheory BQ2_NSC in
theorem solution {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {d : LuKumarParameters} {p : LuKumarPrimitives Ω d}
    {z₀ : Fin 4 → ℕ} (r : LuKumarRun p z₀) :
    ∀ᵐ ω, ∀ k l : Fin 4, k ≠ l → ∀ t : ℝ, 0 < t →
      ¬ ((∀ s ∈ Set.Ico (0 : ℝ) t, r.C k s ω < r.C k t ω) ∧
         (∀ s ∈ Set.Ico (0 : ℝ) t, r.C l s ω < r.C l t ω)) := by
  have hnull : ∀ᵐ ω, ∀ k : Fin 4, ∀ i : ℕ, p.V k i ω ∉ Gω p k i ω := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro i
    exact measure_eq_zero_iff_ae_notMem.1 (null_main p k i)
  filter_upwards [r.dynamics, p.service_positive, hnull] with ω hdyn hpos hn
  intro k l hkl t ht hjump
  obtain ⟨_, hCm, hZrc, _, hcons, hclock⟩ := hdyn
  have hgood : Good (fun s => r.Z s ω) (fun k s => r.C k s ω) (fun s => p.A s ω)
      (fun k n => p.V k n ω) z₀ :=
    { Zmeas := r.queue_measurable.comp (measurable_id.prodMk measurable_const)
      Amono := p.poisson.2.1 ω
      Vpos := hpos
      Cmono := hCm
      Zrc := hZrc
      cons := hcons
      clock := hclock }
  obtain ⟨k', i', hk'⟩ := coincidence hgood (fun k i => Gω p k i ω)
    (fun k i j m hjm => by
      refine Submodule.subset_span ⟨Sum.inl (j, m), ?_⟩
      simp [genW, Wmap, hjm])
    (fun k i t ht hj => by
      refine Submodule.subset_span ⟨Sum.inr (p.A t ω), ?_⟩
      simp only [genW, Wmap, Sum.elim_inr]
      exact epochF_jump (p.poisson.2.1 ω) ht hj)
    k l hkl t ht hjump.1 hjump.2
  exact hn k' i' hk'
