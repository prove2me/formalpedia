-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.diffusionProcessRule_regular
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:05:01.151214+00:00
-- url     : https://prove2.me/submissions/d7016300-0e5d-4db6-9b77-7df265c570d1

import Mathlib
import Definitions.hex_3d.hex_50.Def_PowerOfDUniversality_Diffusion_Schemes
import Theorems.hex_22.hex_bd.Thm_PowerOfDUniversality_Diffusion_clock_expected_count

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion.RegularAux

open PowerOfDUniversality.Diffusion BellWilliams2001.ThresholdPolicy

/-- `sSup` of a set of naturals as an `iSup` of a countable family. -/
lemma sSup_eq_iSup_ite (p : ℕ → Prop) [DecidablePred p] :
    sSup {i | p i} = ⨆ i, (if p i then i else 0) := by
  set f : ℕ → ℕ := fun i => if p i then i else 0 with hf
  by_cases hb : BddAbove {i | p i}
  · obtain ⟨B, hB⟩ := hb
    have hbf : BddAbove (Set.range f) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨i, rfl⟩
      simp only [hf]; split_ifs with h
      · exact hB h
      · exact Nat.zero_le _
    apply le_antisymm
    · apply csSup_le'
      intro i hi
      have : f i = i := by simp [hf, show p i from hi]
      rw [← this]; exact le_ciSup hbf i
    · apply ciSup_le
      intro i
      simp only [hf]
      split_ifs with h
      · exact le_csSup ⟨B, hB⟩ h
      · exact Nat.zero_le _
  · have hbf : ¬ BddAbove (Set.range f) := by
      intro ⟨B, hB⟩
      apply hb
      refine ⟨B, fun i hi => ?_⟩
      have : f i = i := by simp [hf, show p i from hi]
      rw [← this]; exact hB ⟨i, rfl⟩
    rw [csSup_of_not_bddAbove hb, iSup, csSup_of_not_bddAbove hbf]

lemma measurable_sSup_nat {X : Type*} [MeasurableSpace X] (p : X → ℕ → Prop)
    (hp : ∀ i, MeasurableSet {x | p x i}) : Measurable (fun x => sSup {i | p x i}) := by
  classical
  have : (fun x => sSup {i | p x i}) = fun x => ⨆ i, (if p x i then i else 0) := by
    funext x; exact sSup_eq_iSup_ite (p x)
  rw [this]
  exact Measurable.iSup fun i => Measurable.ite (hp i) measurable_const measurable_const

lemma renewalCount_toNat (X : ℕ → ℝ) (t : ℝ) :
    (renewalCount X t).toNat = sSup {n | X n ≤ t} := by
  unfold renewalCount
  by_cases hb : BddAbove {n | X n ≤ t}
  · have key : (⨆ (n : ℕ) (_ : X n ≤ t), (n : ℕ∞)) = ((sSup {n | X n ≤ t} : ℕ) : ℕ∞) := by
      apply le_antisymm
      · apply iSup₂_le
        intro n hn
        exact_mod_cast le_csSup hb hn
      · rcases Set.eq_empty_or_nonempty {n | X n ≤ t} with he | hne
        · rw [he, csSup_empty]; simp
        · exact le_iSup₂_of_le (sSup {n | X n ≤ t}) (Nat.sSup_mem hne hb) le_rfl
    rw [key, ENat.toNat_natCast]
  · rw [csSup_of_not_bddAbove hb, csSup_empty]
    have : (⨆ (n : ℕ) (_ : X n ≤ t), (n : ℕ∞)) = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro m
      have : ¬ ∀ n, X n ≤ t → n ≤ m := fun h => hb ⟨m, h⟩
      push Not at this
      obtain ⟨n, hn, hmn⟩ := this
      exact le_iSup₂_of_le n hn (by exact_mod_cast hmn.le)
    rw [this]; rfl

lemma measurable_orderedLen (N c : ℕ) : Measurable (fun Q : ℕ → ℕ => orderedLen N Q c) := by
  unfold orderedLen
  apply measurable_sSup_nat
  intro i
  exact measurableSet_le measurable_const ((measurable_pi_apply i).add measurable_const)

lemma measurable_evalAt {α : Type*} [MeasurableSpace α] {X : Type*} [MeasurableSpace X]
    {F : X → ℕ → α} {g : X → ℕ} (hF : Measurable F) (hg : Measurable g) :
    Measurable (fun x => F x (g x)) := by
  have h1 : Measurable (fun p : (ℕ → α) × ℕ => p.1 p.2) :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  exact h1.comp (hF.prodMk hg)

lemma measurable_update' {X : Type*} [MeasurableSpace X] {F : X → ℕ → ℕ} {g : X → ℕ}
    {v : X → ℕ} (hF : Measurable F) (hg : Measurable g) (hv : Measurable v) :
    Measurable (fun x => Function.update (F x) (g x) (v x)) := by
  classical
  apply measurable_pi_lambda
  intro j
  have : (fun x => Function.update (F x) (g x) (v x) j) =
      fun x => if g x = j then v x else F x j := by
    funext x; simp [Function.update_apply, eq_comm]
  rw [this]
  exact Measurable.ite (hg (measurableSet_singleton j)) hv ((measurable_pi_apply j).comp hF)


lemma measurable_arrive (b : ℕ∞) (N c : ℕ) : Measurable (fun Q : ℕ → ℕ => arrive b N Q c) := by
  classical
  unfold arrive
  have hL := measurable_orderedLen N c
  refine Measurable.ite ?_ ?_ measurable_id
  · exact hL (MeasurableSet.of_discrete (s := {k : ℕ | (k : ℕ∞) < b}))
  · exact measurable_update' measurable_id (hL.add_const 1)
      ((measurable_evalAt measurable_id (hL.add_const 1)).add_const 1)

lemma measurable_depart (N c : ℕ) : Measurable (fun Q : ℕ → ℕ => depart N Q c) := by
  classical
  unfold depart
  have hL := measurable_orderedLen N c
  refine Measurable.ite ?_ ?_ measurable_id
  · exact hL (MeasurableSet.of_discrete (s := {k : ℕ | 1 ≤ k}))
  · exact measurable_update' measurable_id hL
      ((measurable_evalAt measurable_id hL).sub_const 1)

instance : Countable Mark := by
  have : Function.Injective (fun m : Mark => (m.arrival, m.sample, m.pos)) := by
    intro m m' h
    cases m; cases m'
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1 h2 h3; rfl
  exact this.countable

instance : MeasurableSingletonClass Mark := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

lemma measurable_stepRule (b : ℕ∞) (N : ℕ) (pos : Mark → ℕ) :
    Measurable (fun x : (ℕ → ℕ) × Mark => stepRule b N pos x.1 x.2) := by
  apply measurable_from_prod_countable_left
  intro m
  unfold stepRule
  by_cases h : m.arrival
  · simp only [h, if_true]; exact measurable_arrive b N _
  · simp only [h]; exact measurable_depart N _

lemma measurable_stateAfterRule (b : ℕ∞) (N : ℕ) (pos : Mark → ℕ) (k : ℕ) :
    Measurable (fun x : (ℕ → ℕ) × (ℕ → Mark) => stateAfterRule b N pos x.1 x.2 k) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    have : (fun x : (ℕ → ℕ) × (ℕ → Mark) => stateAfterRule b N pos x.1 x.2 (k + 1)) =
        (fun y : (ℕ → ℕ) × Mark => stepRule b N pos y.1 y.2) ∘
          (fun x => (stateAfterRule b N pos x.1 x.2 k, x.2 (k + 1))) := rfl
    rw [this]
    exact (measurable_stepRule b N pos).comp
      (ih.prodMk ((measurable_pi_apply (k + 1)).comp measurable_snd))

lemma measurable_diffScaled (N i : ℕ) : Measurable (fun Q : ℕ → ℕ => diffScaled N Q i) := by
  unfold diffScaled
  split_ifs
  · exact measurable_const
  · have : Measurable (fun Q : ℕ → ℕ => ((Q 1 : ℕ) : ℝ)) :=
      measurable_from_nat.comp (measurable_pi_apply 1)
    exact ((this.const_sub _).div_const _).neg
  · have : Measurable (fun Q : ℕ → ℕ => ((Q i : ℕ) : ℝ)) :=
      measurable_from_nat.comp (measurable_pi_apply i)
    exact this.div_const _

/-- Finitely supported states. -/
def FinSupp (Q : ℕ → ℕ) : Prop := ∃ M : ℕ, ∀ i, M ≤ i → Q i = 0

lemma finSupp_update {Q : ℕ → ℕ} (hQ : FinSupp Q) (j v : ℕ) :
    FinSupp (Function.update Q j v) := by
  classical
  obtain ⟨M, hM⟩ := hQ
  refine ⟨max M (j + 1), fun i hi => ?_⟩
  have hij : i ≠ j := by omega
  rw [Function.update_of_ne hij]
  exact hM i (le_of_max_le_left hi)

lemma finSupp_stepRule (b : ℕ∞) (N : ℕ) (pos : Mark → ℕ) {Q : ℕ → ℕ} (hQ : FinSupp Q)
    (m : Mark) : FinSupp (stepRule b N pos Q m) := by
  unfold stepRule arrive depart
  split_ifs
  all_goals first | exact finSupp_update hQ _ _ | exact hQ

lemma finSupp_stateAfterRule (b : ℕ∞) (N : ℕ) (pos : Mark → ℕ) {Q₀ : ℕ → ℕ} (hQ : FinSupp Q₀)
    (M : ℕ → Mark) (k : ℕ) : FinSupp (stateAfterRule b N pos Q₀ M k) := by
  induction k with
  | zero => exact hQ
  | succ k ih => exact finSupp_stepRule b N pos ih _

lemma summable_diffScaled (N : ℕ) {Q : ℕ → ℕ} (hQ : FinSupp Q) : Summable (diffScaled N Q) := by
  obtain ⟨M, hM⟩ := hQ
  apply summable_of_ne_finset_zero (s := Finset.range (max M 2))
  intro i hi
  simp only [Finset.mem_range, not_lt] at hi
  unfold diffScaled
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  simp [h0, h1, hM i (le_of_max_le_left hi)]

lemma partialSum_mono (E : ℕ → ℝ) (hE : ∀ r, 1 ≤ r → 0 ≤ E r) {a b : ℕ} (hab : a ≤ b) :
    partialSum E a ≤ partialSum E b := by
  unfold partialSum
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hab)
  intro i hi _
  exact (hE i (Finset.mem_Icc.mp hi).1)

lemma l1Dist_self (x : ℕ → ℝ) : l1Dist x x = 0 := by
  unfold l1Dist; simp

/-- Pathwise regularity: a path that reads a state sequence along a clock with nonnegative
interarrival times and finitely many points in every bounded interval is `ℓ¹`-càdlàg. -/
lemma cadlag_of_clock (E : ℕ → ℝ) (hE : ∀ r, 1 ≤ r → 0 ≤ E r)
    (hb : ∀ t : ℝ, BddAbove {n | partialSum E n ≤ t}) (f : ℕ → ℕ → ℝ)
    (hf : ∀ k, Summable (f k)) :
    IsCadlagL1 (fun t => f (renewalCount (partialSum E) t).toNat) := by
  simp only [renewalCount_toNat]
  set K : ℝ → ℕ := fun t => sSup {n | partialSum E n ≤ t} with hK
  have hmono : Monotone K := fun s t hst =>
    csSup_le_csSup' (hb t) (fun n hn => le_trans hn hst)
  refine ⟨fun t _ => hf _, fun t _ => ?_, fun t _ => ?_⟩
  · -- right continuity: `K` is constant on `[t, S_{K t + 1})`
    have hk1 : t < partialSum E (K t + 1) := by
      by_contra h
      push Not at h
      have : K t + 1 ≤ K t := le_csSup (hb t) h
      omega
    have hconst : ∀ s ∈ Set.Ico t (partialSum E (K t + 1)), K s = K t := by
      intro s hs
      apply le_antisymm _ (hmono hs.1)
      apply csSup_le'
      intro n hn
      by_contra hlt
      push Not at hlt
      have := partialSum_mono E hE (show K t + 1 ≤ n by omega)
      have hn' : partialSum E n ≤ s := hn
      linarith [hs.2]
    apply tendsto_const_nhds.congr'
    filter_upwards [Ico_mem_nhdsGE hk1] with s hs
    show 0 = l1Dist (f (K s)) (f (K t))
    rw [hconst s hs, l1Dist_self]
  · -- left limit: `K` is eventually constant on the left of `t`
    have hbA : BddAbove (K '' Set.Iio t) :=
      ⟨K t, by rintro _ ⟨s, hs, rfl⟩; exact hmono (le_of_lt hs)⟩
    have hneA : (K '' Set.Iio t).Nonempty := ⟨K (t - 1), t - 1, by simp, rfl⟩
    obtain ⟨s0, hs0, hs0eq⟩ := Nat.sSup_mem hneA hbA
    refine ⟨f (K s0), hf _, ?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT (show s0 < t from hs0)] with s hs
    have : K s = K s0 := by
      apply le_antisymm _ (hmono hs.1.le)
      rw [hs0eq]
      exact le_csSup hbA ⟨s, hs.2, rfl⟩
    show 0 = l1Dist (f (K s)) (f (K s0))
    rw [this, l1Dist_self]

lemma markLaw_prob (N d : ℕ) (lam : ℝ) (hN : 1 ≤ N) (hdN : d ≤ N) (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (markLaw N d lam) := by
  constructor
  unfold markLaw
  rw [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_finsetSum,
    Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_powersetCard, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : (0 : ℝ) < N.choose d := by exact_mod_cast Nat.choose_pos hdN
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [show ((N.choose d : ℕ) : ℝ) * (lam / (lam + N) / (N.choose d)) + (N : ℝ) * (1 / (lam + N)) = 1
    by field_simp]
  simp

lemma expMeasure_Iio (ρ : ℝ) : ProbabilityTheory.expMeasure ρ (Set.Iio 0) = 0 := by
  unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
  rw [withDensity_apply _ measurableSet_Iio]
  exact ProbabilityTheory.lintegral_exponentialPDF_of_nonpos le_rfl

section Sys

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N d : ℕ} {lam : ℝ} {b : ℕ∞}
  {Q₀ : Ω → ℕ → ℕ} {E : Ω → ℕ → ℝ} {M : Ω → ℕ → Mark}

lemma sys_probs (h : IsJSQdSystem P N d lam b Q₀ E M) :
    IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam + N)) ∧
      IsProbabilityMeasure (markLaw N d lam) := by
  have hN : 1 ≤ N := h.one_le_d.trans h.d_le_N
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  exact ⟨ProbabilityTheory.isProbabilityMeasure_expMeasure (by linarith [h.lam_nonneg]),
    markLaw_prob N d lam hN h.d_le_N h.lam_nonneg⟩

lemma law_EM (h : IsJSQdSystem P N d lam b Q₀ E M) :
    P.map (fun ω => (E ω, M ω)) =
      (Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure (lam + N)).prod
        (Measure.infinitePi fun _ : ℕ => markLaw N d lam) := by
  obtain ⟨h1, h2⟩ := sys_probs h
  have := h.isProb
  have hm : Measurable (fun ω => (Q₀ ω, E ω, M ω)) :=
    h.meas_init.prodMk (h.meas_clock.prodMk h.meas_marks)
  have : (fun ω => (E ω, M ω)) = Prod.snd ∘ (fun ω => (Q₀ ω, E ω, M ω)) := rfl
  rw [this, ← Measure.map_map measurable_snd hm, h.law, Measure.map_snd_prod]
  have : (P.map Q₀) Set.univ = 1 := by
    rw [Measure.map_apply h.meas_init MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [this, one_smul]

lemma ae_E_nonneg (h : IsJSQdSystem P N d lam b Q₀ E M) :
    ∀ᵐ ω ∂P, ∀ r, 1 ≤ r → 0 ≤ E ω r := by
  obtain ⟨h1, h2⟩ := sys_probs h
  have hlaw := law_EM h
  rw [ae_all_iff]
  intro r
  have hm : Measurable (fun ω => (E ω, M ω)) := h.meas_clock.prodMk h.meas_marks
  have hset : MeasurableSet {x : (ℕ → ℝ) × (ℕ → Mark) | x.1 r < 0} :=
    measurableSet_lt (by fun_prop) measurable_const
  have : P {ω | E ω r < 0} = 0 := by
    have e1 : {ω | E ω r < 0} = (fun ω => (E ω, M ω)) ⁻¹' {x | x.1 r < 0} := rfl
    rw [e1, ← Measure.map_apply hm hset, hlaw]
    have e2 : {x : (ℕ → ℝ) × (ℕ → Mark) | x.1 r < 0} = {e : ℕ → ℝ | e r < 0} ×ˢ Set.univ := by
      ext x; simp
    rw [e2, Measure.prod_prod]
    have : (Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure (lam + N))
        {e : ℕ → ℝ | e r < 0} = 0 := by
      have e3 : {e : ℕ → ℝ | e r < 0} = (fun e => e r) ⁻¹' Set.Iio 0 := rfl
      rw [e3, ← Measure.map_apply (measurable_pi_apply r) measurableSet_Iio,
        Measure.infinitePi_map_eval, expMeasure_Iio]
    rw [this, zero_mul]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with ω hω
  intro _
  simpa using hω

lemma law_E (h : IsJSQdSystem P N d lam b Q₀ E M) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    P (E ⁻¹' A) = (Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure (lam + N)) A := by
  obtain ⟨h1, h2⟩ := sys_probs h
  have hm : Measurable (fun ω => (E ω, M ω)) := h.meas_clock.prodMk h.meas_marks
  have e1 : E ⁻¹' A = (fun ω => (E ω, M ω)) ⁻¹' (A ×ˢ Set.univ) := by ext ω; simp
  rw [e1, ← Measure.map_apply hm (hA.prod MeasurableSet.univ), law_EM h, Measure.prod_prod,
    measure_univ, mul_one]

lemma ae_bdd (h : IsJSQdSystem P N d lam b Q₀ E M) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, BddAbove {n | partialSum (E ω) n ≤ t} := by
  have hN : 1 ≤ N := h.one_le_d.trans h.d_le_N
  have hρ : 0 < lam + N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith [h.lam_nonneg]
  have hT : ∀ T : ℕ, ∀ᵐ ω ∂P, ∀ᶠ r in atTop,
      ω ∉ {ω | partialSum (E ω) (r + 1) ≤ (T : ℝ)} := by
    intro T
    apply ae_eventually_notMem
    have hset : ∀ r, MeasurableSet {e : ℕ → ℝ | partialSum e (r + 1) ≤ (T : ℝ)} := by
      intro r; unfold partialSum; exact measurableSet_le (by fun_prop) measurable_const
    have : ∀ r, P {ω | partialSum (E ω) (r + 1) ≤ (T : ℝ)} =
        (Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure (lam + N))
          {e | partialSum e (r + 1) ≤ (T : ℝ)} := fun r => law_E h (hset r)
    simp_rw [this]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (clock_expected_count (lam + N) hρ T (Nat.cast_nonneg T))
  rw [← ae_all_iff] at hT
  filter_upwards [hT] with ω hω
  intro t
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hω ⌈t⌉₊)
  refine ⟨R, fun n hn => ?_⟩
  by_contra hlt
  push Not at hlt
  have := hR (n - 1) (by omega)
  simp only [not_le] at this
  rw [show n - 1 + 1 = n by omega] at this
  have hn' : partialSum (E ω) n ≤ t := hn
  linarith [Nat.le_ceil t]

end Sys

theorem regular {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N d : ℕ) (lam : ℝ) (b : ℕ∞) (Q₀ : Ω → ℕ → ℕ) (E : Ω → ℕ → ℝ) (M : Ω → ℕ → Mark)
    (h : IsJSQdSystem P N d lam b Q₀ E M) (pos : Mark → ℕ) :
    AEMeasurable (fun ω (t : ℝ≥0) => diffusionProcessRule b N pos (Q₀ ω) (E ω) (M ω) t) P ∧
      ∀ᵐ ω ∂P, IsCadlagL1 (diffusionProcessRule b N pos (Q₀ ω) (E ω) (M ω)) := by
  constructor
  · apply Measurable.aemeasurable
    apply measurable_pi_lambda
    intro t
    apply measurable_pi_lambda
    intro i
    have e : (fun ω => diffusionProcessRule b N pos (Q₀ ω) (E ω) (M ω) (t : ℝ) i) =
        (fun y : ℕ × ((ℕ → ℕ) × (ℕ → Mark)) => diffScaled N (stateAfterRule b N pos y.2.1 y.2.2 y.1) i) ∘
          (fun ω => (sSup {n | partialSum (E ω) n ≤ (t : ℝ)}, (Q₀ ω, M ω))) := by
      funext ω
      simp only [Function.comp, diffusionProcessRule, occupancyProcessRule, renewalCount_toNat]
    rw [e]
    have hH : Measurable
        (fun y : ℕ × ((ℕ → ℕ) × (ℕ → Mark)) => diffScaled N (stateAfterRule b N pos y.2.1 y.2.2 y.1) i) :=
      measurable_from_prod_countable_right fun k =>
        (measurable_diffScaled N i).comp (measurable_stateAfterRule b N pos k)
    have hK : Measurable (fun ω => sSup {n | partialSum (E ω) n ≤ (t : ℝ)}) := by
      apply measurable_sSup_nat
      intro n
      have hm := h.meas_clock
      unfold partialSum
      exact measurableSet_le (by fun_prop) measurable_const
    exact hH.comp (hK.prodMk (h.meas_init.prodMk h.meas_marks))
  · filter_upwards [ae_E_nonneg h, ae_bdd h] with ω hE hb
    have hfin : FinSupp (Q₀ ω) := (h.init_occ ω).2.2.2
    exact cadlag_of_clock (E ω) hE hb (fun k => diffScaled N (stateAfterRule b N pos (Q₀ ω) (M ω) k))
      (fun k => summable_diffScaled N (finSupp_stateAfterRule b N pos hfin (M ω) k))

end PowerOfDUniversality.Diffusion.RegularAux

open PowerOfDUniversality.Diffusion in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N d : ℕ) (lam : ℝ) (b : ℕ∞) (Q₀ : Ω → ℕ → ℕ) (E : Ω → ℕ → ℝ) (M : Ω → ℕ → Mark)
    (h : IsJSQdSystem P N d lam b Q₀ E M) (pos : Mark → ℕ) :
    AEMeasurable (fun ω (t : ℝ≥0) => diffusionProcessRule b N pos (Q₀ ω) (E ω) (M ω) t) P ∧
      ∀ᵐ ω ∂P, IsCadlagL1 (diffusionProcessRule b N pos (Q₀ ω) (E ω) (M ω)) :=
  PowerOfDUniversality.Diffusion.RegularAux.regular P N d lam b Q₀ E M h pos
