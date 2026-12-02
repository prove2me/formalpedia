-- Prove2me | solution 1 for BlindProphetSec.Blind.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:50:45.287513+00:00
-- url     : https://prove2.me/submissions/8924671e-b346-42d0-a859-e4ab2b45f08a

import Mathlib
import Definitions.hex_0d.hex_d1.Def_BlindProphetSec_Blind_Setting

-- ===== part A =====
open MeasureTheory

namespace L43

/-- Fubini for a "one coordinate against all others" event under a product of probability laws. -/
theorem pi_fub {X : Type*} [MeasurableSpace X] {n : ℕ} (ν : Fin (n+1) → Measure X)
    [∀ i, IsProbabilityMeasure (ν i)]
    (i : Fin (n+1)) (A : Set X) (hA : MeasurableSet A) (B : Fin (n+1) → Set (X × X))
    (hB : ∀ j, MeasurableSet (B j)) :
    Measure.pi ν {w | w i ∈ A ∧ ∀ k : Fin n, (w i, w (i.succAbove k)) ∈ B (i.succAbove k)} =
      ∫⁻ p in A, ∏ k : Fin n, ν (i.succAbove k) {q | (p, q) ∈ B (i.succAbove k)} ∂(ν i) := by
  have hmp := measurePreserving_piFinSuccAbove ν i
  set T : Set (X × (Fin n → X)) := {z | z.1 ∈ A ∧ ∀ k, (z.1, z.2 k) ∈ B (i.succAbove k)} with hTdef
  have hT : MeasurableSet T := by
    have : T = Prod.fst ⁻¹' A ∩
        ⋂ k, (fun z : X × (Fin n → X) => (z.1, z.2 k)) ⁻¹' B (i.succAbove k) := by
      ext z; simp [hTdef]
    rw [this]
    refine (measurable_fst hA).inter ?_
    exact MeasurableSet.iInter fun k =>
      (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)) (hB _)
  have hS : {w : Fin (n+1) → X | w i ∈ A ∧ ∀ k : Fin n, (w i, w (i.succAbove k)) ∈ B (i.succAbove k)}
      = (MeasurableEquiv.piFinSuccAbove (fun _ => X) i) ⁻¹' T := by
    ext w; rfl
  rw [hS, hmp.measure_preimage hT.nullMeasurableSet, Measure.prod_apply hT,
    ← lintegral_indicator hA]
  congr 1
  funext p
  by_cases hp : p ∈ A
  · rw [Set.indicator_of_mem hp]
    have : Prod.mk p ⁻¹' T = Set.univ.pi fun k => {q | (p, q) ∈ B (i.succAbove k)} := by
      ext z; simp [hTdef, hp]
    rw [this, Measure.pi_pi]
  · rw [Set.indicator_of_notMem hp]
    have : Prod.mk p ⁻¹' T = ∅ := by
      ext z; simp [hTdef, hp]
    rw [this, measure_empty]

end L43

-- ===== part B =====
open MeasureTheory

namespace L43
open BlindProphetSec.Blind

/-- item `p = (value, arrival time)` fires. -/
def fire (α F : ℝ → ℝ) (p : ℝ × ℝ) : Prop := α p.2 < F p.1

/-- item `i` is the (first) accepted item: it fires and no other item arriving no later fires. -/
def Gev (α F : ℝ → ℝ) {n : ℕ} (i : Fin n) : Set (Fin n → ℝ × ℝ) :=
  {w | fire α F (w i) ∧ ∀ k, k ≠ i → (w k).2 ≤ (w i).2 → ¬ fire α F (w k)}

/-- reward in the arrival-time model (lower version). -/
noncomputable def arrR (α F : ℝ → ℝ) {n : ℕ} (w : Fin n → ℝ × ℝ) : ℝ :=
  ∑ i, (Gev α F i).indicator (fun w => max (w i).1 0) w

lemma measurableSet_fire {α F : ℝ → ℝ} (hα : Measurable α) (hF : Measurable F) :
    MeasurableSet {p : ℝ × ℝ | fire α F p} :=
  measurableSet_lt (hα.comp measurable_snd) (hF.comp measurable_fst)

lemma measurableSet_Gev {α F : ℝ → ℝ} (hα : Measurable α) (hF : Measurable F) {n : ℕ}
    (i : Fin n) : MeasurableSet (Gev α F i) := by
  have hf := measurableSet_fire hα hF
  have h1 : ∀ k : Fin n, MeasurableSet {w : Fin n → ℝ × ℝ | fire α F (w k)} := fun k => by
    have := (measurable_pi_apply (X := fun _ : Fin n => ℝ × ℝ) k) hf
    exact this
  have : Gev α F i = {w | fire α F (w i)} ∩
      ⋂ k, {w | k ≠ i → (w k).2 ≤ (w i).2 → ¬ fire α F (w k)} := by ext; simp [Gev]
  rw [this]
  refine (h1 i).inter (MeasurableSet.iInter fun k => ?_)
  refine MeasurableSet.imp (MeasurableSet.const _) (MeasurableSet.imp ?_ (h1 k).compl)
  exact measurableSet_le ((measurable_pi_apply k).snd) ((measurable_pi_apply i).snd)

lemma measurable_arrR {α F : ℝ → ℝ} (hα : Measurable α) (hF : Measurable F) {n : ℕ} :
    Measurable (arrR α F (n := n)) := by
  unfold arrR
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.indicator ?_ (measurableSet_Gev hα hF i)
  exact ((measurable_pi_apply i).fst).max measurable_const

lemma Gev_disj {α F : ℝ → ℝ} {n : ℕ} {i k : Fin n} (hik : i ≠ k) (w : Fin n → ℝ × ℝ)
    (hi : w ∈ Gev α F i) (hk : w ∈ Gev α F k) : False := by
  rcases le_total (w k).2 (w i).2 with h | h
  · exact hi.2 k (Ne.symm hik) h hk.1
  · exact hk.2 i hik h hi.1

lemma arrR_of_mem {α F : ℝ → ℝ} {n : ℕ} {i : Fin n} {w : Fin n → ℝ × ℝ}
    (hi : w ∈ Gev α F i) : arrR α F w = max (w i).1 0 := by
  unfold arrR
  rw [Finset.sum_eq_single i]
  · rw [Set.indicator_of_mem hi]
  · intro k _ hk
    rw [Set.indicator_of_notMem]
    intro hk'
    exact Gev_disj hk w hk' hi
  · simp

lemma arrR_of_not_mem {α F : ℝ → ℝ} {n : ℕ} {w : Fin n → ℝ × ℝ}
    (h : ∀ i, w ∉ Gev α F i) : arrR α F w = 0 := by
  unfold arrR
  exact Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (h i) _

lemma stopReward_of {n : ℕ} (acc : Fin n → Prop) (x : Fin n → ℝ) (j : Fin n) (hj : acc j)
    (hlt : ∀ j', j' < j → ¬ acc j') : stopReward acc x = x j := by
  classical
  unfold stopReward firstStop
  have h : ∃ j, acc j := ⟨j, hj⟩
  rw [dif_pos h]
  simp only
  congr 1
  apply le_antisymm
  · exact Finset.min'_le _ _ (by simp [hj])
  · apply Finset.le_min'
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    by_contra hc
    exact hlt y (lt_of_not_ge hc) hy

/-- the pointwise comparison: blind reward dominates the arrival-model reward. -/
lemma arrR_le_blind (α : ℝ → ℝ) {n : ℕ} (μ : Fin n → Measure ℝ) (v : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (u : Fin n → ℝ) :
    ENNReal.ofReal (arrR α (Fmax μ) (fun i => (v i, u (Tuple.sort u (σ.symm i))))) ≤
      ENNReal.ofReal (blindReward α μ v σ u) := by
  set w : Fin n → ℝ × ℝ := fun i => (v i, u (Tuple.sort u (σ.symm i))) with hw
  by_cases h : ∃ i, w ∈ Gev α (Fmax μ) i
  · obtain ⟨i, hi⟩ := h
    rw [arrR_of_mem hi]
    have : blindReward α μ v σ u = v i := by
      unfold blindReward
      have e := stopReward_of (blindAcc α μ u v σ) (fun j => v (σ j)) (σ.symm i) ?_ ?_
      · rw [e]; simp
      · have := hi.1
        simp only [fire, hw] at this
        unfold blindAcc levelAcc
        simpa using this
      · intro j' hj' hacc
        have hk : σ j' ≠ i := by
          intro e; apply (ne_of_lt hj'); rw [← e]; simp
        apply hi.2 (σ j') hk
        · simp only [hw, Equiv.symm_apply_apply]
          exact Tuple.monotone_sort u hj'.le
        · unfold blindAcc levelAcc at hacc
          simp only [fire, hw, Equiv.symm_apply_apply]
          exact hacc
    rw [this, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (by positivity)]
  · push Not at h
    rw [arrR_of_not_mem h]
    simp

end L43

namespace L43
open BlindProphetSec.Blind

instance unif01_prob : IsProbabilityMeasure unif01 := ⟨by simp [unif01]⟩

lemma Fmax_mono {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    Monotone (Fmax μ) := by
  intro x y hxy
  unfold Fmax
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro v hv i
  exact (hv i).trans hxy

lemma measurableSet_sort_eq {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    MeasurableSet {u : Fin n → ℝ | Tuple.sort u = ρ} := by
  have : {u : Fin n → ℝ | Tuple.sort u = ρ} = ⋂ a, ⋂ b,
      {u | (a ≤ b → u (ρ a) ≤ u (ρ b)) ∧ (a < b → u (ρ a) = u (ρ b) → ρ a < ρ b)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [eq_comm, Tuple.eq_sort_iff]
    constructor
    · rintro ⟨h1, h2⟩ a b; exact ⟨fun h => h1 h, h2 a b⟩
    · intro h; exact ⟨fun a b hab => (h a b).1 hab, fun a b => (h a b).2⟩
  rw [this]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  refine MeasurableSet.inter
    (MeasurableSet.imp (MeasurableSet.const _)
      (measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)))
    (MeasurableSet.imp (MeasurableSet.const _)
      (MeasurableSet.imp (measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _))
        (MeasurableSet.const _)))

theorem arr_le_blindValue (α : ℝ → ℝ) (hα : Measurable α) {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    ∫⁻ w, ENNReal.ofReal (arrR α (Fmax μ) w) ∂(Measure.pi fun i => (μ i).prod unif01) ≤
      blindValue α μ := by
  classical
  set F := Fmax μ with hFdef
  have hF : Measurable F := (Fmax_mono μ).measurable
  set M := (Measure.pi μ).prod (Measure.pi fun _ : Fin n => unif01) with hM
  set g : (Fin n → ℝ) × (Fin n → ℝ) → ENNReal :=
    fun p => ENNReal.ofReal (arrR α F (fun i => (p.1 i, p.2 i))) with hgdef
  have hlin : ∀ (φ : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)), Measurable φ →
      Measurable (fun p => g (φ p)) := by
    intro φ hφ
    refine ENNReal.measurable_ofReal.comp ((measurable_arrR hα hF).comp ?_)
    refine measurable_pi_lambda _ fun i => ?_
    exact (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)).comp hφ
  have hg : Measurable g := hlin id measurable_id
  have e1 : ∫⁻ w, ENNReal.ofReal (arrR α F w) ∂(Measure.pi fun i => (μ i).prod unif01) =
      ∫⁻ p, g p ∂M := by
    rw [← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) μ
      (fun _ => unif01)).lintegral_comp hg]
    rfl
  have e2 : ∀ π : Equiv.Perm (Fin n), ∫⁻ p, g (p.1, p.2 ∘ π) ∂M = ∫⁻ p, g p ∂M := by
    intro π
    have hmp : MeasurePreserving
        (Prod.map id (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) π.symm)) M M :=
      (MeasurePreserving.id _).prod (measurePreserving_piCongrLeft (fun _ => unif01) π.symm)
    rw [← hmp.lintegral_comp hg]
    congr 1
    funext p
    congr 2
    funext a
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  -- the measurable minorant of the σ-integrand
  set h : Equiv.Perm (Fin n) → (Fin n → ℝ) × (Fin n → ℝ) → ENNReal :=
    fun σ p => g (p.1, fun i => p.2 (Tuple.sort p.2 (σ.symm i))) with hhdef
  have hh_eq : ∀ σ, h σ = fun p => ∑ ρ : Equiv.Perm (Fin n),
      ({p : (Fin n → ℝ) × (Fin n → ℝ) | Tuple.sort p.2 = ρ}).indicator
        (fun p => g (p.1, fun i => p.2 (ρ (σ.symm i)))) p := by
    intro σ; funext p
    rw [Finset.sum_eq_single (Tuple.sort p.2)]
    · rw [Set.indicator_of_mem (by simp)]
    · intro ρ _ hρ
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_ofPred_eq]
      exact fun e => hρ e.symm
    · simp
  have hh_meas : ∀ σ, Measurable (h σ) := by
    intro σ
    rw [hh_eq σ]
    refine Finset.measurable_sum _ fun ρ _ => ?_
    refine Measurable.indicator ?_ (measurable_snd (measurableSet_sort_eq ρ))
    refine hlin _ ?_
    refine measurable_fst.prodMk (measurable_pi_lambda _ fun i => ?_)
    exact (measurable_pi_apply _).comp measurable_snd
  have hsum : ∀ p, ∑ σ, h σ p = ∑ π : Equiv.Perm (Fin n), g (p.1, p.2 ∘ π) := by
    intro p
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      (Equiv.inv (Equiv.Perm (Fin n))).trans (Equiv.mulLeft (Tuple.sort p.2))
    rw [← Equiv.sum_comp e (fun π => g (p.1, p.2 ∘ π))]
    rfl
  have hstep : ∀ σ, ∫⁻ p, h σ p ∂M ≤
      ∫⁻ p, ENNReal.ofReal (blindReward α μ p.1 σ p.2) ∂M := by
    intro σ
    refine lintegral_mono fun p => ?_
    exact arrR_le_blind α μ p.1 σ p.2
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ENNReal) = (n.factorial : ENNReal) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  calc ∫⁻ w, ENNReal.ofReal (arrR α F w) ∂(Measure.pi fun i => (μ i).prod unif01)
      = ∫⁻ p, g p ∂M := e1
    _ = (1 / (n.factorial : ENNReal)) * ((n.factorial : ENNReal) * ∫⁻ p, g p ∂M) := by
        rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by exact_mod_cast n.factorial_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul]
    _ = (1 / (n.factorial : ENNReal)) * ∑ σ : Equiv.Perm (Fin n), ∫⁻ p, h σ p ∂M := by
        congr 1
        rw [← lintegral_finsetSum _ fun σ _ => hh_meas σ]
        simp_rw [hsum]
        have hm : ∀ π : Equiv.Perm (Fin n), Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
            g (p.1, p.2 ∘ ⇑π) := fun π =>
          hlin _ (measurable_fst.prodMk
            (measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp measurable_snd))
        rw [lintegral_finsetSum _ fun π _ => hm π]
        simp_rw [e2]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    _ ≤ blindValue α μ := by
        unfold blindValue
        exact mul_le_mul_right (Finset.sum_le_sum fun σ _ => hstep σ) _

end L43

-- ===== part C =====
open MeasureTheory Filter Topology

namespace L43
open BlindProphetSec.Blind

lemma cdf_continuous (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Continuous fun x => (ν (Set.Iic x)).toReal := by
  have e : (fun x => (ν (Set.Iic x)).toReal) = ProbabilityTheory.cdf ν := by
    funext x; rw [ProbabilityTheory.cdf_eq_real]; rfl
  rw [e, continuous_iff_continuousAt]
  intro a
  have hmono := ProbabilityTheory.monotone_cdf ν
  rw [hmono.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have h1 := StieltjesFunction.measure_singleton (ProbabilityTheory.cdf ν) a
  rw [ProbabilityTheory.measure_cdf, measure_singleton] at h1
  have h2 : ProbabilityTheory.cdf ν a - Function.leftLim (ProbabilityTheory.cdf ν) a ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp h1.symm
  have h3 := hmono.leftLim_le (le_refl a)
  linarith

lemma Fmax_eq_prod {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (x : ℝ) :
    Fmax μ x = ∏ i, (μ i (Set.Iic x)).toReal := by
  unfold Fmax
  have : {v : Fin n → ℝ | ∀ i, v i ≤ x} = Set.univ.pi fun _ => Set.Iic x := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic, true_implies]
  rw [this, Measure.pi_pi, ENNReal.toReal_prod]

lemma Fmax_continuous {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] : Continuous (Fmax μ) := by
  have : Fmax μ = fun x => ∏ i, (μ i (Set.Iic x)).toReal := funext (Fmax_eq_prod μ)
  rw [this]
  exact continuous_finsetProd _ fun i _ => cdf_continuous (μ i)

lemma Fmax_neg {n : ℕ} [NeZero n] (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hnn : ∀ i, μ i (Set.Iio 0) = 0) {x : ℝ} (hx : x < 0) : Fmax μ x = 0 := by
  rw [Fmax_eq_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ 0)
  have : μ 0 (Set.Iic x) = 0 := measure_mono_null (Set.Iic_subset_Iio.mpr hx) (hnn 0)
  simp [this]

lemma Fmax_tendsto {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    Tendsto (Fmax μ) atTop (𝓝 1) := by
  have : Fmax μ = fun x => ∏ i, (μ i (Set.Iic x)).toReal := funext (Fmax_eq_prod μ)
  rw [this]
  have : (1 : ℝ) = ∏ _i : Fin n, (1 : ℝ) := by simp
  rw [this]
  refine tendsto_finsetProd _ fun i _ => ?_
  have e : (fun x => (μ i (Set.Iic x)).toReal) = ProbabilityTheory.cdf (μ i) := by
    funext x; rw [ProbabilityTheory.cdf_eq_real]; rfl
  rw [e]
  exact ProbabilityTheory.tendsto_cdf_atTop _

/-- For continuous `F = Fmax`, the sublevel set `{F ≤ β}` (`0 ≤ β < 1`) is `Iic τ` with `F τ = β`. -/
lemma Fmax_level {n : ℕ} [NeZero n] (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, NullSingletonClass (μ i)] (hnn : ∀ i, μ i (Set.Iio 0) = 0) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) : ∃ τ, {v | Fmax μ v ≤ β} = Set.Iic τ ∧ Fmax μ τ = β := by
  set F := Fmax μ
  have hc : Continuous F := Fmax_continuous μ
  have hmono : Monotone F := by
    intro x y hxy; unfold F Fmax
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro v hv i; exact (hv i).trans hxy
  set S := {v | F v ≤ β} with hS
  have hne : (-1 : ℝ) ∈ S := by
    show F (-1) ≤ β; rw [show F (-1) = 0 from Fmax_neg μ hnn (by norm_num)]; exact hβ0
  obtain ⟨R, hR⟩ : ∃ R, β < F R := by
    have := (Fmax_tendsto μ).eventually (lt_mem_nhds hβ1)
    exact this.exists
  have hbdd : BddAbove S := ⟨R, fun v hv => by
    by_contra h; push Not at h
    have : β < F v := lt_of_lt_of_le hR (hmono h.le)
    exact absurd hv (not_le.mpr this)⟩
  have hclosed : IsClosed S := isClosed_le hc continuous_const
  set τ := sSup S
  have hτS : τ ∈ S := hclosed.csSup_mem ⟨_, hne⟩ hbdd
  refine ⟨τ, ?_, ?_⟩
  · ext v
    constructor
    · intro hv; exact le_csSup hbdd hv
    · intro hv; exact le_trans (hmono hv) hτS
  · apply le_antisymm hτS
    by_contra hlt
    push Not at hlt
    have : ∀ᶠ x in 𝓝 τ, F x < β := hc.continuousAt.eventually (gt_mem_nhds hlt)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp this
    have hx : F (τ + ε / 2) < β := hball (by
      rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)
    have := le_csSup hbdd (show τ + ε / 2 ∈ S from hx.le)
    linarith

end L43

-- ===== part D =====
open MeasureTheory

namespace L43

/-- Inequality (4.4) of the paper (from the accepted proof of Lemma 4.2). -/
lemma pair_ineq (l x1 x2 y1 y2 : ℝ) (hl0 : 0 ≤ l) (hl : l ≤ 1 / 2)
    (hy1 : 0 ≤ y1) (hyx1 : y1 ≤ x1) (hx1 : x1 ≤ 1)
    (hy2 : 0 ≤ y2) (hyx2 : y2 ≤ x2) (hx2 : x2 ≤ 1) :
    (1 - y1 * y2) / (1 - l * (1 - x1 * x2)) ≤
      (1 - y1) / (1 - l * (1 - x1)) + (1 - y2) / (1 - l * (1 - x2)) := by
  have hx1' : 0 ≤ x1 := le_trans hy1 hyx1
  have hx2' : 0 ≤ x2 := le_trans hy2 hyx2
  have hp : 0 ≤ x1 * x2 := mul_nonneg hx1' hx2'
  have hp1 : x1 * x2 ≤ 1 := by nlinarith
  have hD1 : 0 < 1 - l * (1 - x1) := by nlinarith
  have hD2 : 0 < 1 - l * (1 - x2) := by nlinarith
  have hD12 : 0 < 1 - l * (1 - x1 * x2) := by nlinarith
  rw [div_add_div _ _ hD1.ne' hD2.ne', div_le_div_iff₀ hD12 (mul_pos hD1 hD2)]
  have key : ((1 - y1) * (1 - l * (1 - x2)) + (1 - l * (1 - x1)) * (1 - y2)) *
        (1 - l * (1 - x1 * x2)) - (1 - y1 * y2) * ((1 - l * (1 - x1)) * (1 - l * (1 - x2))) =
      (1 - y1) * (1 - y2) * (1 - 2 * l + l ^ 2 * (1 - x1 * x2)) +
        l * x1 * (1 - l * (1 - x2)) * (1 - y1) * (x2 - y2) +
        l * x2 * (1 - l * (1 - x1)) * (1 - y2) * (x1 - y1) := by ring
  have t1 : 0 ≤ (1 - y1) * (1 - y2) * (1 - 2 * l + l ^ 2 * (1 - x1 * x2)) := by
    apply mul_nonneg (mul_nonneg (by linarith) (by linarith))
    have : 0 ≤ l ^ 2 * (1 - x1 * x2) := mul_nonneg (sq_nonneg l) (by linarith)
    linarith
  have t2 : 0 ≤ l * x1 * (1 - l * (1 - x2)) * (1 - y1) * (x2 - y2) := by
    apply mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hl0 hx1') hD2.le) (by linarith))
    linarith
  have t3 : 0 ≤ l * x2 * (1 - l * (1 - x1)) * (1 - y2) * (x1 - y1) := by
    apply mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hl0 hx2') hD1.le) (by linarith))
    linarith
  linarith

/-- Iterating (4.4). -/
lemma sum_ineq {ι : Type*} (S : Finset ι) (l : ℝ) (hl0 : 0 ≤ l) (hl : l ≤ 1 / 2)
    (x y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) (hyx : ∀ i, y i ≤ x i) (hx : ∀ i, x i ≤ 1) :
    (1 - ∏ i ∈ S, y i) / (1 - l * (1 - ∏ i ∈ S, x i)) ≤
      ∑ i ∈ S, (1 - y i) / (1 - l * (1 - x i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hY0 : 0 ≤ ∏ i ∈ S, y i := Finset.prod_nonneg fun i _ => hy i
    have hYX : ∏ i ∈ S, y i ≤ ∏ i ∈ S, x i :=
      Finset.prod_le_prod (fun i _ => hy i) (fun i _ => hyx i)
    have hX1 : ∏ i ∈ S, x i ≤ 1 :=
      Finset.prod_le_one (fun i _ => le_trans (hy i) (hyx i)) (fun i _ => hx i)
    have := pair_ineq l (x j) (∏ i ∈ S, x i) (y j) (∏ i ∈ S, y i) hl0 hl (hy j) (hyx j) (hx j)
      hY0 hYX hX1
    linarith

/-- weighted AM-GM with the leftover weight on the value `1`. -/
lemma amgm_sub {ι : Type*} (s : Finset ι) (w z : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hws : ∑ i ∈ s, w i ≤ 1) (hz0 : ∀ i ∈ s, 0 ≤ z i) :
    ∏ i ∈ s, z i ^ w i ≤ 1 - ∑ i ∈ s, w i * (1 - z i) := by
  classical
  let s' : Finset (Option ι) := Finset.insertNone s
  let w' : Option ι → ℝ := fun o => o.elim (1 - ∑ i ∈ s, w i) w
  let z' : Option ι → ℝ := fun o => o.elim 1 z
  have h := Real.geom_mean_le_arith_mean_weighted s' w' z' ?_ ?_ ?_
  · simp only [s', w', z', Finset.prod_insertNone, Finset.sum_insertNone, Option.elim,
      Real.one_rpow, one_mul, mul_one] at h
    have : ∑ i ∈ s, w i * (1 - z i) = ∑ i ∈ s, w i - ∑ i ∈ s, w i * z i := by
      rw [← Finset.sum_sub_distrib]; congr 1; funext i; ring
    rw [this]; linarith
  · intro o ho
    cases o with
    | none => simp [w']; linarith
    | some i => simp only [w', Option.elim]; exact hw i (by simpa [s'] using ho)
  · simp [s', w', Finset.sum_insertNone]
  · intro o ho
    cases o with
    | none => simp [z']
    | some i => simp only [z', Option.elim]; exact hz0 i (by simpa [s'] using ho)

/-- Chebyshev-type (comonotone) inequality:
`∏_i (1 - c Σ_{l∈L} (1 - X i l)) ≤ 1 - c Σ_{l∈L} (1 - ∏_i X i l)` when all `X i` are antitone on `L`. -/
lemma cheb_prod {ι : Type*} (S : Finset ι) (L : Finset ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hcL : c * L.card ≤ 1) (X : ι → ℕ → ℝ) (hX0 : ∀ i l, 0 ≤ X i l) (hX1 : ∀ i l, X i l ≤ 1)
    (hanti : ∀ i, ∀ l ∈ L, ∀ l' ∈ L, l ≤ l' → X i l' ≤ X i l) :
    ∏ i ∈ S, (1 - c * ∑ l ∈ L, (1 - X i l)) ≤ 1 - c * ∑ l ∈ L, (1 - ∏ i ∈ S, X i l) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj]
    set P : ℕ → ℝ := fun l => ∏ i ∈ S, X i l with hP
    have hP0 : ∀ l, 0 ≤ P l := fun l => Finset.prod_nonneg fun i _ => hX0 i l
    have hP1 : ∀ l, P l ≤ 1 := fun l =>
      Finset.prod_le_one (fun i _ => hX0 i l) (fun i _ => hX1 i l)
    have hPanti : ∀ l ∈ L, ∀ l' ∈ L, l ≤ l' → P l' ≤ P l := fun l hl l' hl' h =>
      Finset.prod_le_prod (fun i _ => hX0 i l') (fun i _ => hanti i l hl l' hl' h)
    have hmv : MonovaryOn (X j) P ↑L := by
      intro a ha b hb hab
      have : b < a := by
        by_contra h; push Not at h
        exact absurd (hPanti a ha b hb h) (not_le.mpr hab)
      exact hanti j b hb a ha this.le
    have hcheb := hmv.sum_mul_sum_le_card_mul_sum
    have e1 : ∀ l, X j l * P l = ∏ i ∈ insert j S, X i l := fun l => by
      rw [Finset.prod_insert hj]
    set d := 1 - c * L.card with hd
    have hd0 : 0 ≤ d := by linarith
    have hE : 0 ≤ 1 - c * ∑ l ∈ L, (1 - X j l) := by
      have : ∑ l ∈ L, (1 - X j l) ≤ L.card := by
        calc ∑ l ∈ L, (1 - X j l) ≤ ∑ l ∈ L, (1 : ℝ) :=
              Finset.sum_le_sum fun l _ => by linarith [hX0 j l]
          _ = L.card := by simp
      nlinarith
    have hih := mul_le_mul_of_nonneg_left ih hE
    refine le_trans hih ?_
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at *
    simp_rw [← e1]
    show (1 - c * (L.card - ∑ x ∈ L, X j x)) * (1 - c * (L.card - ∑ x ∈ L, P x)) ≤ _
    -- algebra with Chebyshev
    have key : ∑ l ∈ L, (1 - X j l - P l + X j l * P l) ≥ 0 := by
      apply Finset.sum_nonneg; intro l _
      nlinarith [hX1 j l, hP1 l]
    have hk2 : ∑ l ∈ L, (1 - X j l - P l + X j l * P l) =
        L.card - ∑ l ∈ L, X j l - ∑ l ∈ L, P l + ∑ l ∈ L, X j l * P l := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    have hcheb' : c * c * ((∑ l ∈ L, X j l) * ∑ l ∈ L, P l) ≤
        c * c * (L.card * ∑ l ∈ L, X j l * P l) :=
      mul_le_mul_of_nonneg_left hcheb (mul_nonneg hc hc)
    have hSX : 0 ≤ ∑ l ∈ L, X j l * P l :=
      Finset.sum_nonneg fun l _ => mul_nonneg (hX0 j l) (hP0 l)
    have hfin := mul_nonneg hd0 (mul_nonneg hc key)
    rw [hk2, hd] at hfin
    nlinarith

/-- `∫_0^h a^s ds = (1 - a^h) / (-log a)` for `0 < a < 1`. -/
lemma integral_rpow_const (a h : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    ∫ s in (0 : ℝ)..h, a ^ s = (1 - a ^ h) / (-Real.log a) := by
  have hlog : Real.log a ≠ 0 := (Real.log_neg ha0 ha1).ne
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun s => a ^ s / Real.log a) (a ^ x) x := by
    intro x _
    have := (Real.hasStrictDerivAt_const_rpow ha0 x).hasDerivAt.div_const (Real.log a)
    simpa [mul_div_assoc, div_self hlog] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · rw [Real.rpow_zero]; field_simp; ring
  · exact (continuous_const.rpow continuous_id fun _ => Or.inl ha0.ne').intervalIntegrable _ _

end L43

namespace L43

/-- `Σ_i r_i ∏_{i' ≠ i} (1 - Q_{i'}) ≥ (∏ (1 - Q)) (1 - ∏(1 - r)) / (1 - λ (1 - ∏ (1 - p1)))`. -/
lemma pointwise_real {ι : Type*} [DecidableEq ι] (S : Finset ι) (Q r p1 : ι → ℝ) (lam : ℝ)
    (hl0 : 0 ≤ lam) (hl : lam ≤ 1 / 2) (hQ1 : ∀ i, Q i < 1) (hQlo : ∀ i, lam * p1 i ≤ Q i)
    (hp0 : ∀ i, 0 ≤ p1 i) (hpr : ∀ i, p1 i ≤ r i) (hr1 : ∀ i, r i ≤ 1) :
    (∏ i ∈ S, (1 - Q i)) * ((1 - ∏ i ∈ S, (1 - r i)) / (1 - lam * (1 - ∏ i ∈ S, (1 - p1 i)))) ≤
      ∑ i ∈ S, r i * ∏ k ∈ S.erase i, (1 - Q k) := by
  set P := ∏ i ∈ S, (1 - Q i) with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => by linarith [hQ1 i]
  have hsi := sum_ineq S lam hl0 hl (fun i => 1 - p1 i) (fun i => 1 - r i)
    (fun i => by linarith [hr1 i]) (fun i => by linarith [hpr i]) (fun i => by linarith [hp0 i])
  simp only [sub_sub_cancel] at hsi
  refine le_trans (mul_le_mul_of_nonneg_left hsi hP0) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hQi : 0 < 1 - Q i := by linarith [hQ1 i]
  have hD : 0 < 1 - lam * p1 i := by nlinarith [hp0 i, hpr i, hr1 i]
  have he : P = (1 - Q i) * ∏ k ∈ S.erase i, (1 - Q k) := by
    rw [hP, Finset.mul_prod_erase S (fun k => 1 - Q k) hi]
  have hE0 : 0 ≤ ∏ k ∈ S.erase i, (1 - Q k) := Finset.prod_nonneg fun k _ => by linarith [hQ1 k]
  rw [he]
  have hr0 : 0 ≤ r i := le_trans (hp0 i) (hpr i)
  -- (1-Q) E * r/(1-λp) ≤ r E  since 1 - Q ≤ 1 - λ p
  have : (1 - Q i) / (1 - lam * p1 i) ≤ 1 := by
    rw [div_le_one hD]; linarith [hQlo i]
  set E := ∏ k ∈ S.erase i, (1 - Q k)
  calc (1 - Q i) * E * (r i / (1 - lam * p1 i))
      = r i * E * ((1 - Q i) / (1 - lam * p1 i)) := by ring
    _ ≤ r i * E * 1 := mul_le_mul_of_nonneg_left this (mul_nonneg hr0 hE0)
    _ = r i * E := by ring

end L43

-- ===== part E =====
open MeasureTheory

namespace L43
open BlindProphetSec.Blind

lemma pieceAlpha_eq (m : ℕ) (hm : 1 ≤ m) (a : ℕ → ℝ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    pieceAlpha m a x = a (⌊x * m⌋₊ + 1) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hxm : 0 ≤ x * m := mul_nonneg hx0 hmpos.le
  unfold pieceAlpha
  rw [Finset.sum_eq_single (⌊x * m⌋₊ + 1)]
  · rw [if_pos]
    push_cast
    constructor
    · rw [div_le_iff₀ hmpos]
      have := Nat.floor_le hxm
      linarith
    · rw [lt_div_iff₀ hmpos]
      exact Nat.lt_floor_add_one _
  · intro j hj hne
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hne
    have hj' := Finset.mem_Icc.mp hj
    rw [div_le_iff₀ hmpos] at h1
    rw [lt_div_iff₀ hmpos] at h2
    have : ⌊x * m⌋₊ = j - 1 := by
      rw [Nat.floor_eq_iff hxm]
      push_cast [Nat.cast_sub hj'.1]
      constructor <;> linarith
    omega
  · intro h
    exfalso; apply h
    have hfl : ⌊x * m⌋₊ < m := by
      rw [Nat.floor_lt hxm]; nlinarith
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

lemma pieceAlpha_piece (m : ℕ) (hm : 1 ≤ m) (a : ℕ → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (y : ℝ) (hy0 : ((k : ℝ) - 1) / m ≤ y) (hy1 : y < (k : ℝ) / m) : pieceAlpha m a y = a k := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hy0' : 0 ≤ y := le_trans (div_nonneg (by linarith) hmpos.le) hy0
  have hy1' : y < 1 := lt_of_lt_of_le hy1 (by
    rw [div_le_one hmpos]; exact_mod_cast hkm)
  rw [pieceAlpha_eq m hm a y hy0' hy1']
  congr 1
  have hxm : 0 ≤ y * m := mul_nonneg hy0' hmpos.le
  have : ⌊y * m⌋₊ = k - 1 := by
    rw [Nat.floor_eq_iff hxm]
    rw [div_le_iff₀ hmpos] at hy0
    rw [lt_div_iff₀ hmpos] at hy1
    push_cast [Nat.cast_sub hk1]
    constructor <;> linarith
  omega

lemma pieceAlpha_ge_one (m : ℕ) (a : ℕ → ℝ) (x : ℝ) (hx : 1 ≤ x) : pieceAlpha m a x = 0 := by
  unfold pieceAlpha
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_Icc.mp hj
  rw [if_neg]
  rintro ⟨_, h2⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [lt_div_iff₀ hmpos] at h2
  have : (j : ℝ) ≤ m := by exact_mod_cast hj'.2
  nlinarith

lemma pieceAlpha_measurable (m : ℕ) (a : ℕ → ℝ) : Measurable (pieceAlpha m a) := by
  unfold pieceAlpha
  refine Finset.measurable_sum _ fun j _ => ?_
  exact Measurable.ite ((measurableSet_le measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const)) measurable_const measurable_const

/-- the piece index of `y ∈ [0,1)`. -/
lemma piece_of (m : ℕ) (hm : 1 ≤ m) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∃ k, 1 ≤ k ∧ k ≤ m ∧ ((k : ℝ) - 1) / m ≤ y ∧ y < (k : ℝ) / m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hxm : 0 ≤ y * m := mul_nonneg hy0 hmpos.le
  refine ⟨⌊y * m⌋₊ + 1, by omega, ?_, ?_, ?_⟩
  · have : ⌊y * m⌋₊ < m := by rw [Nat.floor_lt hxm]; nlinarith
    omega
  · push_cast; rw [div_le_iff₀ hmpos]; have := Nat.floor_le hxm; linarith
  · push_cast; rw [lt_div_iff₀ hmpos]; exact Nat.lt_floor_add_one _

lemma unif01_Ico {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) : unif01 (Set.Ico x y) = ENNReal.ofReal (y - x) := by
  unfold unif01
  rw [Measure.restrict_apply measurableSet_Ico]
  have : Set.Ico x y ∩ Set.Icc 0 1 = Set.Ico x y := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc]
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, by linarith [h.1], by linarith [h.2]⟩
  rw [this, Real.volume_Ico]

lemma unif01_Icc {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) : unif01 (Set.Icc x y) = ENNReal.ofReal (y - x) := by
  unfold unif01
  rw [Measure.restrict_apply measurableSet_Icc]
  have : Set.Icc x y ∩ Set.Icc 0 1 = Set.Icc x y := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Icc]
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, by linarith [h.1], by linarith [h.2]⟩
  rw [this, Real.volume_Icc]

lemma unif01_Iio_zero : unif01 (Set.Iio 0) = 0 := by
  unfold unif01
  rw [Measure.restrict_apply measurableSet_Iio]
  have : Set.Iio (0 : ℝ) ∩ Set.Icc 0 1 = ∅ := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_and, not_le]; intro h h'; linarith
  rw [this, measure_empty]

lemma unif01_singleton (c : ℝ) : unif01 {c} = 0 := by
  unfold unif01
  rw [Measure.restrict_apply (measurableSet_singleton c)]
  exact measure_mono_null Set.inter_subset_left (Real.volume_singleton)

end L43

namespace L43
open BlindProphetSec.Blind

section pieces
variable {m : ℕ} {a : ℕ → ℝ}

lemma a_le_a1 (hm : 1 ≤ m) (ha : AntitoneOn a (Set.Icc 1 m)) {l : ℕ} (hl1 : 1 ≤ l) (hlm : l ≤ m) :
    a l ≤ a 1 := ha ⟨le_rfl, hm⟩ ⟨hl1, hlm⟩ hl1

lemma pieceAlpha_le_a1 (hm : 1 ≤ m) (ha : AntitoneOn a (Set.Icc 1 m)) (ha0 : 0 ≤ a 1)
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : pieceAlpha m a z ≤ a 1 := by
  rcases lt_or_eq_of_le hz1 with h | h
  · obtain ⟨l, hl1, hlm, h0, h1⟩ := piece_of m hm z hz0 h
    rw [pieceAlpha_piece m hm a l hl1 hlm z h0 h1]
    exact a_le_a1 hm ha hl1 hlm
  · rw [pieceAlpha_ge_one m a z h.ge]; exact ha0

variable (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (F : ℝ → ℝ) (hF : Measurable F)
include hF

lemma rect_meas (l : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) :
    (ρ.prod unif01) ({v | a l < F v} ×ˢ Set.Ico x y) = ρ {v | a l < F v} * ENNReal.ofReal (y - x) := by
  rw [Measure.prod_prod, unif01_Ico hx hy]

lemma Q_upper (hm : 1 ≤ m) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (y : ℝ)
    (hy0 : ((k : ℝ) - 1) / m ≤ y) (hy1 : y < (k : ℝ) / m) :
    (ρ.prod unif01) {q | q.2 ≤ y ∧ pieceAlpha m a q.2 < F q.1} ≤
      ∑ l ∈ Finset.Ico 1 k, ρ {v | a l < F v} * ENNReal.ofReal (1 / m) +
        ρ {v | a k < F v} * ENNReal.ofReal (y - ((k : ℝ) - 1) / m) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hy1' : y < 1 := lt_of_lt_of_le hy1 (by rw [div_le_one hmpos]; exact hkm')
  set U : Set (ℝ × ℝ) := (Set.univ ×ˢ Set.Iio 0) ∪
    (⋃ l ∈ Finset.Ico 1 k, {v | a l < F v} ×ˢ Set.Ico (((l : ℝ) - 1) / m) ((l : ℝ) / m)) ∪
      ({v | a k < F v} ×ˢ Set.Icc (((k : ℝ) - 1) / m) y) with hU
  have hsub : {q : ℝ × ℝ | q.2 ≤ y ∧ pieceAlpha m a q.2 < F q.1} ⊆ U := by
    rintro ⟨v, z⟩ ⟨hz, hfire⟩
    simp only at hz hfire
    by_cases hz0 : z < 0
    · left; left; exact ⟨Set.mem_univ _, hz0⟩
    push Not at hz0
    obtain ⟨l, hl1, hlm, h0, h1⟩ := piece_of m hm z hz0 (lt_of_le_of_lt hz hy1')
    rw [pieceAlpha_piece m hm a l hl1 hlm z h0 h1] at hfire
    have hlk : l ≤ k := by
      have : ((l : ℝ) - 1) / m < (k : ℝ) / m := lt_of_le_of_lt h0 (lt_of_le_of_lt hz hy1)
      rw [div_lt_div_iff_of_pos_right hmpos] at this
      have : (l : ℝ) < k + 1 := by linarith
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
    rcases lt_or_eq_of_le hlk with hlk | hlk
    · left; right
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_Ico]
      exact ⟨l, Finset.mem_Ico.mpr ⟨hl1, hlk⟩, hfire, h0, h1⟩
    · right
      subst hlk
      exact ⟨hfire, h0, hz⟩
  refine le_trans (measure_mono hsub) ?_
  refine le_trans (measure_union_le _ _) ?_
  refine add_le_add (le_trans (measure_union_le _ _) ?_) ?_
  · rw [Measure.prod_prod, unif01_Iio_zero, mul_zero, zero_add]
    refine le_trans (measure_biUnion_finset_le _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_Ico.mp hl
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl'.1
    have hlk : (l : ℝ) < k := by exact_mod_cast hl'.2
    rw [rect_meas ρ F hF l _ _ (div_nonneg (by linarith) hmpos.le)
      (by rw [div_le_one hmpos]; linarith)]
    congr 2; ring
  · rw [Measure.prod_prod, unif01_Icc (div_nonneg (by linarith) hmpos.le) hy1'.le]

lemma Q_lower (hm : 1 ≤ m) (ha : AntitoneOn a (Set.Icc 1 m)) (ha0 : 0 ≤ a 1) (y : ℝ)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ρ {v | a 1 < F v} * ENNReal.ofReal y ≤
      (ρ.prod unif01) {q | q.2 ≤ y ∧ pieceAlpha m a q.2 < F q.1} := by
  have : {v | a 1 < F v} ×ˢ Set.Icc 0 y ⊆ {q : ℝ × ℝ | q.2 ≤ y ∧ pieceAlpha m a q.2 < F q.1} := by
    rintro ⟨v, z⟩ ⟨hv, hz⟩
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hv hz ⊢
    exact ⟨hz.2, lt_of_le_of_lt (pieceAlpha_le_a1 hm ha ha0 hz.1 (hz.2.trans hy1)) hv⟩
  refine le_trans (le_of_eq ?_) (measure_mono this)
  rw [Measure.prod_prod, unif01_Icc le_rfl hy1, sub_zero]

lemma C_lower (hm : 1 ≤ m) (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m + 1) :
    ∑ l ∈ Finset.Ico 1 j, ρ {v | a l < F v} * ENNReal.ofReal (1 / m) ≤
      (ρ.prod unif01) {q | 0 ≤ q.2 ∧ q.2 < ((j : ℝ) - 1) / m ∧ pieceAlpha m a q.2 < F q.1} := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmeas : ∀ l, MeasurableSet ({v | a l < F v} ×ˢ Set.Ico (((l : ℝ) - 1) / m) ((l : ℝ) / m)) :=
    fun l => (measurableSet_lt measurable_const hF).prod measurableSet_Ico
  have hdisj : (↑(Finset.Ico 1 j) : Set ℕ).PairwiseDisjoint
      (fun l => {v | a l < F v} ×ˢ Set.Ico (((l : ℝ) - 1) / m) ((l : ℝ) / m)) := by
    intro l _ l' _ hll'
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨v, z⟩ ⟨_, hz⟩ ⟨_, hz'⟩
    simp only [Set.mem_Ico] at hz hz'
    rw [div_le_iff₀ hmpos, lt_div_iff₀ hmpos] at hz hz'
    have h1 : (l : ℝ) - 1 < l' := by nlinarith
    have h2 : (l' : ℝ) - 1 < l := by nlinarith
    have h1' : l < l' + 1 := by exact_mod_cast (by linarith : (l : ℝ) < l' + 1)
    have h2' : l' < l + 1 := by exact_mod_cast (by linarith : (l' : ℝ) < l + 1)
    omega
  have hsub : (⋃ l ∈ Finset.Ico 1 j, {v | a l < F v} ×ˢ Set.Ico (((l : ℝ) - 1) / m) ((l : ℝ) / m))
      ⊆ {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 < ((j : ℝ) - 1) / m ∧ pieceAlpha m a q.2 < F q.1} := by
    intro q hq
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_Ico] at hq
    obtain ⟨l, hl, hv, h0, h1⟩ := hq
    have hl' := Finset.mem_Ico.mp hl
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl'.1
    have hlj : (l : ℝ) + 1 ≤ j := by exact_mod_cast hl'.2
    refine ⟨le_trans (div_nonneg (by linarith) hmpos.le) h0, lt_of_lt_of_le h1 ?_, ?_⟩
    · rw [div_le_div_iff_of_pos_right hmpos]; linarith
    · rw [pieceAlpha_piece m hm a l hl'.1 (by omega) q.2 h0 h1]; exact hv
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [measure_biUnion_finset hdisj (fun l _ => hmeas l)]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_Ico.mp hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl'.1
  have hlm : (l : ℝ) ≤ m := by
    have : l ≤ m := by omega
    exact_mod_cast this
  rw [rect_meas ρ F hF l _ _ (div_nonneg (by linarith) hmpos.le)
    (by rw [div_le_one hmpos]; linarith)]
  congr 2; ring

end pieces
end L43

-- ===== part F =====
open MeasureTheory

namespace L43
open BlindProphetSec.Blind

section arrival
variable {n : ℕ} (μ : Fin (n+1) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]

/-- the item laws `(value, arrival time)`. -/
noncomputable abbrev nuI (i : Fin (n+1)) : Measure (ℝ × ℝ) := (μ i).prod unif01

lemma ties_null :
    Measure.pi (nuI μ) {w | ∃ i k, i ≠ k ∧ (w i).2 = (w k).2} = 0 := by
  classical
  have : {w : Fin (n+1) → ℝ × ℝ | ∃ i k, i ≠ k ∧ (w i).2 = (w k).2} =
      ⋃ i, ⋃ k, {w | i ≠ k ∧ (w i).2 = (w k).2} := by ext; simp
  rw [this]
  refine measure_iUnion_null fun i => measure_iUnion_null fun k => ?_
  by_cases hik : i = k
  · simp [hik]
  obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (Ne.symm hik)
  set B : Fin (n+1) → Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    fun j => if j = k then {pq | pq.2.2 = pq.1.2} else Set.univ with hB
  have hBm : ∀ j, MeasurableSet (B j) := by
    intro j; simp only [hB]; split_ifs
    · exact measurableSet_eq_fun (measurable_snd.snd) (measurable_fst.snd)
    · exact MeasurableSet.univ
  refine measure_mono_null (t := {w | w i ∈ Set.univ ∧
      ∀ k' : Fin n, (w i, w (i.succAbove k')) ∈ B (i.succAbove k')}) ?_ ?_
  · rintro w ⟨_, hw⟩
    refine ⟨Set.mem_univ _, fun k' => ?_⟩
    simp only [hB]
    split_ifs with h
    · rw [h]; exact hw.symm
    · exact Set.mem_univ _
  rw [pi_fub (nuI μ) i Set.univ MeasurableSet.univ B hBm]
  have h0 : ∀ p : ℝ × ℝ, ∏ k' : Fin n, nuI μ (i.succAbove k')
      {q | (p, q) ∈ B (i.succAbove k')} = 0 := by
    intro p
    refine Finset.prod_eq_zero (Finset.mem_univ z) ?_
    rw [hz]
    have : {q : ℝ × ℝ | (p, q) ∈ B k} = Set.univ ×ˢ {p.2} := by
      ext q; simp [hB]
    rw [this, nuI, Measure.prod_prod, unif01_singleton, mul_zero]
  simp [h0]

omit [∀ i, IsProbabilityMeasure (μ i)] in
lemma prod_erase_eq {M : Type*} [CommMonoid M] (i : Fin (n+1)) (f : Fin (n+1) → M) :
    ∏ k ∈ Finset.univ.erase i, f k = ∏ k' : Fin n, f (i.succAbove k') := by
  classical
  rw [← Finset.compl_singleton, ← Fin.image_succAbove_univ,
    Finset.prod_image (fun x _ y _ h => Fin.succAbove_right_injective h)]

lemma neg_null :
    Measure.pi (nuI μ) {w | ∃ k, (w k).2 < 0} = 0 := by
  have : {w : Fin (n+1) → ℝ × ℝ | ∃ k, (w k).2 < 0} =
      ⋃ k, Function.eval k ⁻¹' (Set.univ ×ˢ Set.Iio 0) := by ext; simp
  rw [this]
  refine measure_iUnion_null fun k => Measure.pi_eval_preimage_null _ ?_
  rw [nuI, Measure.prod_prod, unif01_Iio_zero, mul_zero]

end arrival
end L43

namespace L43
open BlindProphetSec.Blind

section arrival2
variable {n : ℕ} (μ : Fin (n+1) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
  (α F : ℝ → ℝ)

/-- someone fires with arrival time in `[0, x0)`. -/
def Dset (x0 : ℝ) : Set (Fin (n+1) → ℝ × ℝ) :=
  {w | ∃ i, 0 ≤ (w i).2 ∧ (w i).2 < x0 ∧ fire α F (w i)}

lemma D_sub (x0 : ℝ) : Dset (n := n) α F x0 ⊆
    (⋃ i, Gev α F i ∩ {w | 0 ≤ (w i).2 ∧ (w i).2 < x0}) ∪
      ({w | ∃ i k, i ≠ k ∧ (w i).2 = (w k).2} ∪ {w | ∃ k, (w k).2 < 0}) := by
  classical
  rintro w ⟨i0, h0, h1, h2⟩
  by_cases hbad : (∃ i k, i ≠ k ∧ (w i).2 = (w k).2) ∨ (∃ k, (w k).2 < 0)
  · right; exact hbad
  left
  push Not at hbad
  obtain ⟨hinj, hnn⟩ := hbad
  set T := Finset.univ.filter (fun i => 0 ≤ (w i).2 ∧ (w i).2 < x0 ∧ fire α F (w i)) with hTdef
  have hT : T.Nonempty := ⟨i0, by simp [T, h0, h1, h2]⟩
  obtain ⟨i, hi, hmin⟩ := T.exists_min_image (fun i => (w i).2) hT
  simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  refine Set.mem_iUnion.mpr ⟨i, ⟨hi.2.2, fun k hk hle hfk => ?_⟩, hi.1, hi.2.1⟩
  have hne : (w k).2 ≠ (w i).2 := hinj k i hk
  have hlt : (w k).2 < (w i).2 := lt_of_le_of_ne hle hne
  have hkT : k ∈ T := by
    simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hnn k, by linarith [hi.2.1], hfk⟩
  have := hmin k hkT
  linarith

variable (hα : Measurable α) (hF : Measurable F)
include hα hF

lemma D_toReal (x0 : ℝ) :
    (Measure.pi (nuI μ) (Dset (n := n) α F x0)).toReal =
      1 - ∏ i, (1 - (nuI μ i {q | 0 ≤ q.2 ∧ q.2 < x0 ∧ fire α F q}).toReal) := by
  have hf := measurableSet_fire hα hF
  set C : Set (ℝ × ℝ) := {q | 0 ≤ q.2 ∧ q.2 < x0 ∧ fire α F q} with hC
  have hCm : MeasurableSet C :=
    (measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_const).inter hf)
  have hD : Dset (n := n) α F x0 = (Set.univ.pi fun _ => Cᶜ)ᶜ := by
    ext w; simp [Dset, C, Set.mem_pi]
  rw [hD, prob_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => hCm.compl), Measure.pi_pi,
    ENNReal.toReal_sub_of_le (Finset.prod_le_one' fun i _ => prob_le_one) ENNReal.one_ne_top,
    ENNReal.toReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prob_compl_eq_one_sub hCm, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp

lemma split_ge (x0 t : ℝ)
    (hfl : ∀ q : ℝ × ℝ, 0 ≤ q.2 → q.2 < x0 → fire α F q → t < q.1) :
    Measure.pi (nuI μ) (Dset (n := n) α F x0) +
        ∑ i, Measure.pi (nuI μ) (Gev α F i ∩ {w | x0 ≤ (w i).2 ∧ t < (w i).1}) ≤
      ∑ i, Measure.pi (nuI μ) (Gev α F i ∩ {w | t < (w i).1}) := by
  have hbad : Measure.pi (nuI μ)
      ({w | ∃ i k, i ≠ k ∧ (w i).2 = (w k).2} ∪ {w | ∃ k, (w k).2 < 0}) = 0 :=
    measure_union_null (ties_null μ) (neg_null μ)
  have h1 : Measure.pi (nuI μ) (Dset (n := n) α F x0) ≤
      ∑ i, Measure.pi (nuI μ) (Gev α F i ∩ {w | 0 ≤ (w i).2 ∧ (w i).2 < x0}) := by
    refine le_trans (measure_mono (D_sub (n := n) α F x0)) ?_
    refine le_trans (measure_union_le _ _) ?_
    rw [hbad, add_zero]
    exact measure_iUnion_fintype_le _ _
  refine le_trans (add_le_add_left h1 _) ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hm2 : MeasurableSet (Gev α F i ∩ {w : Fin (n+1) → ℝ × ℝ | x0 ≤ (w i).2 ∧ t < (w i).1}) :=
    (measurableSet_Gev hα hF i).inter
      ((measurableSet_le measurable_const ((measurable_pi_apply i).snd) :
          MeasurableSet {w : Fin (n+1) → ℝ × ℝ | x0 ≤ (w i).2}).inter
        (measurableSet_lt measurable_const ((measurable_pi_apply i).fst) :
          MeasurableSet {w : Fin (n+1) → ℝ × ℝ | t < (w i).1}))
  rw [← measure_union _ hm2]
  · refine measure_mono ?_
    rintro w (⟨hg, h0, h1⟩ | ⟨hg, h0, h1⟩)
    · exact ⟨hg, hfl (w i) h0 h1 hg.1⟩
    · exact ⟨hg, h1⟩
  · rw [Set.disjoint_left]
    rintro w ⟨_, _, h1⟩ ⟨_, h0, _⟩
    linarith

lemma term2_ge (i : Fin (n+1)) (x0 t : ℝ)
    (hfr : ∀ v y, t < v → x0 ≤ y → y < 1 → fire α F (v, y)) :
    μ i (Set.Ioi t) * ∫⁻ y in Set.Ico x0 1,
        ∏ k ∈ Finset.univ.erase i, nuI μ k {q | ¬ (q.2 ≤ y ∧ fire α F q)} ∂unif01 ≤
      Measure.pi (nuI μ) (Gev α F i ∩ {w | x0 ≤ (w i).2 ∧ t < (w i).1}) := by
  have hf := measurableSet_fire hα hF
  set A : Set (ℝ × ℝ) := {p | fire α F p ∧ x0 ≤ p.2 ∧ t < p.1} with hA
  have hAm : MeasurableSet A := hf.inter ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_const measurable_fst))
  set B : Fin (n+1) → Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    fun _ => {pq | ¬ (pq.2.2 ≤ pq.1.2 ∧ fire α F pq.2)} with hB
  have hBm : ∀ j, MeasurableSet (B j) := fun j =>
    ((measurableSet_le measurable_snd.snd measurable_fst.snd).inter
      (measurable_snd hf)).compl
  have hset : Gev α F i ∩ {w | x0 ≤ (w i).2 ∧ t < (w i).1} =
      {w | w i ∈ A ∧ ∀ k : Fin n, (w i, w (i.succAbove k)) ∈ B (i.succAbove k)} := by
    ext w
    simp only [Gev, Set.mem_inter_iff, Set.mem_ofPred_eq, hA, hB]
    constructor
    · rintro ⟨⟨hf1, hf2⟩, h0, h1⟩
      exact ⟨⟨hf1, h0, h1⟩, fun k ⟨h3, h4⟩ => hf2 _ (Fin.succAbove_ne i k) h3 h4⟩
    · rintro ⟨⟨hf1, h0, h1⟩, hk⟩
      refine ⟨⟨hf1, fun k hki h3 h4 => ?_⟩, h0, h1⟩
      obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hki
      exact hk z ⟨h3, h4⟩
  rw [hset, pi_fub (nuI μ) i A hAm B hBm]
  set Φ : ℝ → ENNReal := fun y =>
    ∏ k ∈ Finset.univ.erase i, nuI μ k {q | ¬ (q.2 ≤ y ∧ fire α F q)} with hΦ
  have hΦanti : Antitone Φ := by
    intro y y' hyy'
    refine Finset.prod_le_prod' fun k _ => measure_mono ?_
    intro q hq hq'
    exact hq ⟨le_trans hq'.1 hyy', hq'.2⟩
  have hΦm : Measurable Φ := hΦanti.measurable
  have hint : ∀ p : ℝ × ℝ, ∏ k : Fin n, nuI μ (i.succAbove k)
      {q | (p, q) ∈ B (i.succAbove k)} = Φ p.2 := by
    intro p
    simp only [hΦ]
    rw [prod_erase_eq]
    rfl
  simp_rw [hint]
  have hsub : Set.Ioi t ×ˢ Set.Ico x0 1 ⊆ A := by
    rintro ⟨v, y⟩ ⟨hv, hy⟩
    exact ⟨hfr v y hv hy.1 hy.2, hy.1, hv⟩
  refine le_trans (le_of_eq ?_) (lintegral_mono_set hsub)
  rw [← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ico)]
  have : (Set.Ioi t ×ˢ Set.Ico x0 1).indicator (fun p : ℝ × ℝ => Φ p.2) =
      fun p => (Set.Ioi t).indicator (fun _ => (1 : ENNReal)) p.1 *
        (Set.Ico x0 1).indicator Φ p.2 := by
    funext p
    by_cases h1 : p.1 ∈ Set.Ioi t <;> by_cases h2 : p.2 ∈ Set.Ico x0 1 <;>
      simp [Set.indicator, h1, h2, Set.mem_prod]
  rw [this, nuI, lintegral_prod_mul ((measurable_const.indicator measurableSet_Ioi).aemeasurable)
    ((hΦm.indicator measurableSet_Ico).aemeasurable), lintegral_indicator measurableSet_Ioi,
    lintegral_indicator measurableSet_Ico]
  simp

end arrival2
end L43

-- ===== part G =====
open MeasureTheory

namespace L43
open BlindProphetSec.Blind

section levels
variable {n : ℕ} (μ : Fin (n+1) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
  [∀ i, NullSingletonClass (μ i)] (hnn : ∀ i, μ i (Set.Iio 0) = 0)
include hnn

lemma prod_one_sub_level {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∏ i, (1 - (μ i {v | β < Fmax μ v}).toReal) = β := by
  obtain ⟨τ, hτ, hFτ⟩ := Fmax_level μ hnn hβ0 hβ1
  have : ∀ i, 1 - (μ i {v | β < Fmax μ v}).toReal = (μ i (Set.Iic τ)).toReal := by
    intro i
    have hc : {v | β < Fmax μ v} = (Set.Iic τ)ᶜ := by
      rw [← hτ]; ext v; simp
    rw [hc, prob_compl_eq_one_sub measurableSet_Iic,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
    simp
  simp_rw [this]
  rw [← Fmax_eq_prod, hFτ]

end levels

lemma level_mono {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (F : ℝ → ℝ) {β β' : ℝ} (h : β ≤ β') :
    (ρ {v | β' < F v}).toReal ≤ (ρ {v | β < F v}).toReal :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun v hv => lt_of_le_of_lt h hv)

lemma toReal_le_one {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (s : Set ℝ) : (ρ s).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma toReal_le_one' {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ]
    (s : Set X) : (ρ s).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

section Qreal
variable {m : ℕ} {a : ℕ → ℝ} (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (F : ℝ → ℝ) (hF : Measurable F)
include hF

lemma Qr_upper (hm : 1 ≤ m) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (y : ℝ)
    (hy0 : ((k : ℝ) - 1) / m ≤ y) (hy1 : y < (k : ℝ) / m) :
    ((ρ.prod unif01) {q | q.2 ≤ y ∧ fire (pieceAlpha m a) F q}).toReal ≤
      ∑ l ∈ Finset.Ico 1 k, (1 / (m : ℝ)) * (ρ {v | a l < F v}).toReal +
        (y - ((k : ℝ) - 1) / m) * (ρ {v | a k < F v}).toReal := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Q_upper (a := a) ρ F hF hm k hk1 hkm y hy0 hy1
  have hne : ∑ l ∈ Finset.Ico 1 k, ρ {v | a l < F v} * ENNReal.ofReal (1 / m) +
        ρ {v | a k < F v} * ENNReal.ofReal (y - ((k : ℝ) - 1) / m) ≠ ⊤ := by
    refine ENNReal.add_ne_top.mpr ⟨?_, ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top⟩
    exact (ENNReal.sum_lt_top.mpr fun l _ =>
      ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top).ne
  refine le_trans (ENNReal.toReal_mono hne h) (le_of_eq ?_)
  rw [ENNReal.toReal_add (ENNReal.sum_lt_top.mpr fun l _ =>
      ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top).ne
      (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum (fun l _ => ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; ring
  · ring

lemma Qr_lower (hm : 1 ≤ m) (ha : AntitoneOn a (Set.Icc 1 m)) (ha0 : 0 ≤ a 1) (y : ℝ)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y * (ρ {v | a 1 < F v}).toReal ≤
      ((ρ.prod unif01) {q | q.2 ≤ y ∧ fire (pieceAlpha m a) F q}).toReal := by
  have h := Q_lower (a := a) ρ F hF hm ha ha0 y hy0 hy1
  have := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hy0] at this
  rw [mul_comm]; exact this

lemma Cr_lower (hm : 1 ≤ m) (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m + 1) :
    ∑ l ∈ Finset.Ico 1 j, (1 / (m : ℝ)) * (ρ {v | a l < F v}).toReal ≤
      ((ρ.prod unif01) {q | 0 ≤ q.2 ∧ q.2 < ((j : ℝ) - 1) / m ∧
        fire (pieceAlpha m a) F q}).toReal := by
  have h := C_lower (a := a) ρ F hF hm j hj1 hjm
  have := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_sum (fun l _ => ENNReal.mul_ne_top (measure_ne_top _ _)
    ENNReal.ofReal_ne_top)] at this
  refine le_trans (le_of_eq ?_) this
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; ring

end Qreal
end L43

namespace L43
open BlindProphetSec.Blind

lemma S_lower {ι : Type*} [Fintype ι] (m k : ℕ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (p : ι → ℕ → ℝ) (Q : ι → ℝ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1 / m)
    (hp0 : ∀ i l, 0 ≤ p i l) (hp1 : ∀ i l, p i l ≤ 1)
    (hQ : ∀ i, Q i ≤ ∑ l ∈ Finset.Ico 1 k, (1 / (m : ℝ)) * p i l + s * p i k)
    (A : ℕ → ℝ) (hA : ∀ l, 1 ≤ l → l ≤ m → ∏ i, (1 - p i l) = A l) :
    (∏ l ∈ Finset.Ico 1 k, A l) ^ ((1 : ℝ) / m) * A k ^ s ≤ ∏ i, (1 - Q i) := by
  classical
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hcard : ((Finset.Ico 1 k).card : ℝ) = k - 1 := by
    rw [Nat.card_Ico]; push_cast [Nat.cast_sub hk1]; ring
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hknot : k ∉ Finset.Ico 1 k := by simp
  set w : ℕ → ℝ := fun l => if l = k then s else 1 / m with hw
  have hwsum : ∑ l ∈ insert k (Finset.Ico 1 k), w l = s + (k - 1) / m := by
    rw [Finset.sum_insert hknot]
    have : ∑ l ∈ Finset.Ico 1 k, w l = ∑ l ∈ Finset.Ico 1 k, (1 / (m : ℝ)) :=
      Finset.sum_congr rfl fun l hl => by
        simp only [hw]; rw [if_neg (by intro h; subst h; exact hknot hl)]
    rw [this, Finset.sum_const, nsmul_eq_mul, hcard]; simp [hw]; ring
  have hper : ∀ i, (1 - p i k) ^ s * ∏ l ∈ Finset.Ico 1 k, (1 - p i l) ^ ((1 : ℝ) / m) ≤
      1 - Q i := by
    intro i
    have h := amgm_sub (insert k (Finset.Ico 1 k)) w (fun l => 1 - p i l)
      (fun l _ => by simp only [hw]; split_ifs <;> positivity)
      (by rw [hwsum]
          have : s + (k - 1) / m < k / m := by
            have : s + ((k : ℝ) - 1) / m < 1 / m + (k - 1) / m := by linarith
            calc _ < _ := this
              _ = k / m := by ring
          have : (k : ℝ) / m ≤ 1 := by rw [div_le_one hmpos]; exact hkm'
          linarith)
      (fun l _ => by linarith [hp1 i l])
    rw [Finset.prod_insert hknot, Finset.sum_insert hknot] at h
    have e1 : ∏ l ∈ Finset.Ico 1 k, (1 - p i l) ^ w l =
        ∏ l ∈ Finset.Ico 1 k, (1 - p i l) ^ ((1 : ℝ) / m) :=
      Finset.prod_congr rfl fun l hl => by
        simp only [hw]; rw [if_neg (by intro h; subst h; exact hknot hl)]
    have e2 : ∑ l ∈ Finset.Ico 1 k, w l * (1 - (1 - p i l)) =
        ∑ l ∈ Finset.Ico 1 k, (1 / (m : ℝ)) * p i l :=
      Finset.sum_congr rfl fun l hl => by
        simp only [hw]; rw [if_neg (by intro h; subst h; exact hknot hl)]; ring
    rw [e1, e2] at h
    simp only [hw, if_pos rfl] at h
    have := hQ i
    linarith
  calc (∏ l ∈ Finset.Ico 1 k, A l) ^ ((1 : ℝ) / m) * A k ^ s
      = ∏ i, ((1 - p i k) ^ s * ∏ l ∈ Finset.Ico 1 k, (1 - p i l) ^ ((1 : ℝ) / m)) := by
        rw [Finset.prod_mul_distrib, Real.finsetProd_rpow _ _ (fun i _ => by linarith [hp1 i k]),
          hA k hk1 hkm, Finset.prod_comm]
        rw [mul_comm]
        congr 1
        rw [← Real.finsetProd_rpow _ _ (fun l hl => ?_)]
        · refine Finset.prod_congr rfl fun l hl => ?_
          have hl' := Finset.mem_Ico.mp hl
          rw [← hA l hl'.1 (by omega), Real.finsetProd_rpow _ _
            (fun i _ => by linarith [hp1 i l])]
        · have hl' := Finset.mem_Ico.mp hl
          rw [← hA l hl'.1 (by omega)]
          exact Finset.prod_nonneg fun i _ => by linarith [hp1 i l]
    _ ≤ ∏ i, (1 - Q i) := Finset.prod_le_prod (fun i _ => mul_nonneg
          (Real.rpow_nonneg (by linarith [hp1 i k]) _)
          (Finset.prod_nonneg fun l _ => Real.rpow_nonneg (by linarith [hp1 i l]) _))
        (fun i _ => hper i)

end L43

namespace L43
open BlindProphetSec.Blind

lemma gFun_eq (m k : ℕ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (A1 : ℝ) :
    gFun m A1 (k - 1) = 1 / (1 - min (((k : ℝ) - 1) / m) (1 / 2) * (1 - A1)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [Nat.cast_sub hk1]; ring
  unfold gFun
  rw [hc]
  split_ifs with h
  · rw [min_eq_left]
    rw [div_le_iff₀ hmpos]; linarith
  · rw [min_eq_right]
    · field_simp; ring
    · push Not at h
      rw [le_div_iff₀ hmpos]; linarith

lemma pointwise_full {ι : Type*} [Fintype ι] [DecidableEq ι] (m k j : ℕ) (hm : 1 ≤ m)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hkm : k ≤ m) (A : ℕ → ℝ) (p : ι → ℕ → ℝ) (Q r : ι → ℝ) (y : ℝ)
    (hy0 : ((k : ℝ) - 1) / m ≤ y) (hy1 : y < (k : ℝ) / m)
    (hp0 : ∀ i l, 0 ≤ p i l) (hp1 : ∀ i l, p i l ≤ 1)
    (hA : ∀ l, 1 ≤ l → l ≤ m → ∏ i, (1 - p i l) = A l) (hA1 : A 1 < 1)
    (hQup : ∀ i, Q i ≤ ∑ l ∈ Finset.Ico 1 k, (1 / (m : ℝ)) * p i l +
      (y - ((k : ℝ) - 1) / m) * p i k)
    (hQlo : ∀ i, y * p i 1 ≤ Q i) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hpr : 2 ≤ j → ∀ i, p i 1 ≤ r i) :
    (1 - ∏ i, (1 - r i)) * ((∏ l ∈ Finset.Ico 1 k, A l) ^ ((1 : ℝ) / m) *
        (if j = 1 then 1 else gFun m (A 1) (k - 1))) * A k ^ (y - ((k : ℝ) - 1) / m) ≤
      ∑ i, r i * ∏ i' ∈ Finset.univ.erase i, (1 - Q i') := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hk1 : 1 ≤ k := le_trans hj1 hjk
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  set s := y - ((k : ℝ) - 1) / m with hs
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s < 1 / m := by
    have : (k : ℝ) / m = ((k : ℝ) - 1) / m + 1 / m := by ring
    linarith
  have hy0' : 0 ≤ y := le_trans (div_nonneg (by linarith) hmpos.le) hy0
  have hcard : ((Finset.Ico 1 k).card : ℝ) = k - 1 := by
    rw [Nat.card_Ico]; push_cast [Nat.cast_sub hk1]; ring
  have hQ1 : ∀ i, Q i < 1 := by
    intro i
    have h1 : ∑ l ∈ Finset.Ico 1 k, (1 / (m : ℝ)) * p i l ≤ ((k : ℝ) - 1) / m := by
      calc ∑ l ∈ Finset.Ico 1 k, (1 / (m : ℝ)) * p i l
          ≤ ∑ l ∈ Finset.Ico 1 k, (1 / (m : ℝ)) :=
            Finset.sum_le_sum fun l _ => by
              have := hp1 i l; have : (0 : ℝ) ≤ 1 / m := by positivity
              nlinarith
        _ = ((k : ℝ) - 1) / m := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
    have h2 : s * p i k ≤ s := by nlinarith [hp1 i k]
    have h3 : (k : ℝ) / m ≤ 1 := by rw [div_le_one hmpos]; exact hkm'
    have := hQup i
    have : ((k : ℝ) - 1) / m + s < k / m := by
      have : (k : ℝ) / m = ((k : ℝ) - 1) / m + 1 / m := by ring
      linarith
    linarith
  have hS := S_lower m k hm hk1 hkm p Q s hs0 hs1 hp0 hp1 hQup A hA
  have hSnn : 0 ≤ (∏ l ∈ Finset.Ico 1 k, A l) ^ ((1 : ℝ) / m) * A k ^ s := by
    have hAk : 0 ≤ A k := by rw [← hA k hk1 hkm]; exact Finset.prod_nonneg fun i _ => by linarith [hp1 i k]
    have hAl : 0 ≤ ∏ l ∈ Finset.Ico 1 k, A l := Finset.prod_nonneg fun l hl => by
      have hl' := Finset.mem_Ico.mp hl
      rw [← hA l hl'.1 (by omega)]; exact Finset.prod_nonneg fun i _ => by linarith [hp1 i l]
    exact mul_nonneg (Real.rpow_nonneg hAl _) (Real.rpow_nonneg hAk _)
  have hR0 : 0 ≤ 1 - ∏ i, (1 - r i) := by
    have : ∏ i, (1 - r i) ≤ 1 := Finset.prod_le_one (fun i _ => by linarith [hr1 i])
      (fun i _ => by linarith [hr0 i])
    linarith
  by_cases hj : j = 1
  · rw [if_pos hj, mul_one]
    have h := pointwise_real Finset.univ Q r (fun _ => 0) 0 le_rfl (by norm_num) hQ1
      (fun i => by simp; linarith [hQlo i, mul_nonneg hy0' (hp0 i 1)]) (fun _ => le_rfl) hr0 hr1
    simp only [zero_mul, sub_zero, div_one] at h
    calc (1 - ∏ i, (1 - r i)) * (∏ l ∈ Finset.Ico 1 k, A l) ^ ((1 : ℝ) / m) * A k ^ s
        = ((∏ l ∈ Finset.Ico 1 k, A l) ^ ((1 : ℝ) / m) * A k ^ s) * (1 - ∏ i, (1 - r i)) := by
          ring
      _ ≤ (∏ i, (1 - Q i)) * (1 - ∏ i, (1 - r i)) := mul_le_mul_of_nonneg_right hS hR0
      _ ≤ _ := h
  · rw [if_neg hj]
    have hj2 : 2 ≤ j := by omega
    set lam := min (((k : ℝ) - 1) / m) (1 / 2) with hlam
    have hl0 : 0 ≤ lam := le_min (div_nonneg (by linarith) hmpos.le) (by norm_num)
    have hl : lam ≤ 1 / 2 := min_le_right _ _
    have hly : lam ≤ y := le_trans (min_le_left _ _) hy0
    have h := pointwise_real Finset.univ Q r (fun i => p i 1) lam hl0 hl hQ1
      (fun i => le_trans (mul_le_mul_of_nonneg_right hly (hp0 i 1)) (hQlo i))
      (fun i => hp0 i 1) (hpr hj2) hr1
    rw [hA 1 le_rfl hm] at h
    rw [gFun_eq m k hm hk1 (A 1)]
    have hA0 : 0 ≤ A 1 := by
      rw [← hA 1 le_rfl hm]; exact Finset.prod_nonneg fun i _ => by linarith [hp1 i 1]
    have hD : 0 < 1 - lam * (1 - A 1) := by
      have : lam * (1 - A 1) ≤ 1 / 2 * 1 :=
        mul_le_mul hl (by linarith) (by linarith) (by norm_num)
      linarith
    have hG : 0 ≤ 1 / (1 - lam * (1 - A 1)) := by positivity
    calc (1 - ∏ i, (1 - r i)) * ((∏ l ∈ Finset.Ico 1 k, A l) ^ ((1 : ℝ) / m) *
          (1 / (1 - lam * (1 - A 1)))) * A k ^ s
        = ((∏ l ∈ Finset.Ico 1 k, A l) ^ ((1 : ℝ) / m) * A k ^ s) *
            ((1 - ∏ i, (1 - r i)) / (1 - lam * (1 - A 1))) := by ring
      _ ≤ (∏ i, (1 - Q i)) * ((1 - ∏ i, (1 - r i)) / (1 - lam * (1 - A 1))) :=
          mul_le_mul_of_nonneg_right hS (div_nonneg hR0 hD.le)
      _ ≤ _ := h

/-- `∫_{[y0, y0+h)} C A^{y - y0} dy = C (1 - A^h)/(-log A)` against `unif01`. -/
lemma piece_integral (C A y0 h : ℝ) (hC : 0 ≤ C) (hA0 : 0 < A) (hA1 : A < 1) (hy0 : 0 ≤ y0)
    (hh : 0 ≤ h) (hyh : y0 + h ≤ 1) :
    ∫⁻ y in Set.Ico y0 (y0 + h), ENNReal.ofReal (C * A ^ (y - y0)) ∂unif01 =
      ENNReal.ofReal (C * ((1 - A ^ h) / (-Real.log A))) := by
  have hsub : Set.Ico y0 (y0 + h) ⊆ Set.Icc 0 1 := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hres : unif01.restrict (Set.Ico y0 (y0 + h)) = volume.restrict (Set.Ico y0 (y0 + h)) := by
    unfold unif01
    rw [Measure.restrict_restrict measurableSet_Ico, Set.inter_eq_left.mpr hsub]
  rw [hres]
  have hcont : Continuous fun y => C * A ^ (y - y0) :=
    continuous_const.mul (continuous_const.rpow (continuous_id.sub continuous_const)
      fun _ => Or.inl hA0.ne')
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
        (fun y => A ^ y), sub_self, add_sub_cancel_left, integral_rpow_const A h hA0 hA1]
  · exact (hcont.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  · exact Filter.Eventually.of_forall fun y => mul_nonneg hC (Real.rpow_nonneg hA0.le _)

end L43

namespace L43
open BlindProphetSec.Blind

lemma T1_bound {ι : Type*} [Fintype ι] (m j : ℕ) (hm : 1 ≤ m) (hjm : j ≤ m + 1)
    (p : ι → ℕ → ℝ) (c : ι → ℝ) (A : ℕ → ℝ) (hp0 : ∀ i l, 0 ≤ p i l) (hp1 : ∀ i l, p i l ≤ 1)
    (hpmono : ∀ i l l', 1 ≤ l → l ≤ l' → l' ≤ m → p i l ≤ p i l')
    (hA : ∀ l, 1 ≤ l → l ≤ m → ∏ i, (1 - p i l) = A l)
    (hc : ∀ i, ∑ l ∈ Finset.Ico 1 j, (1 / (m : ℝ)) * p i l ≤ c i) (hc1 : ∀ i, c i ≤ 1) :
    (1 / (m : ℝ)) * ∑ l ∈ Finset.Ico 1 j, (1 - A l) ≤ 1 - ∏ i, (1 - c i) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hcard : ((Finset.Ico 1 j).card : ℝ) ≤ m := by
    rw [Nat.card_Ico]; exact_mod_cast (by omega : j - 1 ≤ m)
  have hch := cheb_prod Finset.univ (Finset.Ico 1 j) (1 / (m : ℝ)) (by positivity)
    (by rw [div_mul_eq_mul_div, one_mul, div_le_one hmpos]; exact hcard)
    (fun i l => 1 - p i l) (fun i l => by linarith [hp1 i l]) (fun i l => by linarith [hp0 i l])
    (fun i l hl l' hl' hll' => by
      have h1 := Finset.mem_Ico.mp hl; have h2 := Finset.mem_Ico.mp hl'
      linarith [hpmono i l l' h1.1 hll' (by omega)])
  simp only [sub_sub_cancel] at hch
  have e : ∑ l ∈ Finset.Ico 1 j, (1 - ∏ i, (1 - p i l)) = ∑ l ∈ Finset.Ico 1 j, (1 - A l) :=
    Finset.sum_congr rfl fun l hl => by
      have h1 := Finset.mem_Ico.mp hl; rw [hA l h1.1 (by omega)]
  rw [e] at hch
  have hle : ∏ i, (1 - c i) ≤ ∏ i, (1 - 1 / (m : ℝ) * ∑ l ∈ Finset.Ico 1 j, p i l) := by
    refine Finset.prod_le_prod (fun i _ => by linarith [hc1 i]) (fun i _ => ?_)
    have := hc i
    rw [← Finset.mul_sum] at this
    linarith
  linarith

lemma choose_j (m : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    ∃ j, 1 ≤ j ∧ j ≤ m + 1 ∧ (∀ l, 1 ≤ l → l < j → x ≤ a l) ∧ (j ≤ m → a j < x) := by
  classical
  by_cases hex : ∃ k, 1 ≤ k ∧ k ≤ m ∧ a k < x
  · refine ⟨Nat.find hex, (Nat.find_spec hex).1, by have := (Nat.find_spec hex).2.1; omega,
      fun l hl1 hlj => ?_, fun _ => (Nat.find_spec hex).2.2⟩
    have := Nat.find_min hex hlj
    have hlm : l ≤ m := by have := (Nat.find_spec hex).2.1; omega
    push Not at this
    exact this hl1 hlm
  · refine ⟨m + 1, by omega, le_rfl, fun l hl1 hlj => ?_, fun h => by omega⟩
    push Not at hex
    exact hex l hl1 (by omega)

end L43

-- ===== part H =====
open MeasureTheory

namespace L43
open BlindProphetSec.Blind

lemma fj_le (m j : ℕ) (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m + 1) (a : ℕ → ℝ) (Ft : ℝ)
    (hFt0 : 0 ≤ Ft) (hFt1 : Ft ≤ 1) (alt1 : ∀ l, 1 ≤ l → l ≤ m → a l < 1) (hjhi : j ≤ m → a j < Ft) :
    fFun m a j * (1 - Ft) ≤ (1 / (m : ℝ)) * ∑ l ∈ Finset.Ico 1 j, (1 - a l) +
      ∑ k ∈ Finset.Icc j m, (1 - Ft) * (((∏ l ∈ Finset.Ico 1 k, a l) ^ ((1 : ℝ) / m) *
        (if j = 1 then 1 else gFun m (a 1) (k - 1))) *
          ((1 - a k ^ ((1 : ℝ) / m)) / (-Real.log (a k)))) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  unfold fFun
  split_ifs with h1 h2
  · subst h1
    simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, zero_add, if_true, mul_one]
    rw [Finset.sum_mul]
    exact le_of_eq (Finset.sum_congr rfl fun k _ => by ring)
  · rw [add_mul]
    refine add_le_add ?_ ?_
    swap
    · rw [Finset.sum_mul]; exact le_of_eq (Finset.sum_congr rfl fun k _ => by ring)
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Finset.mem_Ico.mp hk
    have hak : a k < 1 := alt1 k hk'.1 (by omega)
    have haj : a j < 1 := alt1 j hj1 h2
    have hjF := hjhi h2
    have hd : 0 < 1 - a j := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hmpos hd)]
    have : (1 - a k) * (1 - Ft) ≤ (1 - a k) * (1 - a j) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    calc (1 - a k) * (1 - Ft) ≤ (1 - a k) * (1 - a j) := this
      _ = 1 / m * (1 - a k) * (m * (1 - a j)) := by field_simp
  · have hj : j = m + 1 := by omega
    subst hj
    have hIcc : Finset.Icc (m + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
    have hIco : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := rfl
    rw [hIcc, Finset.sum_empty, add_zero, hIco]
    have hs : 0 ≤ 1 / (m : ℝ) * ∑ k ∈ Finset.Icc 1 m, (1 - a k) := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk => ?_)
      have hk' := Finset.mem_Icc.mp hk
      linarith [alt1 k hk'.1 hk'.2]
    nlinarith [mul_nonneg hs hFt0]

theorem tail_bound (m : ℕ) (hm : 1 ≤ m) (a : ℕ → ℝ) (ha : AntitoneOn a (Set.Icc 1 m))
    (ham : 0 < a m) (ha1 : a 1 < 1) {n : ℕ} (μ : Fin (n+1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)]
    (hnn : ∀ i, μ i (Set.Iio 0) = 0) (t : ℝ) (ht : 0 < t) :
    ENNReal.ofReal ((Finset.Icc 1 (m + 1)).inf' ⟨1, by simp⟩ (fFun m a) * (1 - Fmax μ t)) ≤
      ∑ i, Measure.pi (nuI μ) (Gev (pieceAlpha m a) (Fmax μ) i ∩ {w | t < (w i).1}) := by
  classical
  set α := pieceAlpha m a with hαdef
  set F := Fmax μ with hFdef
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hα : Measurable α := pieceAlpha_measurable m a
  have hFmono : Monotone F := Fmax_mono μ
  have hF : Measurable F := hFmono.measurable
  have apos : ∀ l, 1 ≤ l → l ≤ m → 0 < a l := fun l h1 h2 =>
    lt_of_lt_of_le ham (ha ⟨h1, h2⟩ ⟨hm, le_rfl⟩ h2)
  have alt1 : ∀ l, 1 ≤ l → l ≤ m → a l < 1 := fun l h1 h2 =>
    lt_of_le_of_lt (a_le_a1 hm ha h1 h2) ha1
  -- level probabilities
  set p : Fin (n+1) → ℕ → ℝ := fun i l => (μ i {v | a l < F v}).toReal with hpdef
  have hp0 : ∀ i l, 0 ≤ p i l := fun i l => ENNReal.toReal_nonneg
  have hp1 : ∀ i l, p i l ≤ 1 := fun i l => toReal_le_one _
  have hA : ∀ l, 1 ≤ l → l ≤ m → ∏ i, (1 - p i l) = a l := fun l h1 h2 =>
    prod_one_sub_level μ hnn (apos l h1 h2).le (alt1 l h1 h2)
  have hpmono : ∀ i l l', 1 ≤ l → l ≤ l' → l' ≤ m → p i l ≤ p i l' := fun i l l' h1 h2 h3 =>
    level_mono F (ha ⟨h1, le_trans h2 h3⟩ ⟨le_trans h1 h2, h3⟩ h2)
  set r : Fin (n+1) → ℝ := fun i => (μ i (Set.Ioi t)).toReal with hrdef
  have hr0 : ∀ i, 0 ≤ r i := fun i => ENNReal.toReal_nonneg
  have hr1 : ∀ i, r i ≤ 1 := fun i => toReal_le_one _
  have hrprod : ∏ i, (1 - r i) = F t := by
    rw [hFdef, Fmax_eq_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hrdef]
    rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
    simp
  have hFt0 : 0 ≤ F t := by rw [← hrprod]; exact Finset.prod_nonneg fun i _ => by linarith [hr1 i]
  have hFt1 : F t ≤ 1 := by
    rw [← hrprod]; exact Finset.prod_le_one (fun i _ => by linarith [hr1 i])
      (fun i _ => by linarith [hr0 i])
  -- the critical level index
  obtain ⟨j, hj1, hjm, hjlo, hjhi⟩ := choose_j m a (F t)
  set x0 : ℝ := ((j : ℝ) - 1) / m with hx0
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hx0' : 0 ≤ x0 := div_nonneg (by linarith) hmpos.le
  have hfl : ∀ q : ℝ × ℝ, 0 ≤ q.2 → q.2 < x0 → fire α F q → t < q.1 := by
    intro q hq0 hq1 hfire
    have hx01 : x0 ≤ 1 := by
      rw [hx0, div_le_one hmpos]; have : (j : ℝ) ≤ m + 1 := by exact_mod_cast hjm
      linarith
    obtain ⟨l, hl1, hlm, h0, h1⟩ := piece_of m hm q.2 hq0 (lt_of_lt_of_le hq1 hx01)
    have hlj : l < j := by
      have : ((l : ℝ) - 1) / m < ((j : ℝ) - 1) / m := lt_of_le_of_lt h0 hq1
      rw [div_lt_div_iff_of_pos_right hmpos] at this
      exact_mod_cast (by linarith : (l : ℝ) < j)
    unfold fire at hfire
    rw [hαdef, pieceAlpha_piece m hm a l hl1 hlm q.2 h0 h1] at hfire
    have := hjlo l hl1 hlj
    by_contra hc; push Not at hc
    have := hFmono hc
    linarith
  have hfr : ∀ v y, t < v → x0 ≤ y → y < 1 → fire α F (v, y) := by
    intro v y hv hy0 hy1
    obtain ⟨k, hk1, hkm, h0, h1⟩ := piece_of m hm y (le_trans hx0' hy0) hy1
    have hjk : j ≤ k := by
      have : ((j : ℝ) - 1) / m < (k : ℝ) / m := lt_of_le_of_lt hy0 h1
      rw [div_lt_div_iff_of_pos_right hmpos] at this
      have : j < k + 1 := by exact_mod_cast (by linarith : (j : ℝ) < k + 1)
      omega
    unfold fire
    simp only
    rw [hαdef, pieceAlpha_piece m hm a k hk1 hkm y h0 h1]
    have h2 : a k ≤ a j := ha ⟨hj1, le_trans hjk hkm⟩ ⟨hk1, hkm⟩ hjk
    have h3 := hjhi (le_trans hjk hkm)
    have h4 := hFmono hv.le
    linarith
  have hsplit := split_ge μ α F hα hF x0 t hfl
  -- T1
  set c : Fin (n+1) → ℝ := fun i =>
    (nuI μ i {q | 0 ≤ q.2 ∧ q.2 < x0 ∧ fire α F q}).toReal with hcdef
  have hT1 : ENNReal.ofReal ((1 / (m : ℝ)) * ∑ l ∈ Finset.Ico 1 j, (1 - a l)) ≤
      Measure.pi (nuI μ) (Dset (n := n) α F x0) := by
    have hD := D_toReal μ α F hα hF x0
    have hb := T1_bound m j hm hjm p c a hp0 hp1 hpmono hA
      (fun i => Cr_lower (a := a) (μ i) F hF hm j hj1 hjm) (fun i => toReal_le_one' _)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Measure.pi (nuI μ)) (Dset (n := n) α F x0)), hD]
    exact ENNReal.ofReal_le_ofReal hb
  -- T2
  have hfm := measurableSet_fire hα hF
  set Qr : Fin (n+1) → ℝ → ℝ := fun i y =>
    (nuI μ i {q | q.2 ≤ y ∧ fire α F q}).toReal with hQrdef
  set Φ : Fin (n+1) → ℝ → ENNReal := fun i y =>
    ∏ k ∈ Finset.univ.erase i, nuI μ k {q | ¬ (q.2 ≤ y ∧ fire α F q)} with hΦdef
  have hΦm : ∀ i, Measurable (Φ i) := by
    intro i
    refine Antitone.measurable fun y y' hyy' => ?_
    refine Finset.prod_le_prod' fun k _ => measure_mono ?_
    intro q hq hq'
    exact hq ⟨le_trans hq'.1 hyy', hq'.2⟩
  have hΦeq : ∀ i y, Φ i y = ENNReal.ofReal (∏ k ∈ Finset.univ.erase i, (1 - Qr k y)) := by
    intro i y
    rw [ENNReal.ofReal_prod_of_nonneg (fun k _ => by simp only [hQrdef]; linarith [toReal_le_one' (ρ := nuI μ k) {q : ℝ × ℝ | q.2 ≤ y ∧ fire α F q}])]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hms : MeasurableSet {q : ℝ × ℝ | q.2 ≤ y ∧ fire α F q} :=
      (measurableSet_le measurable_snd measurable_const).inter hfm
    have : {q : ℝ × ℝ | ¬ (q.2 ≤ y ∧ fire α F q)} = {q : ℝ × ℝ | q.2 ≤ y ∧ fire α F q}ᶜ := rfl
    rw [this, prob_compl_eq_one_sub hms, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_one, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hterm2 : ∑ i, μ i (Set.Ioi t) * ∫⁻ y in Set.Ico x0 1, Φ i y ∂unif01 ≤
      ∑ i, Measure.pi (nuI μ) (Gev α F i ∩ {w | x0 ≤ (w i).2 ∧ t < (w i).1}) :=
    Finset.sum_le_sum fun i _ => term2_ge μ α F hα hF i x0 t hfr
  have hint : ∑ i, μ i (Set.Ioi t) * ∫⁻ y in Set.Ico x0 1, Φ i y ∂unif01 =
      ∫⁻ y in Set.Ico x0 1, ∑ i, μ i (Set.Ioi t) * Φ i y ∂unif01 := by
    rw [lintegral_finsetSum _ fun i _ => (hΦm i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => (lintegral_const_mul _ (hΦm i)).symm
  set Ck : ℕ → ℝ := fun k => (∏ l ∈ Finset.Ico 1 k, a l) ^ ((1 : ℝ) / m) *
    (if j = 1 then 1 else gFun m (a 1) (k - 1)) with hCk
  have hCk0 : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ Ck k := by
    intro k hk1 hkm
    simp only [hCk]
    refine mul_nonneg (Real.rpow_nonneg (Finset.prod_nonneg fun l hl => ?_) _) ?_
    · have hl' := Finset.mem_Ico.mp hl
      exact (apos l hl'.1 (by omega)).le
    · split_ifs
      · norm_num
      · rw [gFun_eq m k hm hk1]
        have ha10 : 0 < a 1 := apos 1 le_rfl hm
        have : min (((k : ℝ) - 1) / m) (1 / 2) * (1 - a 1) ≤ 1 / 2 * 1 :=
          mul_le_mul (min_le_right _ _) (by linarith) (by linarith)
            (by norm_num)
        have : 0 < 1 - min (((k : ℝ) - 1) / m) (1 / 2) * (1 - a 1) := by linarith
        positivity
  have hpr : 2 ≤ j → ∀ i, p i 1 ≤ r i := by
    intro hj2 i
    have hF1 : F t ≤ a 1 := hjlo 1 le_rfl (by omega)
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun v hv => ?_)
    simp only [Set.mem_ofPred_eq] at hv
    show t < v
    by_contra hc; push Not at hc
    have := hFmono hc
    linarith
  -- pointwise bound on each piece
  have hpw : ∀ k ∈ Finset.Icc j m, ∀ y ∈ Set.Ico (((k : ℝ) - 1) / m) (((k : ℝ) - 1) / m + 1 / m),
      ENNReal.ofReal ((1 - F t) * Ck k * a k ^ (y - ((k : ℝ) - 1) / m)) ≤
        ∑ i, μ i (Set.Ioi t) * Φ i y := by
    intro k hk y hy
    have hk' := Finset.mem_Icc.mp hk
    have hk1 : 1 ≤ k := le_trans hj1 hk'.1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hk'.2
    have hy0 := hy.1
    have hy1 : y < (k : ℝ) / m := by
      have := hy.2; have e : ((k : ℝ) - 1) / m + 1 / m = k / m := by ring
      linarith
    have hy0' : 0 ≤ y := le_trans (div_nonneg (by linarith) hmpos.le) hy0
    have hy1' : y ≤ 1 := le_trans hy1.le (by rw [div_le_one hmpos]; exact hkm')
    have hb := pointwise_full m k j hm hj1 hk'.1 hk'.2 a p (fun i => Qr i y) r y hy0 hy1
      hp0 hp1 hA ha1
      (fun i => Qr_upper (a := a) (μ i) F hF hm k hk1 hk'.2 y hy0 hy1)
      (fun i => Qr_lower (a := a) (μ i) F hF hm ha (apos 1 le_rfl hm).le y hy0' hy1')
      hr0 hr1 hpr
    rw [hrprod] at hb
    have e : ∑ i, μ i (Set.Ioi t) * Φ i y =
        ENNReal.ofReal (∑ i, r i * ∏ i' ∈ Finset.univ.erase i, (1 - Qr i' y)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hr0 i)
        (Finset.prod_nonneg fun k _ => by
          simp only [hQrdef]
          linarith [toReal_le_one' (ρ := nuI μ k) {q : ℝ × ℝ | q.2 ≤ y ∧ fire α F q}]))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_mul (hr0 i), hΦeq i y]
      simp only [hrdef]
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [e]
    exact ENNReal.ofReal_le_ofReal (by simpa [hCk, mul_assoc] using hb)
  -- integrate over the pieces
  set Y : ℕ → ℝ := fun k => (1 - a k ^ ((1 : ℝ) / m)) / (-Real.log (a k)) with hY
  have hY0 : ∀ k, 1 ≤ k → k ≤ m → 0 ≤ Y k := by
    intro k h1 h2
    have h0 := apos k h1 h2; have h1' := alt1 k h1 h2
    simp only [hY]
    refine div_nonneg ?_ (by linarith [Real.log_neg h0 h1'])
    have : a k ^ ((1 : ℝ) / m) ≤ 1 := Real.rpow_le_one h0.le h1'.le (by positivity)
    linarith
  have hpieces : ∑ k ∈ Finset.Icc j m, ENNReal.ofReal ((1 - F t) * Ck k * Y k) ≤
      ∫⁻ y in Set.Ico x0 1, ∑ i, μ i (Set.Ioi t) * Φ i y ∂unif01 := by
    set piece : ℕ → Set ℝ := fun k => Set.Ico (((k : ℝ) - 1) / m) (((k : ℝ) - 1) / m + 1 / m)
      with hpiece
    have hsub : (⋃ k ∈ Finset.Icc j m, piece k) ⊆ Set.Ico x0 1 := by
      intro y hy
      simp only [Set.mem_iUnion, hpiece, Set.mem_Ico] at hy
      obtain ⟨k, hk, hy0, hy1⟩ := hy
      have hk' := Finset.mem_Icc.mp hk
      have hjk : (j : ℝ) ≤ k := by exact_mod_cast hk'.1
      have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hk'.2
      refine ⟨le_trans ?_ hy0, lt_of_lt_of_le hy1 ?_⟩
      · rw [hx0, div_le_div_iff_of_pos_right hmpos]; linarith
      · rw [← add_div, div_le_one hmpos]; linarith
    have hdisj : (↑(Finset.Icc j m) : Set ℕ).PairwiseDisjoint piece := by
      intro l _ l' _ hll'
      rw [Function.onFun, Set.disjoint_left]
      intro z hz hz'
      simp only [hpiece, Set.mem_Ico] at hz hz'
      rw [← add_div, div_le_iff₀ hmpos, lt_div_iff₀ hmpos] at hz hz'
      have h1' : l < l' + 1 := by exact_mod_cast (by linarith : (l : ℝ) < l' + 1)
      have h2' : l' < l + 1 := by exact_mod_cast (by linarith : (l' : ℝ) < l + 1)
      omega
    refine le_trans ?_ (lintegral_mono_set hsub)
    rw [lintegral_biUnion_finset hdisj (fun k _ => measurableSet_Ico)]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Finset.mem_Icc.mp hk
    have hk1 : 1 ≤ k := le_trans hj1 hk'.1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hk'.2
    rw [hY]
    simp only
    rw [← piece_integral ((1 - F t) * Ck k) (a k) (((k : ℝ) - 1) / m) (1 / m)
      (mul_nonneg (by linarith) (hCk0 k hk1 hk'.2)) (apos k hk1 hk'.2) (alt1 k hk1 hk'.2)
      (div_nonneg (by linarith) hmpos.le) (by positivity)
      (by rw [← add_div, div_le_one hmpos]; linarith)]
    exact setLIntegral_mono' measurableSet_Ico (hpw k hk)
  have hT2nn : ∀ k ∈ Finset.Icc j m, 0 ≤ (1 - F t) * Ck k * Y k := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact mul_nonneg (mul_nonneg (by linarith) (hCk0 k (le_trans hj1 hk'.1) hk'.2))
      (hY0 k (le_trans hj1 hk'.1) hk'.2)
  have hT2 : ENNReal.ofReal (∑ k ∈ Finset.Icc j m, (1 - F t) * Ck k * Y k) ≤
      ∑ i, Measure.pi (nuI μ) (Gev α F i ∩ {w | x0 ≤ (w i).2 ∧ t < (w i).1}) := by
    rw [ENNReal.ofReal_sum_of_nonneg hT2nn]
    exact le_trans hpieces (hint ▸ hterm2)
  have hT1nn : 0 ≤ (1 / (m : ℝ)) * ∑ l ∈ Finset.Ico 1 j, (1 - a l) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun l hl => ?_)
    have hl' := Finset.mem_Ico.mp hl
    linarith [alt1 l hl'.1 (by omega)]
  have hreal : (Finset.Icc 1 (m + 1)).inf' ⟨1, by simp⟩ (fFun m a) * (1 - F t) ≤
      (1 / (m : ℝ)) * ∑ l ∈ Finset.Ico 1 j, (1 - a l) +
        ∑ k ∈ Finset.Icc j m, (1 - F t) * Ck k * Y k := by
    have hc : (Finset.Icc 1 (m + 1)).inf' ⟨1, by simp⟩ (fFun m a) ≤ fFun m a j :=
      Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hj1, hjm⟩)
    refine le_trans (mul_le_mul_of_nonneg_right hc (by linarith)) ?_
    refine le_trans (fj_le m j hm hj1 hjm a (F t) hFt0 hFt1 alt1 hjhi) (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hCk, hY]; ring
  calc ENNReal.ofReal ((Finset.Icc 1 (m + 1)).inf' ⟨1, by simp⟩ (fFun m a) * (1 - F t))
      ≤ ENNReal.ofReal ((1 / (m : ℝ)) * ∑ l ∈ Finset.Ico 1 j, (1 - a l) +
          ∑ k ∈ Finset.Icc j m, (1 - F t) * Ck k * Y k) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ((1 / (m : ℝ)) * ∑ l ∈ Finset.Ico 1 j, (1 - a l)) +
          ENNReal.ofReal (∑ k ∈ Finset.Icc j m, (1 - F t) * Ck k * Y k) :=
        ENNReal.ofReal_add hT1nn (Finset.sum_nonneg hT2nn)
    _ ≤ _ := le_trans (add_le_add hT1 hT2) hsplit

end L43

-- ===== part I =====
open MeasureTheory

namespace L43
open BlindProphetSec.Blind

lemma Emax_layer {n : ℕ} (μ : Fin (n+1) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    Emax μ = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (1 - Fmax μ t) := by
  unfold Emax
  have hmeas : Measurable fun v : Fin (n+1) → ℝ => ⨆ i, v i :=
    Measurable.iSup fun i => measurable_pi_apply i
  have e1 : (fun v : Fin (n+1) → ℝ => ENNReal.ofReal (⨆ i, v i)) =
      fun v => ENNReal.ofReal (max (⨆ i, v i) 0) := by
    funext v; rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left (by positivity)]
  have key := lintegral_eq_lintegral_meas_lt (f := fun v : Fin (n+1) → ℝ => max (⨆ i, v i) 0)
    (Measure.pi μ) (Filter.Eventually.of_forall fun v => le_max_right _ _)
    (hmeas.max measurable_const).aemeasurable
  rw [e1, key]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hset : {v : Fin (n+1) → ℝ | t < max (⨆ i, v i) 0} = (Set.univ.pi fun _ => Set.Iic t)ᶜ := by
    ext v
    simp only [Set.mem_ofPred_eq, lt_max_iff, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ,
      Set.mem_Iic, true_implies, not_forall, not_le]
    constructor
    · rintro (h | h)
      · exact (lt_ciSup_iff (Set.finite_range _).bddAbove).mp h
      · exact absurd h (not_lt.mpr (le_of_lt ht))
    · rintro ⟨i, hi⟩
      left
      exact lt_of_lt_of_le hi (le_ciSup (Set.finite_range _).bddAbove i)
  rw [hset, prob_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => measurableSet_Iic)]
  have hF : Fmax μ t = ((Measure.pi μ) (Set.univ.pi fun _ => Set.Iic t)).toReal := by
    have hs : {v : Fin (n+1) → ℝ | ∀ i, v i ≤ t} = Set.univ.pi fun _ => Set.Iic t := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic, true_implies]
    unfold Fmax; rw [hs]
  rw [hF, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma arr_layer (α F : ℝ → ℝ) (hα : Measurable α) (hF : Measurable F) {n : ℕ}
    (μ : Fin (n+1) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    ∫⁻ t in Set.Ioi 0, ∑ i, Measure.pi (nuI μ) (Gev α F i ∩ {w | t < (w i).1}) ≤
      ∫⁻ w, ENNReal.ofReal (arrR α F w) ∂(Measure.pi (nuI μ)) := by
  have hm := measurable_arrR hα hF (n := n + 1)
  have hnn : ∀ w : Fin (n+1) → ℝ × ℝ, 0 ≤ arrR α F w := fun w =>
    Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun w _ => le_max_right _ _) w
  have key := lintegral_eq_lintegral_meas_lt (f := arrR α F (n := n + 1))
    (Measure.pi (nuI μ)) (Filter.Eventually.of_forall hnn) hm.aemeasurable
  rw [key]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have hdisj : (↑(Finset.univ : Finset (Fin (n+1))) : Set (Fin (n+1))).PairwiseDisjoint
      fun i => Gev α F i ∩ {w : Fin (n+1) → ℝ × ℝ | t < (w i).1} := by
    intro i _ k _ hik
    rw [Function.onFun, Set.disjoint_left]
    rintro w ⟨hi, _⟩ ⟨hk, _⟩
    exact Gev_disj hik w hi hk
  have hmeas : ∀ i, MeasurableSet (Gev α F i ∩ {w : Fin (n+1) → ℝ × ℝ | t < (w i).1}) :=
    fun i => (measurableSet_Gev hα hF i).inter
      (measurableSet_lt measurable_const ((measurable_pi_apply i).fst))
  rw [← measure_biUnion_finset hdisj (fun i _ => hmeas i)]
  refine measure_mono ?_
  intro w hw
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq] at hw
  obtain ⟨i, _, hi, hti⟩ := hw
  show t < arrR α F w
  rw [arrR_of_mem hi]
  exact lt_of_lt_of_le hti (le_max_left _ _)

theorem lemma_4_3_proof (m : ℕ) (hm : 1 ≤ m) (a : ℕ → ℝ) (ha_anti : AntitoneOn a (Set.Icc 1 m))
    (ham : 0 < a m) (ha1 : a 1 < 1)
    {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)]
    (hnn : ∀ i, μ i (Set.Iio 0) = 0) :
    ENNReal.ofReal ((Finset.Icc 1 (m + 1)).inf' ⟨1, by simp⟩ (fFun m a)) * Emax μ ≤
      blindValue (pieceAlpha m a) μ := by
  cases n with
  | zero =>
    have : Emax μ = 0 := by
      unfold Emax
      simp
    rw [this, mul_zero]; exact bot_le
  | succ n =>
    set c := (Finset.Icc 1 (m + 1)).inf' ⟨1, by simp⟩ (fFun m a) with hc
    have hα : Measurable (pieceAlpha m a) := pieceAlpha_measurable m a
    have hF : Measurable (Fmax μ) := (Fmax_mono μ).measurable
    refine le_trans ?_ (arr_le_blindValue (pieceAlpha m a) hα μ)
    refine le_trans ?_ (arr_layer (pieceAlpha m a) (Fmax μ) hα hF μ)
    rw [Emax_layer, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    by_cases hc0 : c ≤ 0
    · rw [ENNReal.ofReal_of_nonpos hc0, zero_mul]; exact bot_le
    push Not at hc0
    rw [← ENNReal.ofReal_mul hc0.le]
    exact tail_bound m hm a ha_anti ham ha1 μ hnn t ht

end L43


open MeasureTheory BlindProphetSec.Blind in
theorem solution (m : ℕ) (hm : 1 ≤ m) (a : ℕ → ℝ) (ha_anti : AntitoneOn a (Set.Icc 1 m))
    (ham : 0 < a m) (ha1 : a 1 < 1)
    {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)]
    (hnn : ∀ i, μ i (Set.Iio 0) = 0) :
    ENNReal.ofReal ((Finset.Icc 1 (m + 1)).inf' ⟨1, by simp⟩ (fFun m a)) * Emax μ ≤
      blindValue (pieceAlpha m a) μ :=
  L43.lemma_4_3_proof m hm a ha_anti ham ha1 μ hnn
