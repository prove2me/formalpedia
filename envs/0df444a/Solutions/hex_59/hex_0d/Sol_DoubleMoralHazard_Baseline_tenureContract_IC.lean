-- Prove2me | solution 1 for DoubleMoralHazard.Baseline.tenureContract_IC
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:05:44.097689+00:00
-- url     : https://prove2.me/submissions/377887cc-e955-4471-853f-961b624e378d

import Mathlib
import Definitions.hex_7d.hex_59.Def_DoubleMoralHazard_Baseline_Params
import Definitions.hex_69.hex_60.Def_DoubleMoralHazard_Baseline_Arrivals
import Definitions.hex_c8.hex_25.Def_DoubleMoralHazard_Baseline_Contracts
import Definitions.hex_ba.hex_85.Def_DoubleMoralHazard_Baseline_TenureContracts
import Definitions.hex_a8.hex_4e.Def_DoubleMoralHazard_Baseline_HJB

-- ===== Solutions/DMH/LawCons.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Prepend a coordinate. -/
def consΩ (y : ℝ × Bool) (ω : Omega) : Omega := fun k => Nat.casesOn k y ω

lemma measurable_consΩ : Measurable (fun q : (ℝ × Bool) × Omega => consΩ q.1 q.2) := by
  rw [measurable_pi_iff]
  intro k
  cases k with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

noncomputable def stepLaw (P : Params) : Measure (ℝ × Bool) := (expMeasure 1).prod (markLaw P)

instance (P : Params) : IsProbabilityMeasure (markLaw P) := by
  unfold markLaw; infer_instance

instance (P : Params) : IsProbabilityMeasure (stepLaw P) := by
  unfold stepLaw; infer_instance

instance (P : Params) : IsProbabilityMeasure (law P) := by
  unfold law; infer_instance

lemma law_map_cons (P : Params) :
    ((stepLaw P).prod (law P)).map (fun q => consΩ q.1 q.2) = law P := by
  rw [show law P = Measure.infinitePi (fun _ => stepLaw P) from rfl]
  apply Measure.eq_infinitePi
  intro s t ht
  classical
  rw [Measure.map_apply measurable_consΩ (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  have hpre : (fun q : (ℝ × Bool) × Omega => consΩ q.1 q.2) ⁻¹' (Set.pi (↑s) t) =
      (if 0 ∈ s then t 0 else Set.univ) ×ˢ
        Set.pi (↑(s.preimage Nat.succ (Nat.succ_injective.injOn))) (fun k => t (k + 1)) := by
    ext ⟨y, ω⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun k hk => h (k+1) hk⟩
      split_ifs with h0
      · exact h 0 h0
      · trivial
    · rintro ⟨h0, h1⟩ i hi
      cases i with
      | zero => simp only [hi, if_true] at h0; exact h0
      | succ k => exact h1 k hi
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht (i+1))]
  -- split the product over s
  have hs : ∏ i ∈ s, stepLaw P (t i) =
      (if 0 ∈ s then stepLaw P (t 0) else 1) *
        ∏ k ∈ s.preimage Nat.succ (Nat.succ_injective.injOn), stepLaw P (t (k + 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun i => i = 0)]
    congr 1
    · split_ifs with h0
      · rw [Finset.filter_eq' s 0, if_pos h0, Finset.prod_singleton]
      · rw [Finset.filter_eq' s 0, if_neg h0, Finset.prod_empty]
    · rw [show (∏ k ∈ s.preimage Nat.succ (Nat.succ_injective.injOn), stepLaw P (t (k + 1))) =
          ∏ k ∈ s.preimage Nat.succ (Nat.succ_injective.injOn), (fun i => stepLaw P (t i)) (Nat.succ k)
          from rfl]
      rw [Finset.prod_preimage' Nat.succ s _ (fun i => stepLaw P (t i))]
      apply Finset.prod_congr
      · ext i
        simp only [Finset.mem_filter, Set.mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h2
          exact ⟨h1, ⟨k, rfl⟩⟩
        · rintro ⟨h1, ⟨k, rfl⟩⟩
          exact ⟨h1, Nat.succ_ne_zero k⟩
      · intro i _; rfl
  rw [hs]
  congr 1
  split_ifs <;> simp

lemma lintegral_law_cons (P : Params) {f : Omega → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(law P) = ∫⁻ y, ∫⁻ ω, f (consΩ y ω) ∂(law P) ∂(stepLaw P) := by
  conv_lhs => rw [← law_map_cons P]
  rw [lintegral_map hf measurable_consΩ]
  exact lintegral_prod _ (hf.comp measurable_consΩ).aemeasurable

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Sbar.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory
open scoped ENNReal

lemma nextArrival_true (P : Params) (a ε : ℝ) :
    nextArrival P (fun _ => true) a ε = ENNReal.ofReal (a + max ε 0 / P.mu) := by
  have hmu := P.mu_pos
  unfold nextArrival
  simp only [if_true, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  apply le_antisymm
  · refine iInf₂_le (a + max ε 0 / P.mu) ⟨?_, ?_⟩
    · have : 0 ≤ max ε 0 / P.mu := div_nonneg (le_max_right _ _) hmu.le
      linarith
    · rw [add_sub_cancel_left, mul_div_cancel₀ _ hmu.ne']
      exact le_max_left _ _
  · refine le_iInf₂ (fun t ht => ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨h1, h2⟩ := ht
    rcases le_total ε 0 with h | h
    · rw [max_eq_right h, zero_div, add_zero]; exact h1
    · rw [max_eq_left h]
      have : ε / P.mu ≤ t - a := by rw [div_le_iff₀ hmu]; linarith
      linarith

/-- Arrival time of the `k`-th customer under full effort. -/
noncomputable def sT (P : Params) (ω : Omega) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, max (ω j).1 0 / P.mu

lemma sT_nonneg (P : Params) (ω : Omega) (k : ℕ) : 0 ≤ sT P ω k :=
  Finset.sum_nonneg (fun _ _ => div_nonneg (le_max_right _ _) P.mu_pos.le)

lemma sT_succ (P : Params) (ω : Omega) (k : ℕ) :
    sT P ω (k + 1) = sT P ω k + max (ω k).1 0 / P.mu := by
  unfold sT; rw [Finset.sum_range_succ]

lemma sT_mono (P : Params) (ω : Omega) : Monotone (sT P ω) := by
  apply monotone_nat_of_le_succ
  intro k; rw [sT_succ]
  have : 0 ≤ max (ω k).1 0 / P.mu := div_nonneg (le_max_right _ _) P.mu_pos.le
  linarith

lemma sT_cons (P : Params) (y : ℝ × Bool) (ω : Omega) (k : ℕ) :
    sT P (consΩ y ω) (k + 1) = max y.1 0 / P.mu + sT P ω k := by
  unfold sT; rw [Finset.sum_range_succ']; rw [add_comm]; rfl

/-- The agent's history under `sbar`. -/
noncomputable def hist (P : Params) (ω : Omega) (k : ℕ) : AgentHistory :=
  (List.range k).map (fun j => (sT P ω (j + 1), (ω j).2, true))

lemma run_sbar (P : Params) (ω : Omega) (k : ℕ) :
    run P sbar ω k = (hist P ω k, ENNReal.ofReal (sT P ω k)) := by
  induction k with
  | zero => simp [run, hist, sT]
  | succ k ih =>
    rw [run, ih]
    simp only [ENNReal.ofReal_ne_top, if_false]
    rw [ENNReal.toReal_ofReal (sT_nonneg P ω k)]
    have hn : nextArrival P (sbar.effort (hist P ω k)) (sT P ω k) (ω k).1 =
        ENNReal.ofReal (sT P ω (k + 1)) := by
      rw [sT_succ]; exact nextArrival_true P _ _
    rw [hn]
    simp only [ENNReal.ofReal_ne_top, if_false, ENNReal.toReal_ofReal (sT_nonneg P ω (k + 1))]
    congr 1
    simp only [hist, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    congr 2
    cases (ω k).2 <;> rfl

/-- Public history under `sbar`. -/
noncomputable def pub (P : Params) (ω : Omega) (k : ℕ) : PubHistory :=
  (List.range k).map (fun j => (sT P ω (j + 1), (ω j).2))

lemma publicPart_hist (P : Params) (ω : Omega) (k : ℕ) :
    publicPart (hist P ω k) = pub P ω k := by
  unfold publicPart hist pub
  rw [List.filter_map]
  simp only [Function.comp_def, Bool.or_true, List.filter_true, List.map_map]

lemma pub_succ (P : Params) (ω : Omega) (k : ℕ) :
    pub P ω (k + 1) = pub P ω k ++ [(sT P ω (k + 1), (ω k).2)] := by
  simp [pub, List.range_succ]

lemma pub_cons (P : Params) (y : ℝ × Bool) (ω : Omega) (k : ℕ) :
    pub P (consΩ y ω) (k + 1) = (max y.1 0 / P.mu, y.2) ::
      (pub P ω k).map (fun e => (max y.1 0 / P.mu + e.1, e.2)) := by
  simp only [pub, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [sT, consΩ]
  · apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    rw [sT_cons]; rfl

lemma arrival_sbar (P : Params) (ω : Omega) (k : ℕ) :
    arrival P sbar ω k = some (sT P ω (k + 1), (ω k).2, true) := by
  unfold arrival
  rw [run_sbar]
  simp [hist]

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Tenure.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- One update of the tenure state. -/
noncomputable def tStep (P : Params) (wbar ju jo : ℝ) (st : ℝ × ℝ × ℝ) (e : ℝ × Bool) :
    ℝ × ℝ × ℝ :=
  let Wm := flow P wbar st.1 st.2.1 e.1
  let j := if e.2 then ju else jo
  (min (Wm + j) wbar, e.1, st.2.2 + max (Wm + j - wbar) 0)

lemma tenureState_eq_foldl (P : Params) (wbar ju jo w : ℝ) (h : PubHistory) :
    tenureState P wbar ju jo w h = h.foldl (tStep P wbar ju jo) (w, 0, 0) := rfl

lemma flow_shift (P : Params) (wbar W s t Δ : ℝ) :
    flow P wbar W (Δ + s) (Δ + t) = flow P wbar W s t := by
  unfold flow; congr 3; ring

lemma foldl_shift (P : Params) (wbar ju jo Δ : ℝ) (h : PubHistory) :
    ∀ (W s c c' : ℝ),
    (h.map (fun e => (Δ + e.1, e.2))).foldl (tStep P wbar ju jo) (W, Δ + s, c) =
      ((h.foldl (tStep P wbar ju jo) (W, s, c')).1,
       Δ + (h.foldl (tStep P wbar ju jo) (W, s, c')).2.1,
       c - c' + (h.foldl (tStep P wbar ju jo) (W, s, c')).2.2) := by
  induction h with
  | nil => intro W s c c'; simp
  | cons e h ih =>
    intro W s c c'
    simp only [List.map_cons, List.foldl_cons]
    have hstep : tStep P wbar ju jo (W, Δ + s, c) (Δ + e.1, e.2) =
        ((tStep P wbar ju jo (W, s, c') e).1, Δ + (tStep P wbar ju jo (W, s, c') e).2.1,
          c - c' + (tStep P wbar ju jo (W, s, c') e).2.2) := by
      simp only [tStep, flow_shift]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      ring
    rw [hstep]
    set st := tStep P wbar ju jo (W, s, c') e
    have := ih st.1 st.2.1 (c - c' + st.2.2) st.2.2
    rw [this]
    simp only [add_sub_cancel_right, Prod.mk.eta]

/-- The tenure state after the `k`-th arrival under `sbar`. -/
noncomputable def tS (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (k : ℕ) : ℝ × ℝ × ℝ :=
  tenureState P wbar ju jo w (pub P ω k)

lemma tS_succ (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (k : ℕ) :
    tS P wbar ju jo w ω (k + 1) =
      tStep P wbar ju jo (tS P wbar ju jo w ω k) (sT P ω (k + 1), (ω k).2) := by
  simp only [tS, tenureState_eq_foldl, pub_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

lemma tS_time (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (k : ℕ) :
    (tS P wbar ju jo w ω k).2.1 = sT P ω k := by
  cases k with
  | zero => simp [tS, pub, tenureState, sT]
  | succ k => rw [tS_succ]; rfl

/-- Offset of the first arrival. -/
noncomputable def dT (P : Params) (y : ℝ × Bool) : ℝ := max y.1 0 / P.mu

lemma dT_nonneg (P : Params) (y : ℝ × Bool) : 0 ≤ dT P y :=
  div_nonneg (le_max_right _ _) P.mu_pos.le

/-- The tenure state right after the first arrival. -/
noncomputable def st1 (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) : ℝ × ℝ × ℝ :=
  tStep P wbar ju jo (w, 0, 0) (dT P y, y.2)

lemma tS_cons (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) (k : ℕ) :
    tS P wbar ju jo w (consΩ y ω) (k + 1) =
      ((tS P wbar ju jo (st1 P wbar ju jo w y).1 ω k).1,
       dT P y + (tS P wbar ju jo (st1 P wbar ju jo w y).1 ω k).2.1,
       (st1 P wbar ju jo w y).2.2 + (tS P wbar ju jo (st1 P wbar ju jo w y).1 ω k).2.2) := by
  simp only [tS, tenureState_eq_foldl, pub_cons, List.foldl_cons]
  have h1 : tStep P wbar ju jo (w, 0, 0) (max y.1 0 / P.mu, y.2) =
      ((st1 P wbar ju jo w y).1, dT P y + 0, (st1 P wbar ju jo w y).2.2) := by
    simp only [st1, dT, add_zero]; rfl
  rw [h1]
  rw [show (fun e : ℝ × Bool => (max y.1 0 / P.mu + e.1, e.2)) =
      (fun e : ℝ × Bool => (dT P y + e.1, e.2)) from rfl]
  rw [foldl_shift P wbar ju jo (dT P y) _ _ 0 _ 0]
  simp

lemma iInf_nat_split {α : Type*} [CompleteLattice α] (f : ℕ → α) :
    ⨅ k, f k = f 0 ⊓ ⨅ k, f (k + 1) := by
  apply le_antisymm
  · exact le_inf (iInf_le f 0) (le_iInf fun k => iInf_le f (k + 1))
  · refine le_iInf fun k => ?_
    cases k with
    | zero => exact inf_le_left
    | succ k => exact inf_le_right.trans (iInf_le _ k)

lemma hitZero_shift (P : Params) (wbar W Δ s : ℝ) (hΔ : 0 ≤ Δ) (hs : 0 ≤ s) :
    hitZero P wbar W (Δ + s) = ENNReal.ofReal Δ + hitZero P wbar W s := by
  unfold hitZero
  split_ifs with h1 h2
  · exact ENNReal.ofReal_add hΔ hs
  · simp
  · push Not at h1 h2
    have hx : 0 ≤ Real.log (wbar / (wbar - W)) / P.r := by
      apply div_nonneg _ P.r_pos.le
      apply Real.log_nonneg
      rw [le_div_iff₀ (by linarith)]; linarith
    rw [add_assoc, ENNReal.ofReal_add hΔ (by linarith)]

/-- Termination offset from state `W` (relative time). -/
noncomputable def theta (P : Params) (wbar W : ℝ) : ℝ≥0∞ := hitZero P wbar W 0

noncomputable def stopK (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (k : ℕ) : ℝ≥0∞ :=
  hitZero P wbar (tS P wbar ju jo w ω k).1 (tS P wbar ju jo w ω k).2.1

lemma termTime_sbar (P : Params) (wbar ju jo w : ℝ) (ω : Omega) :
    termTime P (tenureContract P wbar ju jo w) sbar ω =
      ⨅ (k : ℕ) (_ : stopK P wbar ju jo w ω k < ENNReal.ofReal (sT P ω (k + 1))),
        max (ENNReal.ofReal (sT P ω k)) (stopK P wbar ju jo w ω k) := by
  unfold termTime
  simp only [run_sbar, publicPart_hist]
  rfl

lemma stopK_cons (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) (k : ℕ) :
    stopK P wbar ju jo w (consΩ y ω) (k + 1) =
      ENNReal.ofReal (dT P y) + stopK P wbar ju jo (st1 P wbar ju jo w y).1 ω k := by
  unfold stopK
  rw [tS_cons]
  exact hitZero_shift P wbar _ _ _ (dT_nonneg P y) (by rw [tS_time]; exact sT_nonneg P ω k)

lemma stopK_zero (P : Params) (wbar ju jo w : ℝ) (ω : Omega) :
    stopK P wbar ju jo w ω 0 = theta P wbar w := by
  simp [stopK, tS, pub, tenureState, theta]

lemma sT_cons' (P : Params) (y : ℝ × Bool) (ω : Omega) (k : ℕ) :
    sT P (consΩ y ω) (k + 1) = dT P y + sT P ω k := sT_cons P y ω k

/-- First-arrival recursion for the termination time of a tenure contract under `sbar`. -/
lemma termTime_cons (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) :
    termTime P (tenureContract P wbar ju jo w) sbar (consΩ y ω) =
      if theta P wbar w < ENNReal.ofReal (dT P y) then theta P wbar w
      else ENNReal.ofReal (dT P y) +
        termTime P (tenureContract P wbar ju jo (st1 P wbar ju jo w y).1) sbar ω := by
  rw [termTime_sbar, termTime_sbar, iInf_nat_split]
  have hΔ := dT_nonneg P y
  have h0 : sT P (consΩ y ω) 1 = dT P y := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, sT_cons']; simp [sT]
  have hsucc : ∀ k, (⨅ (_ : stopK P wbar ju jo w (consΩ y ω) (k + 1) <
        ENNReal.ofReal (sT P (consΩ y ω) (k + 1 + 1))),
        max (ENNReal.ofReal (sT P (consΩ y ω) (k + 1))) (stopK P wbar ju jo w (consΩ y ω) (k + 1)))
      = ENNReal.ofReal (dT P y) +
        ⨅ (_ : stopK P wbar ju jo (st1 P wbar ju jo w y).1 ω k < ENNReal.ofReal (sT P ω (k + 1))),
          max (ENNReal.ofReal (sT P ω k)) (stopK P wbar ju jo (st1 P wbar ju jo w y).1 ω k) := by
    intro k
    rw [stopK_cons, sT_cons', sT_cons', ENNReal.ofReal_add hΔ (sT_nonneg P ω _),
      ENNReal.ofReal_add hΔ (sT_nonneg P ω _)]
    rw [ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top]
    by_cases hc : stopK P wbar ju jo (st1 P wbar ju jo w y).1 ω k < ENNReal.ofReal (sT P ω (k + 1))
    · simp only [hc, iInf_pos]
      exact (max_add_add_left (ENNReal.ofReal (dT P y)) _ _)
    · simp [hc]
  simp only [hsucc]
  rw [← ENNReal.add_iInf, stopK_zero, h0]
  simp only [sT, Finset.range_zero, Finset.sum_empty, ENNReal.ofReal_zero, zero_le, max_eq_right]
  split_ifs with hθ
  · simp only [hθ, iInf_pos]
    exact inf_eq_left.mpr (hθ.le.trans le_self_add)
  · simp [hθ]

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Step.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Filter Topology
open scoped ENNReal

/-- Index of the first jump time strictly after `x`. -/
noncomputable def firstAfter (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) (x : ℝ) : ℕ :=
  Nat.find ((ht.eventually_gt_atTop x).exists)

lemma lt_firstAfter_iff (t : ℕ → ℝ) (hmono : StrictMono t) (ht : Tendsto t atTop atTop) (x : ℝ)
    (k : ℕ) : k < firstAfter t ht x ↔ t k ≤ x := by
  unfold firstAfter
  rw [Nat.lt_find_iff]
  constructor
  · intro h; exact not_lt.mp (h k le_rfl)
  · intro h m hm; exact not_lt.mpr ((hmono.monotone hm).trans h)

lemma firstAfter_spec (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) (x : ℝ) :
    x < t (firstAfter t ht x) :=
  Nat.find_spec ((ht.eventually_gt_atTop x).exists)

lemma firstAfter_mono (t : ℕ → ℝ) (hmono : StrictMono t) (ht : Tendsto t atTop atTop) :
    Monotone (firstAfter t ht) := by
  intro x y hxy
  by_contra h
  push Not at h
  have := (lt_firstAfter_iff t hmono ht x _).mp h
  exact absurd (this.trans hxy) (not_le.mpr (firstAfter_spec t ht y))

lemma firstAfter_eq_of_mem (t : ℕ → ℝ) (hmono : StrictMono t) (ht : Tendsto t atTop atTop)
    (x y : ℝ) (hxy : x ≤ y) (hy : y < t (firstAfter t ht x)) :
    firstAfter t ht y = firstAfter t ht x := by
  apply le_antisymm
  · by_contra h
    push Not at h
    have := (lt_firstAfter_iff t hmono ht y _).mp h
    linarith
  · exact firstAfter_mono t hmono ht hxy

/-- The Stieltjes measure of a right-continuous pure-jump path with jumps `a k ≥ 0` at strictly
increasing times `t k → ∞` is the sum of the point masses `a k δ_{t k}`. -/
lemma stieltjes_step_measure (f : ℝ → ℝ) (hf : Monotone f) (t : ℕ → ℝ) (hmono : StrictMono t)
    (ht : Tendsto t atTop atTop) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hfx : ∀ x, f x = ∑ k ∈ Finset.range (firstAfter t ht x), a k) :
    hf.stieltjesFunction.measure =
      Measure.sum (fun k => ENNReal.ofReal (a k) • Measure.dirac (t k)) := by
  -- right continuity
  have hrc : ∀ x, hf.stieltjesFunction x = f x := by
    intro x
    rw [Monotone.stieltjesFunction_eq]
    apply rightLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    have hmem : Set.Ioo x (t (firstAfter t ht x)) ∈ 𝓝[>] x :=
      Ioo_mem_nhdsGT (firstAfter_spec t ht x)
    filter_upwards [hmem] with y hy
    rw [hfx y, hfx x, firstAfter_eq_of_mem t hmono ht x y hy.1.le hy.2]
  refine Measure.ext_of_Ioc _ _ (fun x y hxy => ?_)
  rw [StieltjesFunction.measure_Ioc, hrc, hrc, hfx, hfx]
  rw [Measure.sum_apply _ measurableSet_Ioc]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ioc, smul_eq_mul]
  have hle : firstAfter t ht x ≤ firstAfter t ht y := firstAfter_mono t hmono ht hxy.le
  rw [← Finset.sum_range_add_sum_Ico _ hle, add_sub_cancel_left]
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => ha k)]
  rw [tsum_eq_sum (s := Finset.Ico (firstAfter t ht x) (firstAfter t ht y))]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Ico] at hk
    have h1 : x < t k := by
      by_contra h; push Not at h
      exact absurd ((lt_firstAfter_iff t hmono ht x k).mpr h) (not_lt.mpr hk.1)
    have h2 : t k ≤ y := (lt_firstAfter_iff t hmono ht y k).mp hk.2
    simp [Set.indicator, h1, h2]
  · intro k hk
    rw [Finset.mem_Ico, not_and_or] at hk
    have : t k ∉ Set.Ioc x y := by
      rintro ⟨h1, h2⟩
      rcases hk with hk | hk
      · exact hk (not_lt.mp (fun h => absurd ((lt_firstAfter_iff t hmono ht x k).mp h) (not_le.mpr h1)))
      · exact hk ((lt_firstAfter_iff t hmono ht y k).mpr h2)
    simp [Set.indicator, this]

/-- Integral of `g` over a measurable set against the pure-jump Stieltjes measure. -/
lemma setLIntegral_step (f : ℝ → ℝ) (hf : Monotone f) (t : ℕ → ℝ) (hmono : StrictMono t)
    (ht : Tendsto t atTop atTop) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hfx : ∀ x, f x = ∑ k ∈ Finset.range (firstAfter t ht x), a k)
    (S : Set ℝ) (hS : MeasurableSet S) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in S, g x ∂hf.stieltjesFunction.measure =
      ∑' k, ENNReal.ofReal (a k) * S.indicator g (t k) := by
  rw [stieltjes_step_measure f hf t hmono ht a ha hfx, ← lintegral_indicator hS,
    lintegral_sum_measure]
  congr 1; ext k
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Pathwise.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-- Good sample points: all clocks positive and arrival times unbounded. -/
def IsGood (P : Params) (ω : Omega) : Prop :=
  (∀ k, 0 < (ω k).1) ∧ Tendsto (sT P ω) atTop atTop

lemma sT_succ_strictMono (P : Params) (ω : Omega) (hω : IsGood P ω) :
    StrictMono (fun k => sT P ω (k + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [sT_succ P ω (k + 1)]
  have : 0 < max (ω (k + 1)).1 0 / P.mu :=
    div_pos (lt_max_of_lt_left (hω.1 (k + 1))) P.mu_pos
  linarith

lemma sT_succ_tendsto (P : Params) (ω : Omega) (hω : IsGood P ω) :
    Tendsto (fun k => sT P ω (k + 1)) atTop atTop :=
  hω.2.comp (tendsto_add_atTop_nat 1)

lemma sT_one_pos (P : Params) (ω : Omega) (hω : IsGood P ω) : 0 < sT P ω 1 := by
  rw [sT_succ]; simp only [sT, Finset.range_zero, Finset.sum_empty, zero_add]
  exact div_pos (lt_max_of_lt_left (hω.1 0)) P.mu_pos

/-- Payment made at the `(k+1)`-st arrival. -/
noncomputable def payInc (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (k : ℕ) : ℝ :=
  (tS P wbar ju jo w ω (k + 1)).2.2 - (tS P wbar ju jo w ω k).2.2

lemma payInc_nonneg (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (k : ℕ) :
    0 ≤ payInc P wbar ju jo w ω k := by
  unfold payInc; rw [tS_succ]; simp only [tStep]
  have := le_max_right ((flow P wbar (tS P wbar ju jo w ω k).1 (tS P wbar ju jo w ω k).2.1
    (sT P ω (k + 1)) + if (ω k).2 then ju else jo) - wbar) 0
  linarith

lemma tS_pay_eq_sum (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (n : ℕ) :
    (tS P wbar ju jo w ω n).2.2 = ∑ k ∈ Finset.range n, payInc P wbar ju jo w ω k := by
  unfold payInc
  rw [Finset.sum_range_sub (fun k => (tS P wbar ju jo w ω k).2.2)]
  simp [tS, pub, tenureState]

lemma numArrivals_sbar (P : Params) (ω : Omega) (hω : IsGood P ω) (x : ℝ) (hx : 0 ≤ x) :
    numArrivals P sbar ω x =
      firstAfter (fun k => sT P ω (k + 1)) (sT_succ_tendsto P ω hω) x := by
  unfold numArrivals
  simp only [run_sbar]
  have hset : {k : ℕ | 0 < k ∧ ENNReal.ofReal (sT P ω k) ≤ ENNReal.ofReal x} =
      (fun j => j + 1) '' ↑(Finset.range
        (firstAfter (fun k => sT P ω (k + 1)) (sT_succ_tendsto P ω hω) x)) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨hk, hle⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
      refine ⟨j, ?_, by ring⟩
      rw [lt_firstAfter_iff _ (sT_succ_strictMono P ω hω)]
      simpa [ENNReal.ofReal_le_ofReal_iff hx, add_comm] using hle
    · rintro ⟨j, hj, rfl⟩
      refine ⟨Nat.succ_pos j, ?_⟩
      rw [lt_firstAfter_iff _ (sT_succ_strictMono P ω hω)] at hj
      exact ENNReal.ofReal_le_ofReal hj
  rw [hset, Set.ncard_image_of_injective _ (add_left_injective 1), Set.ncard_coe_finset,
    Finset.card_range]

lemma payPath_sbar (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (hω : IsGood P ω) (x : ℝ) :
    payPath P (tenureContract P wbar ju jo w) sbar ω x =
      ∑ k ∈ Finset.range (firstAfter (fun k => sT P ω (k + 1)) (sT_succ_tendsto P ω hω) x),
        payInc P wbar ju jo w ω k := by
  unfold payPath
  split_ifs with hx
  · have : firstAfter (fun k => sT P ω (k + 1)) (sT_succ_tendsto P ω hω) x = 0 := by
      by_contra h
      have h0 := (lt_firstAfter_iff _ (sT_succ_strictMono P ω hω) (sT_succ_tendsto P ω hω) x 0).mp
        (Nat.pos_of_ne_zero h)
      have := sT_one_pos P ω hω
      simp only [zero_add] at h0
      linarith
    rw [this]; simp
  · push Not at hx
    rw [numArrivals_sbar P ω hω x hx, run_sbar, publicPart_hist]
    simp only [tenureContract, if_neg (not_lt.mpr hx)]
    rw [← tS_pay_eq_sum]; rfl

lemma payPath_sbar_mono (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (hω : IsGood P ω) :
    Monotone (payPath P (tenureContract P wbar ju jo w) sbar ω) := by
  intro x y hxy
  rw [payPath_sbar P wbar ju jo w ω hω, payPath_sbar P wbar ju jo w ω hω]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_mono (firstAfter_mono _ (sT_succ_strictMono P ω hω) _ hxy)
  · intro k _ _; exact payInc_nonneg P wbar ju jo w ω k

lemma measurableSet_employed (τ : ℝ≥0∞) : MeasurableSet (employed τ) := by
  unfold employed
  exact (measurableSet_le measurable_const measurable_id).inter
    (measurableSet_le ENNReal.measurable_ofReal measurable_const)

/-- Generic discounted sum over arrivals before `τ`. -/
noncomputable def Gsum (P : Params) (ω : Omega) (τ : ℝ≥0∞) (c : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k, if ENNReal.ofReal (sT P ω (k + 1)) ≤ τ then
    ENNReal.ofReal (Real.exp (-(P.r * sT P ω (k + 1)))) * c k else 0

lemma discPayment_sbar (P : Params) (wbar ju jo w : ℝ) (ω : Omega) (hω : IsGood P ω) :
    discPayment P (tenureContract P wbar ju jo w) sbar ω =
      Gsum P ω (termTime P (tenureContract P wbar ju jo w) sbar ω)
        (fun k => ENNReal.ofReal (payInc P wbar ju jo w ω k)) := by
  unfold discPayment
  rw [dif_pos (payPath_sbar_mono P wbar ju jo w ω hω)]
  rw [setLIntegral_step _ _ (fun k => sT P ω (k + 1)) (sT_succ_strictMono P ω hω)
    (sT_succ_tendsto P ω hω) (payInc P wbar ju jo w ω) (payInc_nonneg P wbar ju jo w ω)
    (payPath_sbar P wbar ju jo w ω hω) _ (measurableSet_employed _)]
  unfold Gsum
  congr 1; ext k
  simp only [Set.indicator, employed, Set.mem_ofPred_eq, sT_nonneg, true_and]
  split_ifs <;> simp [mul_comm]

/-- Fee of a channel. -/
noncomputable def Rm (P : Params) (b : Bool) : ℝ := if b then P.Ru else P.Ro

lemma revenue_sbar (P : Params) (γ : Contract) (ω : Omega) :
    revenue P γ sbar ω = Gsum P ω (termTime P γ sbar ω)
      (fun k => ENNReal.ofReal (Rm P (ω k).2)) := by
  unfold revenue Gsum
  congr 1; ext k
  rw [arrival_sbar]
  simp only
  split_ifs with h1 h2 <;> simp_all [Rm, ENNReal.ofReal_mul (Real.exp_pos _).le]

lemma divertedCash_sbar (P : Params) (γ : Contract) (ω : Omega) :
    divertedCash P γ sbar ω = 0 := by
  unfold divertedCash
  simp [arrival_sbar]

/-- Closed form of the discounted effort cost over `[0, τ]`. -/
noncomputable def costF (P : Params) (τ : ℝ≥0∞) : ℝ≥0∞ :=
  if τ = ⊤ then ENNReal.ofReal (P.c / P.r)
  else ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * τ.toReal))))

lemma employed_top : employed ⊤ = Set.Ici 0 := by
  ext t; simp [employed]

lemma employed_fin (τ : ℝ≥0∞) (h : τ ≠ ⊤) : employed τ = Set.Icc 0 τ.toReal := by
  ext t
  simp only [employed, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (ENNReal.ofReal_le_iff_le_toReal h).mp h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (ENNReal.ofReal_le_iff_le_toReal h).mpr h2⟩

lemma effortCost_eq (P : Params) (γ : Contract) (σ : Strategy) (ω : Omega) :
    effortCost P γ σ ω = costF P (termTime P γ σ ω) := by
  unfold effortCost costF
  have hr := P.r_pos
  have hc := P.c_pos
  set τ := termTime P γ σ ω
  have hint : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, Real.exp (-(P.r * t)) * P.c =
      P.c / P.r * (1 - Real.exp (-(P.r * T))) := by
    intro T
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun t => -(P.c / P.r) * Real.exp (-(P.r * t)))
          (Real.exp (-(P.r * x)) * P.c) x := by
      intro x _
      have h1 : HasDerivAt (fun t => -(P.r * t)) (-(P.r * 1)) x :=
        ((hasDerivAt_id x).const_mul P.r).neg
      have h2 := (h1.exp).const_mul (-(P.c / P.r))
      refine h2.congr_deriv ?_
      have hr0 : P.r ≠ 0 := hr.ne'
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous (fun t => Real.exp (-(P.r * t)) * P.c)).intervalIntegrable _ _)]
    simp only [mul_zero, neg_zero, Real.exp_zero]
    ring
  split_ifs with hτ
  · rw [hτ, employed_top, ← setLIntegral_congr Ioi_ae_eq_Ici]
    have hI : IntegrableOn (fun t => Real.exp (-(P.r * t)) * P.c) (Set.Ioi 0) := by
      have := (integrableOn_exp_mul_Ioi (a := -P.r) (by linarith) 0).mul_const P.c
      simp only [neg_mul] at this
      exact this
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall (fun t => by positivity))]
    congr 1
    rw [integral_mul_const]
    have := integral_exp_mul_Ioi (a := -P.r) (by linarith) 0
    simp only [neg_mul, mul_zero, Real.exp_zero] at this
    rw [this]; field_simp
  · rw [employed_fin τ hτ]
    have hI : IntegrableOn (fun t => Real.exp (-(P.r * t)) * P.c) (Set.Icc 0 τ.toReal) :=
      (by fun_prop : Continuous (fun t => Real.exp (-(P.r * t)) * P.c)).integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall (fun t => by positivity))]
    congr 1
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
      ENNReal.toReal_nonneg, hint]

lemma effortCost_sbar (P : Params) (γ : Contract) (ω : Omega) :
    effortCost P γ sbar ω = costF P (termTime P γ sbar ω) := effortCost_eq P γ sbar ω

lemma Gsum_cons_stop (P : Params) (y : ℝ × Bool) (ω : Omega) (τ : ℝ≥0∞) (c : ℕ → ℝ≥0∞)
    (h : τ < ENNReal.ofReal (dT P y)) : Gsum P (consΩ y ω) τ c = 0 := by
  unfold Gsum
  apply ENNReal.tsum_eq_zero.mpr
  intro k
  rw [if_neg]
  rw [not_le]
  refine lt_of_lt_of_le h (ENNReal.ofReal_le_ofReal ?_)
  rw [sT_cons']
  have := sT_nonneg P ω k
  linarith

lemma Gsum_cons_cont (P : Params) (y : ℝ × Bool) (ω : Omega) (τ : ℝ≥0∞) (c : ℕ → ℝ≥0∞) :
    Gsum P (consΩ y ω) (ENNReal.ofReal (dT P y) + τ) c =
      ENNReal.ofReal (Real.exp (-(P.r * dT P y))) * (c 0 + Gsum P ω τ (fun k => c (k + 1))) := by
  unfold Gsum
  rw [tsum_eq_zero_add' ENNReal.summable]
  have hΔ := dT_nonneg P y
  have h0 : sT P (consΩ y ω) (0 + 1) = dT P y := by rw [sT_cons']; simp [sT]
  rw [h0, if_pos le_self_add, mul_add, ← ENNReal.tsum_mul_left]
  congr 1
  congr 1; ext k
  rw [sT_cons', ENNReal.ofReal_add hΔ (sT_nonneg P ω _)]
  have hiff : ENNReal.ofReal (dT P y) + ENNReal.ofReal (sT P ω (k + 1)) ≤
      ENNReal.ofReal (dT P y) + τ ↔ ENNReal.ofReal (sT P ω (k + 1)) ≤ τ :=
    ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top
  by_cases hc : ENNReal.ofReal (sT P ω (k + 1)) ≤ τ
  · rw [if_pos (hiff.mpr hc), if_pos hc]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3; ring
  · rw [if_neg (mt hiff.mp hc), if_neg hc, mul_zero]

lemma costF_cons (P : Params) (Δ : ℝ) (hΔ : 0 ≤ Δ) (τ : ℝ≥0∞) :
    costF P (ENNReal.ofReal Δ + τ) = ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * Δ)))) +
      ENNReal.ofReal (Real.exp (-(P.r * Δ))) * costF P τ := by
  have hr := P.r_pos
  have hc := P.c_pos
  have he1 : Real.exp (-(P.r * Δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  unfold costF
  by_cases hτ : τ = ⊤
  · simp only [hτ, add_top, if_true]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add
      (by apply mul_nonneg (by positivity); linarith) (by positivity)]
    congr 1; ring
  · have hne : ENNReal.ofReal Δ + τ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hτ⟩
    rw [if_neg hne, if_neg hτ, ENNReal.toReal_add ENNReal.ofReal_ne_top hτ,
      ENNReal.toReal_ofReal hΔ]
    have he2 : Real.exp (-(P.r * τ.toReal)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := ENNReal.toReal_nonneg (a := τ); nlinarith)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add
      (by apply mul_nonneg (by positivity); linarith)
      (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (by linarith)))]
    congr 1
    rw [mul_add P.r, neg_add, Real.exp_add]
    ring

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Recursion.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

lemma tS_zero (P : Params) (wbar ju jo w : ℝ) (ω : Omega) :
    tS P wbar ju jo w ω 0 = (w, 0, 0) := by
  simp [tS, pub, tenureState]

lemma payInc_cons_zero (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) :
    payInc P wbar ju jo w (consΩ y ω) 0 = (st1 P wbar ju jo w y).2.2 := by
  unfold payInc
  rw [tS_cons, tS_zero, tS_zero]; simp

lemma payInc_cons_succ (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) (k : ℕ) :
    payInc P wbar ju jo w (consΩ y ω) (k + 1) =
      payInc P wbar ju jo (st1 P wbar ju jo w y).1 ω k := by
  unfold payInc
  rw [tS_cons, tS_cons]; ring

lemma isGood_cons (P : Params) (y : ℝ × Bool) (ω : Omega) (hy : 0 < y.1) (hω : IsGood P ω) :
    IsGood P (consΩ y ω) := by
  refine ⟨fun k => ?_, ?_⟩
  · cases k with
    | zero => exact hy
    | succ k => exact hω.1 k
  · rw [← tendsto_add_atTop_iff_nat 1]
    have : (fun k => sT P (consΩ y ω) (k + 1)) = fun k => dT P y + sT P ω k :=
      funext (sT_cons' P y ω)
    rw [this]
    exact tendsto_atTop_add_const_left _ _ hω.2

/-- Abbreviation for the realized termination time of a tenure contract under `sbar`. -/
noncomputable def tauT (P : Params) (wbar ju jo w : ℝ) (ω : Omega) : ℝ≥0∞ :=
  termTime P (tenureContract P wbar ju jo w) sbar ω

lemma disc_cons (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) (hy : 0 < y.1)
    (hω : IsGood P ω) :
    discPayment P (tenureContract P wbar ju jo w) sbar (consΩ y ω) =
      if theta P wbar w < ENNReal.ofReal (dT P y) then 0
      else ENNReal.ofReal (Real.exp (-(P.r * dT P y))) *
        (ENNReal.ofReal (st1 P wbar ju jo w y).2.2 +
          discPayment P (tenureContract P wbar ju jo (st1 P wbar ju jo w y).1) sbar ω) := by
  rw [discPayment_sbar P wbar ju jo w _ (isGood_cons P y ω hy hω), termTime_cons]
  split_ifs with h
  · exact Gsum_cons_stop P y ω _ _ h
  · rw [Gsum_cons_cont, discPayment_sbar P wbar ju jo _ ω hω, payInc_cons_zero]
    simp only [payInc_cons_succ]

lemma rev_cons (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) :
    revenue P (tenureContract P wbar ju jo w) sbar (consΩ y ω) =
      if theta P wbar w < ENNReal.ofReal (dT P y) then 0
      else ENNReal.ofReal (Real.exp (-(P.r * dT P y))) *
        (ENNReal.ofReal (Rm P y.2) +
          revenue P (tenureContract P wbar ju jo (st1 P wbar ju jo w y).1) sbar ω) := by
  rw [revenue_sbar, termTime_cons]
  split_ifs with h
  · exact Gsum_cons_stop P y ω _ _ h
  · rw [Gsum_cons_cont, revenue_sbar]
    rfl

lemma cost_cons (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) :
    effortCost P (tenureContract P wbar ju jo w) sbar (consΩ y ω) =
      if theta P wbar w < ENNReal.ofReal (dT P y) then costF P (theta P wbar w)
      else ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * dT P y)))) +
        ENNReal.ofReal (Real.exp (-(P.r * dT P y))) *
          effortCost P (tenureContract P wbar ju jo (st1 P wbar ju jo w y).1) sbar ω := by
  rw [effortCost_sbar, termTime_cons]
  split_ifs with h
  · rfl
  · rw [costF_cons P _ (dT_nonneg P y), effortCost_sbar]

lemma shirk_sbar (P : Params) (γ : Contract) (ω : Omega) : shirkBenefit P γ sbar ω = 0 := by
  unfold shirkBenefit effortAt
  simp [sbar]

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Meas.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

lemma measurable_sT (P : Params) (k : ℕ) : Measurable (fun ω : Omega => sT P ω k) := by
  unfold sT
  refine Finset.measurable_sum _ (fun j _ => ?_)
  exact ((measurable_pi_apply j).fst.max measurable_const).div_const _

lemma measurable_tStep (P : Params) (wbar ju jo : ℝ) :
    Measurable (fun q : (ℝ × ℝ × ℝ) × (ℝ × Bool) => tStep P wbar ju jo q.1 q.2) := by
  have hj : Measurable (fun q : (ℝ × ℝ × ℝ) × (ℝ × Bool) => if q.2.2 then ju else jo) :=
    (measurable_of_countable (fun b : Bool => if b then ju else jo)).comp measurable_snd.snd
  have hflow : Measurable (fun q : (ℝ × ℝ × ℝ) × (ℝ × Bool) =>
      flow P wbar q.1.1 q.1.2.1 q.2.1) := by
    unfold flow
    fun_prop
  unfold tStep
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact (hflow.add hj).min measurable_const
  · exact measurable_snd.fst
  · exact measurable_fst.snd.snd.add (((hflow.add hj).sub measurable_const).max measurable_const)

lemma measurable_tS (P : Params) (wbar ju jo w : ℝ) (k : ℕ) :
    Measurable (fun ω : Omega => tS P wbar ju jo w ω k) := by
  induction k with
  | zero => simp only [tS_zero]; exact measurable_const
  | succ k ih =>
    simp only [tS_succ]
    exact (measurable_tStep P wbar ju jo).comp
      (ih.prodMk ((measurable_sT P (k + 1)).prodMk (measurable_pi_apply k).snd))

lemma measurable_hitZero (P : Params) (wbar : ℝ) :
    Measurable (fun q : ℝ × ℝ => hitZero P wbar q.1 q.2) := by
  unfold hitZero
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (ENNReal.measurable_ofReal.comp measurable_snd) ?_
  refine Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const ?_
  refine ENNReal.measurable_ofReal.comp ?_
  exact measurable_snd.add ((Real.measurable_log.comp
    (measurable_const.div (measurable_const.sub measurable_fst))).div_const _)

lemma measurable_stopK (P : Params) (wbar ju jo w : ℝ) (k : ℕ) :
    Measurable (fun ω : Omega => stopK P wbar ju jo w ω k) := by
  unfold stopK
  exact (measurable_hitZero P wbar).comp
    ((measurable_tS P wbar ju jo w k).fst.prodMk (measurable_tS P wbar ju jo w k).snd.fst)

lemma measurable_tauT (P : Params) (wbar ju jo w : ℝ) :
    Measurable (fun ω : Omega => tauT P wbar ju jo w ω) := by
  unfold tauT
  simp only [termTime_sbar]
  refine Measurable.iInf (fun k => ?_)
  have : (fun ω : Omega => ⨅ (_ : stopK P wbar ju jo w ω k < ENNReal.ofReal (sT P ω (k + 1))),
      max (ENNReal.ofReal (sT P ω k)) (stopK P wbar ju jo w ω k)) =
      fun ω => if stopK P wbar ju jo w ω k < ENNReal.ofReal (sT P ω (k + 1)) then
        max (ENNReal.ofReal (sT P ω k)) (stopK P wbar ju jo w ω k) else ⊤ := by
    funext ω; split_ifs with h <;> simp [h]
  rw [this]
  refine Measurable.ite (measurableSet_lt (measurable_stopK P wbar ju jo w k)
    (ENNReal.measurable_ofReal.comp (measurable_sT P (k + 1)))) ?_ measurable_const
  exact (ENNReal.measurable_ofReal.comp (measurable_sT P k)).max (measurable_stopK P wbar ju jo w k)

lemma measurable_Gsum (P : Params) (τ : Omega → ℝ≥0∞) (hτ : Measurable τ)
    (c : Omega → ℕ → ℝ≥0∞) (hc : ∀ k, Measurable (fun ω => c ω k)) :
    Measurable (fun ω => Gsum P ω (τ ω) (c ω)) := by
  unfold Gsum
  refine Measurable.ennreal_tsum (fun k => ?_)
  refine Measurable.ite (measurableSet_le (ENNReal.measurable_ofReal.comp
    (measurable_sT P (k + 1))) hτ) ?_ measurable_const
  exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_sT P (k + 1)).const_mul P.r).neg)).mul (hc k)

lemma measurable_costF (P : Params) : Measurable (costF P) := by
  unfold costF
  refine Measurable.ite (measurableSet_singleton ⊤) measurable_const ?_
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.sub
    (Real.measurable_exp.comp (ENNReal.measurable_toReal.const_mul P.r).neg)))

/-- Closed forms of the three expected quantities. -/
noncomputable def PayC (P : Params) (wbar ju jo w : ℝ) (ω : Omega) : ℝ≥0∞ :=
  Gsum P ω (tauT P wbar ju jo w ω) (fun k => ENNReal.ofReal (payInc P wbar ju jo w ω k))

noncomputable def RevC (P : Params) (wbar ju jo w : ℝ) (ω : Omega) : ℝ≥0∞ :=
  Gsum P ω (tauT P wbar ju jo w ω) (fun k => ENNReal.ofReal (Rm P (ω k).2))

noncomputable def CostC (P : Params) (wbar ju jo w : ℝ) (ω : Omega) : ℝ≥0∞ :=
  costF P (tauT P wbar ju jo w ω)

lemma measurable_PayC (P : Params) (wbar ju jo w : ℝ) :
    Measurable (PayC P wbar ju jo w) := by
  refine measurable_Gsum P _ (measurable_tauT P wbar ju jo w) _ (fun k => ?_)
  unfold payInc
  exact ENNReal.measurable_ofReal.comp
    ((measurable_tS P wbar ju jo w (k + 1)).snd.snd.sub (measurable_tS P wbar ju jo w k).snd.snd)

lemma measurable_RevC (P : Params) (wbar ju jo w : ℝ) :
    Measurable (RevC P wbar ju jo w) := by
  refine measurable_Gsum P _ (measurable_tauT P wbar ju jo w) _ (fun k => ?_)
  exact ENNReal.measurable_ofReal.comp
    ((measurable_of_countable (Rm P)).comp (measurable_pi_apply k).snd)

lemma measurable_CostC (P : Params) (wbar ju jo w : ℝ) :
    Measurable (CostC P wbar ju jo w) :=
  (measurable_costF P).comp (measurable_tauT P wbar ju jo w)

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/GenRun.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory
open scoped ENNReal

/-! ### Structure of `run` for a general strategy -/

section GenRun
variable (P : Params) (σ : Strategy)

lemma run_succ_eq (ω : Omega) (k : ℕ) :
    run P σ ω (k + 1) =
      if (run P σ ω k).2 = ⊤ then ((run P σ ω k).1, ⊤) else
        if nextArrival P (σ.effort (run P σ ω k).1) (run P σ ω k).2.toReal (ω k).1 = ⊤ then
          ((run P σ ω k).1, ⊤) else
          ((run P σ ω k).1 ++
            [((nextArrival P (σ.effort (run P σ ω k).1) (run P σ ω k).2.toReal (ω k).1).toReal,
              (ω k).2,
              if (ω k).2 then σ.report (run P σ ω k).1
                (nextArrival P (σ.effort (run P σ ω k).1) (run P σ ω k).2.toReal (ω k).1).toReal
              else true)],
            nextArrival P (σ.effort (run P σ ω k).1) (run P σ ω k).2.toReal (ω k).1) := by
  rfl

/-- The reporting flag of the `(k+1)`-st arrival. -/
noncomputable def repFlag (ω : Omega) (k : ℕ) : Bool :=
  if (ω k).2 then σ.report (run P σ ω k).1 (run P σ ω (k + 1)).2.toReal else true

lemma run_succ_cases (ω : Omega) (k : ℕ) :
    ((run P σ ω (k + 1)).2 = ⊤ ∧ (run P σ ω (k + 1)).1 = (run P σ ω k).1) ∨
    ((run P σ ω k).2 ≠ ⊤ ∧ (run P σ ω (k + 1)).2 ≠ ⊤ ∧
      (run P σ ω (k + 1)).1 = (run P σ ω k).1 ++
        [((run P σ ω (k + 1)).2.toReal, (ω k).2, repFlag P σ ω k)]) := by
  rw [repFlag, run_succ_eq]
  by_cases h1 : (run P σ ω k).2 = ⊤
  · left; simp [h1]
  · by_cases h2 : nextArrival P (σ.effort (run P σ ω k).1) (run P σ ω k).2.toReal (ω k).1 = ⊤
    · left; simp [h1, h2]
    · right; simp only [h1, h2, if_false]
      refine ⟨h1, h2, ?_⟩
      first | trivial | (rw [run_succ_eq]; simp only [h1, h2, if_false])

lemma run_succ_top_of_top (ω : Omega) (k : ℕ) (h : (run P σ ω k).2 = ⊤) :
    (run P σ ω (k + 1)).2 = ⊤ := by
  rw [run_succ_eq]; simp [h]

lemma run_ne_top_of_succ (ω : Omega) (k : ℕ) (h : (run P σ ω (k + 1)).2 ≠ ⊤) :
    (run P σ ω k).2 ≠ ⊤ := fun h' => h (run_succ_top_of_top P σ ω k h')

lemma run_length_le (ω : Omega) (k : ℕ) : (run P σ ω k).1.length ≤ k := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rcases run_succ_cases P σ ω k with ⟨_, h⟩ | ⟨_, _, h⟩
    · rw [h]; omega
    · rw [h]; simp; omega

lemma run_length_eq (ω : Omega) (k : ℕ) (hk : (run P σ ω k).2 ≠ ⊤) :
    (run P σ ω k).1.length = k := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rcases run_succ_cases P σ ω k with ⟨h, _⟩ | ⟨h0, _, h⟩
    · exact absurd h hk
    · rw [h]; simp [ih h0]

lemma le_nextArrival (e : ℝ → Bool) (a ε : ℝ) : ENNReal.ofReal a ≤ nextArrival P e a ε :=
  le_iInf₂ fun _ ht => ENNReal.ofReal_le_ofReal ht.1

lemma run_time_mono_succ (ω : Omega) (k : ℕ) : (run P σ ω k).2 ≤ (run P σ ω (k + 1)).2 := by
  rw [run_succ_eq]
  by_cases h1 : (run P σ ω k).2 = ⊤
  · simp [h1]
  · by_cases h2 : nextArrival P (σ.effort (run P σ ω k).1) (run P σ ω k).2.toReal (ω k).1 = ⊤
    · simp [h1, h2]
    · simp only [h1, h2, if_false]
      calc (run P σ ω k).2 = ENNReal.ofReal (run P σ ω k).2.toReal := (ENNReal.ofReal_toReal h1).symm
        _ ≤ _ := le_nextArrival P _ _ _

lemma run_time_mono (ω : Omega) : Monotone (fun k => (run P σ ω k).2) :=
  monotone_nat_of_le_succ (run_time_mono_succ P σ ω)

lemma publicPart_append (h h' : AgentHistory) :
    publicPart (h ++ h') = publicPart h ++ publicPart h' := by
  simp [publicPart, List.filter_append]

lemma observedFlag_eq (ω : Omega) (k : ℕ) (hk : (run P σ ω (k + 1)).2 ≠ ⊤) :
    observedFlag P σ ω k = (!(ω k).2 || repFlag P σ ω k) := by
  rcases run_succ_cases P σ ω k with ⟨h, _⟩ | ⟨h0, _, h⟩
  · exact absurd h hk
  · unfold observedFlag arrival
    rw [h, List.getElem?_append_right (by rw [run_length_eq P σ ω k h0])]
    simp [run_length_eq P σ ω k h0]

/-- The public part after `k+1` arrivals. -/
lemma publicPart_run_succ (ω : Omega) (k : ℕ) :
    publicPart (run P σ ω (k + 1)).1 = publicPart (run P σ ω k).1 ++
      (if (run P σ ω (k + 1)).2 ≠ ⊤ ∧ observedFlag P σ ω k = true then
        [((run P σ ω (k + 1)).2.toReal, (ω k).2)] else []) := by
  rcases run_succ_cases P σ ω k with ⟨h, h'⟩ | ⟨h0, h1, h⟩
  · simp [h, h']
  · rw [h, publicPart_append, observedFlag_eq P σ ω k h1]
    simp only [ne_eq, h1, not_false_eq_true, true_and]
    by_cases hb : (!(ω k).2 || repFlag P σ ω k) = true
    · simp [publicPart, hb]
    · simp only [Bool.not_eq_true] at hb
      simp [publicPart, hb]

end GenRun

/-! ### Tenure state along a general run -/

section GenTenure
variable (P : Params) (σ : Strategy) (wbar ju jo w : ℝ)

/-- Tenure state after the public part of the first `k` arrivals under `σ`. -/
noncomputable def gS (ω : Omega) (k : ℕ) : ℝ × ℝ × ℝ :=
  tenureState P wbar ju jo w (publicPart (run P σ ω k).1)

lemma gS_zero (ω : Omega) : gS P σ wbar ju jo w ω 0 = (w, 0, 0) := by
  simp [gS, run, publicPart, tenureState]

lemma gS_succ (ω : Omega) (k : ℕ) :
    gS P σ wbar ju jo w ω (k + 1) =
      if (run P σ ω (k + 1)).2 ≠ ⊤ ∧ observedFlag P σ ω k = true then
        tStep P wbar ju jo (gS P σ wbar ju jo w ω k) ((run P σ ω (k + 1)).2.toReal, (ω k).2)
      else gS P σ wbar ju jo w ω k := by
  have hp := publicPart_run_succ P σ ω k
  unfold gS
  rw [hp, tenureState_eq_foldl, tenureState_eq_foldl, List.foldl_append]
  by_cases hc : (run P σ ω (k + 1)).2 ≠ ⊤ ∧ observedFlag P σ ω k = true
  · rw [if_pos hc, if_pos hc]; rfl
  · rw [if_neg hc, if_neg hc]; rfl

lemma measurable_tStep_comp {f : Omega → ℝ × ℝ × ℝ} {g : Omega → ℝ × Bool}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => tStep P wbar ju jo (f ω) (g ω)) :=
  (measurable_tStep P wbar ju jo).comp (hf.prodMk hg)

lemma measurable_gS (hσ : IsMeasurableStrategy P σ) (k : ℕ) :
    Measurable (fun ω => gS P σ wbar ju jo w ω k) := by
  induction k with
  | zero => simp only [gS_zero]; exact measurable_const
  | succ k ih =>
    simp only [gS_succ]
    have hT := (hσ.2.2 (k + 1)).1
    have hO := (hσ.2.2 k).2
    have h1 : MeasurableSet ((fun ω => (run P σ ω (k + 1)).2) ⁻¹' {⊤}ᶜ) :=
      hT (measurableSet_singleton ⊤).compl
    have h2 : MeasurableSet ((fun ω => observedFlag P σ ω k) ⁻¹' {true}) :=
      hO (measurableSet_singleton true)
    have hset : MeasurableSet {ω | (run P σ ω (k + 1)).2 ≠ ⊤ ∧ observedFlag P σ ω k = true} := by
      convert h1.inter h2 using 1
      ext ω; simp
    refine Measurable.ite hset ?_ ih
    · have hm : Measurable (fun ω : Omega => (ω k).2) :=
        measurable_snd.comp (measurable_pi_apply k)
      have hx : Measurable (fun ω : Omega =>
          (gS P σ wbar ju jo w ω k, ((run P σ ω (k + 1)).2.toReal, (ω k).2))) :=
        ih.prodMk ((ENNReal.measurable_toReal.comp hT).prodMk hm)
      show Measurable (fun ω : Omega => tStep P wbar ju jo (gS P σ wbar ju jo w ω k)
        ((run P σ ω (k + 1)).2.toReal, (ω k).2))
      exact measurable_tStep_comp P wbar ju jo ih
        ((ENNReal.measurable_toReal.comp hT).prodMk hm)

lemma termTime_gen (ω : Omega) :
    termTime P (tenureContract P wbar ju jo w) σ ω =
      ⨅ (k : ℕ), (if hitZero P wbar (gS P σ wbar ju jo w ω k).1 (gS P σ wbar ju jo w ω k).2.1 <
          (run P σ ω (k + 1)).2 then
        max (run P σ ω k).2
          (hitZero P wbar (gS P σ wbar ju jo w ω k).1 (gS P σ wbar ju jo w ω k).2.1) else ⊤) := by
  unfold termTime
  congr 1; ext k
  split_ifs with h
  · simp only [tenureContract, gS] at h ⊢
    rw [iInf_pos h]
  · simp only [tenureContract, gS] at h ⊢
    rw [iInf_neg h]

lemma measurable_termTime_gen (hσ : IsMeasurableStrategy P σ) :
    Measurable (fun ω => termTime P (tenureContract P wbar ju jo w) σ ω) := by
  simp only [termTime_gen]
  refine Measurable.iInf fun k => ?_
  have hg := measurable_gS P σ wbar ju jo w hσ k
  have hz : Measurable (fun ω => hitZero P wbar (gS P σ wbar ju jo w ω k).1
      (gS P σ wbar ju jo w ω k).2.1) :=
    (measurable_hitZero P wbar).comp (hg.fst.prodMk hg.snd.fst)
  refine Measurable.ite (measurableSet_lt hz (hσ.2.2 (k + 1)).1) ?_ measurable_const
  exact ((hσ.2.2 k).1).max hz

end GenTenure

/-! ### Counting arrivals -/

lemma ncard_monotone_eq_iff (a : ℕ → ℝ≥0∞) (ha : Monotone a) (x : ℝ≥0∞) (n : ℕ) :
    {k : ℕ | 0 < k ∧ a k ≤ x}.ncard = n ↔
      (n = 0 ∧ ∀ k, 0 < k → a k ≤ x) ∨ ((∀ k, 0 < k → k ≤ n → a k ≤ x) ∧ x < a (n + 1)) := by
  by_cases H : ∀ k, 0 < k → a k ≤ x
  · have hS : {k : ℕ | 0 < k ∧ a k ≤ x} = Set.Ioi 0 := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
      exact ⟨fun h => h.1, fun h => ⟨h, H k h⟩⟩
    rw [hS, Set.Infinite.ncard (Set.Ioi_infinite 0)]
    constructor
    · intro h; exact Or.inl ⟨h.symm, H⟩
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact h.symm
      · exact absurd (H (n + 1) (Nat.succ_pos n)) (not_le.mpr h)
  · push Not at H
    have hex : ∃ m, x < a (m + 1) := by
      obtain ⟨k, hk, hk'⟩ := H
      exact ⟨k - 1, by rwa [Nat.sub_add_cancel hk]⟩
    classical
    set m := Nat.find hex with hm
    have hspec : x < a (m + 1) := Nat.find_spec hex
    have hmin : ∀ j < m, ¬ x < a (j + 1) := fun j hj => Nat.find_min hex hj
    have hS : {k : ℕ | 0 < k ∧ a k ≤ x} = Set.Icc 1 m := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨hk, hk'⟩
        refine ⟨hk, ?_⟩
        by_contra hlt; push Not at hlt
        exact absurd (lt_of_lt_of_le hspec (ha hlt)) (not_lt.mpr hk')
      · rintro ⟨hk, hk'⟩
        refine ⟨hk, ?_⟩
        have := hmin (k - 1) (by omega)
        rw [Nat.sub_add_cancel hk] at this
        exact not_lt.mp this
    rw [hS, Set.ncard_eq_toFinset_card', Set.toFinset_Icc, Nat.card_Icc, Nat.add_sub_cancel]
    constructor
    · intro h
      subst h
      right
      refine ⟨fun k hk hk' => ?_, hspec⟩
      have := hmin (k - 1) (by omega)
      rw [Nat.sub_add_cancel hk] at this
      exact not_lt.mp this
    · rintro (⟨_, h⟩ | ⟨h1, h2⟩)
      · obtain ⟨k, hk, hk'⟩ := H
        exact absurd (h k hk) (not_le.mpr hk')
      · apply le_antisymm
        · exact Nat.find_min' hex h2
        · by_contra hlt; push Not at hlt
          exact absurd (h1 (m + 1) (Nat.succ_pos m) hlt) (not_le.mpr hspec)

lemma measurable_numArrivals (P : Params) (σ : Strategy) (hσ : IsMeasurableStrategy P σ) :
    Measurable (fun q : Omega × ℝ => numArrivals P σ q.1 q.2) := by
  refine measurable_to_countable' fun n => ?_
  have hT : ∀ k, Measurable (fun q : Omega × ℝ => (run P σ q.1 k).2) :=
    fun k => (hσ.2.2 k).1.comp measurable_fst
  have hx : Measurable (fun q : Omega × ℝ => ENNReal.ofReal q.2) :=
    ENNReal.measurable_ofReal.comp measurable_snd
  have hset : (fun q : Omega × ℝ => numArrivals P σ q.1 q.2) ⁻¹' {n} =
      ({q | n = 0} ∩ ⋂ k : ℕ, {q | 0 < k → (run P σ q.1 k).2 ≤ ENNReal.ofReal q.2}) ∪
      ((⋂ k : ℕ, {q | 0 < k → k ≤ n → (run P σ q.1 k).2 ≤ ENNReal.ofReal q.2}) ∩
        {q | ENNReal.ofReal q.2 < (run P σ q.1 (n + 1)).2}) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, numArrivals, Set.mem_union,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ncard_monotone_eq_iff _ (run_time_mono P σ q.1) _ n
  rw [hset]
  refine MeasurableSet.union ?_ ?_
  · refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun k => ?_)
    · by_cases hn : n = 0 <;> simp [hn]
    · by_cases hk : 0 < k
      · simp only [hk, true_implies]; exact measurableSet_le (hT k) hx
      · simp [hk]
  · refine MeasurableSet.inter (MeasurableSet.iInter fun k => ?_) (measurableSet_lt hx (hT _))
    by_cases hk : 0 < k ∧ k ≤ n
    · simp only [hk.1, hk.2, true_implies]; exact measurableSet_le (hT k) hx
    · rcases not_and_or.mp hk with hk | hk <;> simp [hk]

lemma payPath_tenure_gen (P : Params) (σ : Strategy) (wbar ju jo w : ℝ) (q : Omega × ℝ) :
    payPath P (tenureContract P wbar ju jo w) σ q.1 q.2 =
      if q.2 < 0 then 0 else (gS P σ wbar ju jo w q.1 (numArrivals P σ q.1 q.2)).2.2 := by
  unfold payPath
  split_ifs with h
  · rfl
  · simp [tenureContract, h, gS]

theorem tenureContract_measurable_gen (P : Params) (wbar ju jo w : ℝ) :
    IsMeasurableContract P (tenureContract P wbar ju jo w) := by
  intro σ hσ
  refine ⟨measurable_termTime_gen P σ wbar ju jo w hσ, ?_⟩
  simp only [payPath_tenure_gen]
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const ?_
  have hG : Measurable (fun p : (Omega × ℝ) × ℕ => (gS P σ wbar ju jo w p.1.1 p.2).2.2) :=
    measurable_from_prod_countable_left fun n =>
      ((measurable_gS P σ wbar ju jo w hσ n).snd.snd).comp measurable_fst
  exact hG.comp (measurable_id.prodMk (measurable_numArrivals P σ hσ))

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Integrals.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

lemma lintegral_expOne (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g x ∂(expMeasure 1) = ∫⁻ x in Ioi 0, ENNReal.ofReal (Real.exp (-x)) * g x := by
  have hd : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have hm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [hd, lintegral_withDensity_eq_lintegral_mul _ hm hg]
  rw [setLIntegral_congr Ioi_ae_eq_Ici, ← lintegral_indicator measurableSet_Ici]
  congr 1; ext x
  simp only [Pi.mul_apply, Set.indicator, Set.mem_Ici]
  split_ifs with hx
  · rw [exponentialPDF_of_nonneg hx]; simp
  · rw [exponentialPDF_of_neg (not_le.mp hx), zero_mul]

lemma lintegral_markLaw (P : Params) (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂(markLaw P) =
      ENNReal.ofReal P.p * f true + ENNReal.ofReal (1 - P.p) * f false := by
  unfold markLaw bernoulliMeasure
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_dirac]
  congr 1
  · simp [ENNReal.smul_def, ENNReal.ofReal, Real.toNNReal_of_nonneg P.p_pos.le]
    rfl
  · simp only [ENNReal.smul_def, smul_eq_mul]
    congr 1
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (by linarith [P.p_lt_one])]
    rfl

lemma lintegral_stepLaw (P : Params) (f : ℝ × Bool → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂(stepLaw P) = ∫⁻ x in Ioi 0, ENNReal.ofReal (Real.exp (-x)) *
      (ENNReal.ofReal P.p * f (x, true) + ENNReal.ofReal (1 - P.p) * f (x, false)) := by
  unfold stepLaw
  rw [lintegral_prod _ hf.aemeasurable]
  simp only [lintegral_markLaw]
  apply lintegral_expOne
  exact ((measurable_const.mul (hf.comp (measurable_id.prodMk measurable_const))).add
    (measurable_const.mul (hf.comp (measurable_id.prodMk measurable_const))))

lemma meas_disc_dT (P : Params) :
    Measurable (fun y : ℝ × Bool => ENNReal.ofReal (Real.exp (-(P.r * dT P y)))) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((measurable_fst.max measurable_const).div_const _).const_mul P.r).neg)

lemma meas_disc_sT (P : Params) (n : ℕ) :
    Measurable (fun ω : Omega => ENNReal.ofReal (Real.exp (-(P.r * sT P ω n)))) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_sT P n).const_mul P.r).neg)

/-- The discount factor of one inter-arrival time: `E e^{-r Δ} = µ / (µ + r)`. -/
lemma lintegral_disc (P : Params) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-(P.r * dT P y))) ∂(stepLaw P) =
      ENNReal.ofReal (P.mu / (P.mu + P.r)) := by
  have hmu := P.mu_pos
  have hr := P.r_pos
  rw [lintegral_stepLaw P _ (meas_disc_dT P)]
  have h1 : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x)) *
      (ENNReal.ofReal P.p * ENNReal.ofReal (Real.exp (-(P.r * dT P (x, true)))) +
        ENNReal.ofReal (1 - P.p) * ENNReal.ofReal (Real.exp (-(P.r * dT P (x, false))))) =
      ENNReal.ofReal (Real.exp ((-(1 + P.r / P.mu)) * x)) := by
    intro x hx
    have hx' : (0 : ℝ) < x := hx
    simp only [dT, max_eq_left hx'.le]
    rw [← add_mul, ← ENNReal.ofReal_add P.p_pos.le (by linarith [P.p_lt_one])]
    rw [show P.p + (1 - P.p) = 1 by ring, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; field_simp; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi h1]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_exp_mul_Ioi (by have : 0 < P.r / P.mu := div_pos hr hmu; linarith)]
    simp only [mul_zero, Real.exp_zero]
    field_simp
  · exact integrableOn_exp_mul_Ioi (by have : 0 < P.r / P.mu := div_pos hr hmu; linarith) 0
  · exact Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)

lemma lintegral_disc_sT (P : Params) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(P.r * sT P ω n))) ∂(law P) =
      ENNReal.ofReal (P.mu / (P.mu + P.r)) ^ n := by
  induction n with
  | zero => simp [sT]
  | succ n ih =>
    rw [lintegral_law_cons P (meas_disc_sT P (n + 1))]
    have : ∀ y : ℝ × Bool, ∫⁻ ω, ENNReal.ofReal (Real.exp (-(P.r * sT P (consΩ y ω) (n + 1))))
        ∂(law P) = ENNReal.ofReal (Real.exp (-(P.r * dT P y))) *
          ENNReal.ofReal (P.mu / (P.mu + P.r)) ^ n := by
      intro y
      simp only [sT_cons']
      have : ∀ ω, ENNReal.ofReal (Real.exp (-(P.r * (dT P y + sT P ω n)))) =
          ENNReal.ofReal (Real.exp (-(P.r * dT P y))) *
            ENNReal.ofReal (Real.exp (-(P.r * sT P ω n))) := by
        intro ω
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
      simp only [this]
      rw [lintegral_const_mul _ (meas_disc_sT P n), ih]
    simp only [this]
    rw [lintegral_mul_const _ (meas_disc_dT P), lintegral_disc, pow_succ, mul_comm]

/-- `E Σₙ e^{-r T_{n+1}} = µ / r < ∞`. -/
noncomputable def Zsum (P : Params) (ω : Omega) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (Real.exp (-(P.r * sT P ω (n + 1))))

lemma measurable_Zsum (P : Params) : Measurable (Zsum P) :=
  Measurable.ennreal_tsum (fun n => meas_disc_sT P (n + 1))

lemma qdisc_lt_one (P : Params) : P.mu / (P.mu + P.r) < 1 := by
  rw [div_lt_one (by linarith [P.mu_pos, P.r_pos])]; linarith [P.r_pos]

lemma qdisc_lt_one' (P : Params) : ENNReal.ofReal (P.mu / (P.mu + P.r)) < 1 :=
  ENNReal.ofReal_lt_one.mpr (qdisc_lt_one P)

lemma lintegral_Zsum (P : Params) : ∫⁻ ω, Zsum P ω ∂(law P) =
    ENNReal.ofReal (P.mu / (P.mu + P.r)) * (1 - ENNReal.ofReal (P.mu / (P.mu + P.r)))⁻¹ := by
  unfold Zsum
  rw [lintegral_tsum (fun n => (meas_disc_sT P (n + 1)).aemeasurable)]
  simp only [lintegral_disc_sT, pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_comm]

lemma lintegral_Zsum_ne_top (P : Params) : ∫⁻ ω, Zsum P ω ∂(law P) ≠ ⊤ := by
  rw [lintegral_Zsum]
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  apply ENNReal.inv_ne_top.mpr
  exact (tsub_pos_of_lt (qdisc_lt_one' P)).ne'

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/OneStage.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-- The agent's payoff from the first stage of a tenure contract started at `w`, under an
effort schedule `e` used until the first arrival `T = nextArrival P e 0 ε`, with an (averaged)
jump value `J`: the shirking benefit up to `min θ T` and, if the first arrival comes no later than
`θ`, the discounted value `e^{-rT} (W(T) + J)`. -/
noncomputable def oneStage (P : Params) (e : ℝ → Bool) (wbar w J : ℝ) (ε : ℝ) : ℝ≥0∞ :=
  (∫⁻ t in employed (min (hitZero P wbar w 0) (nextArrival P e 0 ε)),
      if e t then 0 else ENNReal.ofReal (Real.exp (-(P.r * t)) * P.c)) +
  (if nextArrival P e 0 ε ≤ hitZero P wbar w 0 ∧ nextArrival P e 0 ε ≠ ⊤ then
      ENNReal.ofReal (Real.exp (-(P.r * (nextArrival P e 0 ε).toReal)) *
        (flow P wbar w 0 (nextArrival P e 0 ε).toReal + J)) else 0)


noncomputable def indE (e : ℝ → Bool) (s : ℝ) : ℝ := if e s then 1 else 0
noncomputable def cumE (e : ℝ → Bool) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, indE e s
noncomputable def survE (P : Params) (e : ℝ → Bool) (t : ℝ) : ℝ := Real.exp (-(P.mu * cumE e t))

lemma indE_nonneg (e : ℝ → Bool) (s : ℝ) : 0 ≤ indE e s := by unfold indE; split_ifs <;> norm_num
lemma indE_le_one (e : ℝ → Bool) (s : ℝ) : indE e s ≤ 1 := by unfold indE; split_ifs <;> norm_num
lemma norm_indE_le (e : ℝ → Bool) (s : ℝ) : ‖indE e s‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (indE_nonneg e s)]; exact indE_le_one e s

lemma measurable_indE (e : ℝ → Bool) (he : Measurable e) : Measurable (indE e) :=
  (measurable_of_countable (fun b : Bool => if b then (1:ℝ) else 0)).comp he

lemma intervalIntegrable_indE (e : ℝ → Bool) (he : Measurable e) (a b : ℝ) :
    IntervalIntegrable (indE e) volume a b :=
  (intervalIntegrable_const (c := (1:ℝ))).mono_fun (measurable_indE e he).aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa using norm_indE_le e x))

lemma integral_indE_le (e : ℝ → Bool) (a t : ℝ) (h : a ≤ t) :
    ∫ s in a..t, indE e s ≤ t - a := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t) (C := 1)
    (f := indE e) (fun x _ => norm_indE_le e x)
  rw [abs_of_nonneg (by linarith), one_mul] at this
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)

lemma cumE_sub (e : ℝ → Bool) (he : Measurable e) (x t : ℝ) :
    cumE e t - cumE e x = ∫ s in x..t, indE e s := by
  unfold cumE
  exact intervalIntegral.integral_interval_sub_left (intervalIntegrable_indE e he _ _)
    (intervalIntegrable_indE e he _ _)

lemma cumE_lip (e : ℝ → Bool) (he : Measurable e) (x y : ℝ) :
    |cumE e x - cumE e y| ≤ |x - y| := by
  rw [cumE_sub e he]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 1)
    (f := indE e) (fun x _ => norm_indE_le e x)
  simpa [Real.norm_eq_abs] using this

lemma cumE_mono (e : ℝ → Bool) (he : Measurable e) {x t : ℝ} (h : x ≤ t) :
    cumE e x ≤ cumE e t := by
  have : 0 ≤ cumE e t - cumE e x := by
    rw [cumE_sub e he]
    exact intervalIntegral.integral_nonneg h (fun u _ => indE_nonneg e u)
  linarith

lemma cumE_nonneg (e : ℝ → Bool) (he : Measurable e) {x : ℝ} (h : 0 ≤ x) : 0 ≤ cumE e x := by
  have := cumE_mono e he h
  simpa [cumE] using this

lemma cumE_le_add (e : ℝ → Bool) (he : Measurable e) (x t : ℝ) :
    cumE e t ≤ cumE e x + max (t - x) 0 := by
  rcases le_total t x with h | h
  · have := cumE_mono e he h
    linarith [le_max_right (t - x) 0]
  · have h1 := cumE_sub e he x t
    have h2 := integral_indE_le e x t h
    linarith [le_max_left (t - x) 0]

lemma continuous_cumE (e : ℝ → Bool) (he : Measurable e) : Continuous (cumE e) := by
  have : LipschitzWith 1 (cumE e) := LipschitzWith.of_dist_le_mul fun x y => by
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]; exact cumE_lip e he x y
  exact this.continuous

lemma nextArrival_zero_eq (P : Params) (e : ℝ → Bool) (ε : ℝ) :
    nextArrival P e 0 ε =
      ⨅ (t : ℝ) (_ : 0 ≤ t ∧ ε ≤ P.mu * cumE e t), ENNReal.ofReal t := rfl

lemma nextArrival_le_iff (P : Params) (e : ℝ → Bool) (he : Measurable e) (ε x : ℝ)
    (hx : 0 ≤ x) : nextArrival P e 0 ε ≤ ENNReal.ofReal x ↔ ε ≤ P.mu * cumE e x := by
  have hmu := P.mu_pos
  rw [nextArrival_zero_eq]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    set δ := (ε - P.mu * cumE e x) / P.mu with hδ
    have hδpos : 0 < δ := div_pos (by linarith) hmu
    have hge : ENNReal.ofReal (x + δ) ≤
        ⨅ (t : ℝ) (_ : 0 ≤ t ∧ ε ≤ P.mu * cumE e t), ENNReal.ofReal t := by
      refine le_iInf₂ (fun t ht => ENNReal.ofReal_le_ofReal ?_)
      have h1 := cumE_le_add e he x t
      have h2 : ε ≤ P.mu * (cumE e x + max (t - x) 0) :=
        ht.2.trans (mul_le_mul_of_nonneg_left h1 hmu.le)
      have h3 : δ ≤ max (t - x) 0 := by
        rw [hδ, div_le_iff₀ hmu]; nlinarith
      rcases le_total (t - x) 0 with h4 | h4
      · rw [max_eq_right h4] at h3; linarith
      · rw [max_eq_left h4] at h3; linarith
    have := (hge.trans h)
    rw [ENNReal.ofReal_le_ofReal_iff hx] at this
    linarith
  · intro h
    exact iInf₂_le x ⟨hx, h⟩

/-- Lower bound for the next arrival: the clock runs at most at rate `µ`. -/
theorem nextArrival_ge (P : Params) (e : ℝ → Bool) (a ε : ℝ) :
    ENNReal.ofReal (a + max ε 0 / P.mu) ≤ nextArrival P e a ε := by
  unfold nextArrival
  refine le_iInf₂ (fun t ht => ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨hat, hε⟩ := ht
  have hmu := P.mu_pos
  have hb := integral_indE_le e a t hat
  have hb' : ∫ s in a..t, (if e s then (1:ℝ) else 0) ≤ t - a := hb
  have : max ε 0 ≤ (t - a) * P.mu :=
    max_le (by nlinarith) (by nlinarith)
  have := (div_le_iff₀ hmu).mpr this
  linarith

theorem measurable_nextArrival_zero (P : Params) (e : ℝ → Bool) (he : Measurable e) :
    Measurable (fun ε => nextArrival P e 0 ε) := by
  apply measurable_of_Iic
  intro y
  by_cases hy : y = ⊤
  · subst hy; simp
  · have hy' : y = ENNReal.ofReal y.toReal := (ENNReal.ofReal_toReal hy).symm
    have : (fun ε => nextArrival P e 0 ε) ⁻¹' Iic y = Iic (P.mu * cumE e y.toReal) := by
      ext ε
      simp only [mem_preimage, mem_Iic]
      conv_lhs => rw [hy']
      exact nextArrival_le_iff P e he ε _ ENNReal.toReal_nonneg
    rw [this]; exact measurableSet_Iic

lemma exp_neg_sub_le (a a' : ℝ) (ha : 0 ≤ a) :
    Real.exp (-a) - Real.exp (-a') ≤ |a - a'| := by
  rcases le_total a a' with h | h
  · have hE : Real.exp (-a') = Real.exp (-a) * Real.exp (-(a' - a)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hE]
    have h1 := Real.add_one_le_exp (-(a' - a))
    have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 : Real.exp (-(a' - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h4 : 0 < Real.exp (-a) := Real.exp_pos _
    calc Real.exp (-a) - Real.exp (-a) * Real.exp (-(a' - a))
        = Real.exp (-a) * (1 - Real.exp (-(a' - a))) := by ring
      _ ≤ 1 * (a' - a) := mul_le_mul h2 (by linarith) (by linarith) zero_le_one
      _ ≤ |a - a'| := by rw [one_mul, abs_sub_comm]; exact le_abs_self _
  · have : Real.exp (-a) ≤ Real.exp (-a') := Real.exp_le_exp.mpr (by linarith)
    linarith [abs_nonneg (a - a')]

lemma survE_lip (P : Params) (e : ℝ → Bool) (he : Measurable e) (x y : ℝ) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : |survE P e x - survE P e y| ≤ P.mu * |x - y| := by
  have hmu := P.mu_pos
  have hl := cumE_lip e he x y
  have hcx := cumE_nonneg e he hx
  have hcy := cumE_nonneg e he hy
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      survE P e u - survE P e v ≤ P.mu * |cumE e u - cumE e v| := by
    intro u v hu hv
    have := exp_neg_sub_le (P.mu * cumE e u) (P.mu * cumE e v)
      (mul_nonneg hmu.le (cumE_nonneg e he hu))
    rw [← mul_sub, abs_mul, abs_of_pos hmu] at this
    exact this
  rw [abs_sub_le_iff]
  constructor
  · exact (key x y hx hy).trans (mul_le_mul_of_nonneg_left hl hmu.le)
  · have := key y x hy hx
    rw [abs_sub_comm] at this
    exact this.trans (mul_le_mul_of_nonneg_left hl hmu.le)

lemma survE_zero (P : Params) (e : ℝ → Bool) : survE P e 0 = 1 := by
  simp [survE, cumE]

lemma survE_nonneg (P : Params) (e : ℝ → Bool) (t : ℝ) : 0 ≤ survE P e t := (Real.exp_pos _).le

lemma continuous_survE (P : Params) (e : ℝ → Bool) (he : Measurable e) :
    Continuous (survE P e) := by
  unfold survE
  exact Real.continuous_exp.comp ((continuous_cumE e he).const_mul _).neg

lemma integral_surv (P : Params) (e : ℝ → Bool) (he : Measurable e) (b : ℝ) (hb : 0 ≤ b) :
    ∫ t in (0 : ℝ)..b, P.mu * indE e t * survE P e t = 1 - survE P e b := by
  have hmu := P.mu_pos
  have hlip : LipschitzOnWith (Real.toNNReal P.mu) (survE P e) (uIcc 0 b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [uIcc_of_le hb] at hx hy
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hmu.le]
    exact survE_lip P e he x y hx.1 hy.1
  have hac := hlip.absolutelyContinuousOnInterval
  have hftc := hac.integral_deriv_eq_sub
  have hA := (intervalIntegrable_indE e he 0 b).ae_hasDerivAt_integral
  have hcongr : ∫ x in (0 : ℝ)..b, deriv (survE P e) x =
      ∫ x in (0 : ℝ)..b, -(P.mu * indE e x * survE P e x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hA] with x hx hxI
    have hxI' : x ∈ uIcc 0 b := uIoc_subset_uIcc hxI
    have hd := hx hxI' 0 (by simp [uIcc_of_le hb, hb])
    have hS : HasDerivAt (survE P e) (Real.exp (-(P.mu * cumE e x)) * (-(P.mu * indE e x))) x :=
      ((hd.const_mul P.mu).neg).exp
    rw [hS.deriv]; unfold survE; ring
  rw [hcongr, intervalIntegral.integral_neg, survE_zero] at hftc
  linarith

lemma lintegral_surv (P : Params) (e : ℝ → Bool) (he : Measurable e) (b : ℝ) (hb : 0 ≤ b) :
    ∫⁻ t in Icc 0 b, ENNReal.ofReal (P.mu * indE e t * survE P e t) =
      ENNReal.ofReal (1 - survE P e b) := by
  have hmu := P.mu_pos
  have hmeas : Measurable (fun t => P.mu * indE e t * survE P e t) :=
    (measurable_const.mul (measurable_indE e he)).mul (continuous_survE P e he).measurable
  have hint : IntegrableOn (fun t => P.mu * indE e t * survE P e t) (Icc 0 b) := by
    refine IntegrableOn.of_bound (by simp) hmeas.aestronglyMeasurable P.mu
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall (fun t ht => ?_)))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hmu.le (indE_nonneg e t))
      (survE_nonneg P e t))]
    have h1 := indE_le_one e t
    have h0 := indE_nonneg e t
    have h2 : survE P e t ≤ 1 := by
      unfold survE
      exact Real.exp_le_one_iff.mpr (by nlinarith [cumE_nonneg e he ht.1])
    have h3 := survE_nonneg P e t
    calc P.mu * indE e t * survE P e t ≤ P.mu * 1 * 1 := by gcongr
      _ = P.mu := by ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (fun t => mul_nonneg (mul_nonneg hmu.le (indE_nonneg e t)) (survE_nonneg P e t)))]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb, integral_surv P e he b hb]

lemma expOne_Iic (a : ℝ) (ha : 0 ≤ a) :
    expMeasure 1 (Iic a) = ENNReal.ofReal (1 - Real.exp (-a)) := by
  rw [← ofReal_cdf, cdf_expMeasure_eq one_pos, if_pos ha, one_mul]

lemma expOne_Ioi (a : ℝ) (ha : 0 ≤ a) :
    expMeasure 1 (Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, expOne_Iic a ha]
  have h : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
  congr 1; ring

lemma measurableSet_employed' (τ : ℝ≥0∞) : MeasurableSet (employed τ) := by
  unfold employed
  exact (measurableSet_le measurable_const measurable_id).inter
    (measurableSet_le ENNReal.measurable_ofReal measurable_const)

lemma exp_tail (P : Params) (u : ℝ) :
    ∫⁻ s in Ioi u, ENNReal.ofReal (P.r * Real.exp (-(P.r * s))) =
      ENNReal.ofReal (Real.exp (-(P.r * u))) := by
  have hr := P.r_pos
  have hint : IntegrableOn (fun s => P.r * Real.exp (-(P.r * s))) (Ioi u) := by
    have hf : (fun s => P.r * Real.exp (-(P.r * s))) = (fun s => P.r * Real.exp (-P.r * s)) := by
      funext s; ring_nf
    rw [hf]; exact (exp_neg_integrableOn_Ioi u hr).const_mul P.r
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (fun s => mul_nonneg hr.le (Real.exp_pos _).le))]
  rw [integral_const_mul]
  have h := integral_exp_mul_Ioi (a := -P.r) (by linarith) u
  simp only [neg_mul] at h
  rw [h]
  congr 1
  field_simp

lemma exp_tail_Ici (P : Params) (u : ℝ) :
    ∫⁻ s in Ici u, ENNReal.ofReal (P.r * Real.exp (-(P.r * s))) =
      ENNReal.ofReal (Real.exp (-(P.r * u))) := by
  rw [← setLIntegral_congr Ioi_ae_eq_Ici, exp_tail]

noncomputable def bfun (θ : ℝ≥0∞) (s : ℝ) : ℝ := (min (ENNReal.ofReal s) θ).toReal

lemma measurable_bfun (θ : ℝ≥0∞) : Measurable (bfun θ) :=
  (ENNReal.measurable_ofReal.min measurable_const).ennreal_toReal

lemma bfun_nonneg (θ : ℝ≥0∞) (s : ℝ) : 0 ≤ bfun θ s := ENNReal.toReal_nonneg

lemma ofReal_bfun (θ : ℝ≥0∞) (s : ℝ) :
    ENNReal.ofReal (bfun θ s) = min (ENNReal.ofReal s) θ :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _))

lemma bfun_le (θ : ℝ≥0∞) (s : ℝ) (hs : 0 ≤ s) : bfun θ s ≤ s := by
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left (ENNReal.ofReal s) θ)
  rwa [ENNReal.toReal_ofReal hs] at this

noncomputable def Yf (P : Params) (e : ℝ → Bool) (θ : ℝ≥0∞) (ε : ℝ) : ℝ≥0∞ :=
  if nextArrival P e 0 ε ≤ θ ∧ nextArrival P e 0 ε ≠ ⊤ then
    ENNReal.ofReal (Real.exp (-(P.r * (nextArrival P e 0 ε).toReal))) else 0

noncomputable def Xf (P : Params) (e : ℝ → Bool) (θ : ℝ≥0∞) (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in employed (min θ (nextArrival P e 0 ε)),
    ENNReal.ofReal (Real.exp (-(P.r * t)) * indE e t)

noncomputable def phiE (P : Params) (e : ℝ → Bool) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (P.mu * indE e t * survE P e t)

lemma measurable_phiE (P : Params) (e : ℝ → Bool) (he : Measurable e) :
    Measurable (phiE P e) :=
  ENNReal.measurable_ofReal.comp
    ((measurable_const.mul (measurable_indE e he)).mul (continuous_survE P e he).measurable)

lemma K1 (P : Params) (e : ℝ → Bool) (he : Measurable e) (θ : ℝ≥0∞) :
    ∫⁻ ε, Yf P e θ ε ∂(expMeasure 1) ≤
      ∫⁻ s in Ioi 0, ENNReal.ofReal (P.r * Real.exp (-(P.r * s))) *
        ENNReal.ofReal (1 - survE P e (bfun θ s)) := by
  set H : ℝ → ℝ → ℝ≥0∞ := fun ε s => ENNReal.ofReal (P.r * Real.exp (-(P.r * s))) *
    (if ε ≤ P.mu * cumE e (bfun θ s) then 1 else 0) with hH
  have hpt : ∀ ε, Yf P e θ ε ≤ ∫⁻ s in Ioi 0, H ε s := by
    intro ε
    unfold Yf
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      have hu : 0 ≤ (nextArrival P e 0 ε).toReal := ENNReal.toReal_nonneg
      have hTu : nextArrival P e 0 ε = ENNReal.ofReal (nextArrival P e 0 ε).toReal :=
        (ENNReal.ofReal_toReal h2).symm
      rw [← exp_tail]
      refine (setLIntegral_mono' measurableSet_Ioi (fun s hs => ?_)).trans
        (lintegral_mono_set (Ioi_subset_Ioi hu))
      have hle : ε ≤ P.mu * cumE e (bfun θ s) := by
        rw [← nextArrival_le_iff P e he ε _ (bfun_nonneg θ s), ofReal_bfun]
        refine le_min ?_ h1
        rw [hTu]; exact ENNReal.ofReal_le_ofReal (le_of_lt hs)
      simp only [hH, if_pos hle, mul_one, le_refl]
    · exact zero_le
  have hmeas : Measurable (Function.uncurry H) := by
    refine (ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul measurable_snd).neg))).mul ?_
    refine Measurable.ite (measurableSet_le measurable_fst ?_) measurable_const measurable_const
    exact ((continuous_cumE e he).measurable.comp ((measurable_bfun θ).comp measurable_snd)).const_mul _
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_lintegral_swap (μ := expMeasure 1) (ν := volume.restrict (Ioi 0))
          hmeas.aemeasurable]
  calc _ = _ := rfl
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
        simp only [hH]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have : (fun ε : ℝ => if ε ≤ P.mu * cumE e (bfun θ s) then (1 : ℝ≥0∞) else 0) =
            (Iic (P.mu * cumE e (bfun θ s))).indicator 1 := by
          funext ε; simp [Set.indicator_apply]
        rw [this, lintegral_indicator_one measurableSet_Iic,
          expOne_Iic _ (mul_nonneg P.mu_pos.le (cumE_nonneg e he (bfun_nonneg θ s)))]
        rfl

lemma K2 (P : Params) (e : ℝ → Bool) (he : Measurable e) (θ : ℝ≥0∞) :
    ∫⁻ s in Ioi 0, ENNReal.ofReal (P.r * Real.exp (-(P.r * s))) *
        ENNReal.ofReal (1 - survE P e (bfun θ s)) ≤
      ∫⁻ t in employed θ, phiE P e t * ENNReal.ofReal (Real.exp (-(P.r * t))) := by
  set G : ℝ → ℝ → ℝ≥0∞ := fun s t => if 0 ≤ t ∧ t ≤ bfun θ s then
    ENNReal.ofReal (P.r * Real.exp (-(P.r * s))) * phiE P e t else 0 with hG
  have h1 : ∀ s ∈ Ioi (0 : ℝ), ENNReal.ofReal (P.r * Real.exp (-(P.r * s))) *
        ENNReal.ofReal (1 - survE P e (bfun θ s)) = ∫⁻ t, G s t := by
    intro s _
    rw [← lintegral_surv P e he _ (bfun_nonneg θ s), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_Icc]
    congr 1; funext t
    simp only [hG, Set.indicator_apply, mem_Icc, phiE]
  have hmeas : Measurable (Function.uncurry G) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd ((measurable_bfun θ).comp measurable_fst))
    · exact (ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul measurable_fst).neg))).mul ((measurable_phiE P e he).comp measurable_snd)
  rw [setLIntegral_congr_fun measurableSet_Ioi h1]
  rw [lintegral_lintegral_swap (μ := volume.restrict (Ioi 0)) (ν := volume) hmeas.aemeasurable]
  rw [← lintegral_indicator (measurableSet_employed' θ)]
  refine lintegral_mono (fun t => ?_)
  by_cases ht : t ∈ employed θ
  · rw [Set.indicator_of_mem ht]
    calc ∫⁻ s in Ioi 0, G s t
        ≤ ∫⁻ s in Ioi 0, (Ici t).indicator
            (fun s => ENNReal.ofReal (P.r * Real.exp (-(P.r * s))) * phiE P e t) s := by
          refine setLIntegral_mono' measurableSet_Ioi (fun s hs => ?_)
          simp only [hG]
          split_ifs with h
          · rw [Set.indicator_of_mem (show s ∈ Ici t from h.2.trans (bfun_le θ s (le_of_lt hs)))]
          · exact zero_le
      _ ≤ ∫⁻ s, (Ici t).indicator
            (fun s => ENNReal.ofReal (P.r * Real.exp (-(P.r * s))) * phiE P e t) s :=
          setLIntegral_le_lintegral _ _
      _ = phiE P e t * ENNReal.ofReal (Real.exp (-(P.r * t))) := by
          rw [lintegral_indicator measurableSet_Ici, lintegral_mul_const' (phiE P e t) _ ENNReal.ofReal_ne_top,
            exp_tail_Ici, mul_comm]
  · rw [Set.indicator_of_notMem ht]
    refine (lintegral_mono (fun s => ?_)).trans (le_of_eq (lintegral_zero))
    simp only [hG]
    split_ifs with h
    · exfalso; apply ht
      refine ⟨h.1, ?_⟩
      calc ENNReal.ofReal t ≤ ENNReal.ofReal (bfun θ s) := ENNReal.ofReal_le_ofReal h.2
        _ = min (ENNReal.ofReal s) θ := ofReal_bfun θ s
        _ ≤ θ := min_le_right _ _
    · exact le_rfl

lemma K3 (P : Params) (e : ℝ → Bool) (he : Measurable e) (θ : ℝ≥0∞) :
    ∫⁻ t in employed θ, phiE P e t * ENNReal.ofReal (Real.exp (-(P.r * t))) ≤
      ENNReal.ofReal P.mu * ∫⁻ ε, Xf P e θ ε ∂(expMeasure 1) := by
  have hmu := P.mu_pos
  have hT := measurable_nextArrival_zero P e he
  set g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-(P.r * t)) * indE e t) with hg
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul (measurable_indE e he))
  set K : ℝ → ℝ → ℝ≥0∞ := fun ε t =>
    if 0 ≤ t ∧ ENNReal.ofReal t ≤ min θ (nextArrival P e 0 ε) then g t else 0 with hK
  have hX : ∀ ε, Xf P e θ ε = ∫⁻ t, K ε t := by
    intro ε
    unfold Xf
    rw [← lintegral_indicator (measurableSet_employed' _)]
    congr 1; funext t
    simp only [hK, Set.indicator_apply, employed, Set.mem_ofPred_eq, hg]
  have hmeas : Measurable (Function.uncurry K) := by
    refine Measurable.ite ?_ (hgm.comp measurable_snd) measurable_const
    exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le (ENNReal.measurable_ofReal.comp measurable_snd)
        (measurable_const.min (hT.comp measurable_fst)))
  simp_rw [hX]
  rw [lintegral_lintegral_swap (μ := expMeasure 1) (ν := volume) hmeas.aemeasurable]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator (measurableSet_employed' θ)]
  refine lintegral_mono (fun t => ?_)
  by_cases ht : t ∈ employed θ
  · rw [Set.indicator_of_mem ht]
    have hlow : g t * ENNReal.ofReal (survE P e t) ≤ ∫⁻ ε, K ε t ∂(expMeasure 1) := by
      have hS : expMeasure 1 (Ioi (P.mu * cumE e t)) = ENNReal.ofReal (survE P e t) :=
        expOne_Ioi _ (mul_nonneg hmu.le (cumE_nonneg e he ht.1))
      rw [← hS, ← lintegral_indicator_const measurableSet_Ioi]
      refine lintegral_mono (fun ε => ?_)
      by_cases hε : ε ∈ Ioi (P.mu * cumE e t)
      · rw [Set.indicator_of_mem hε]
        have hle : ENNReal.ofReal t ≤ min θ (nextArrival P e 0 ε) := by
          refine le_min ht.2 ?_
          by_contra hc
          push Not at hc
          have := (nextArrival_le_iff P e he ε t ht.1).mp hc.le
          exact absurd hε (not_lt.mpr this)
        simp only [hK, if_pos (And.intro ht.1 hle), le_refl]
      · rw [Set.indicator_of_notMem hε]; exact zero_le
    calc phiE P e t * ENNReal.ofReal (Real.exp (-(P.r * t)))
        = ENNReal.ofReal P.mu * (g t * ENNReal.ofReal (survE P e t)) := by
          simp only [phiE, hg]
          rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hmu.le (indE_nonneg e t))
              (survE_nonneg P e t)),
            ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (indE_nonneg e t)),
            ← ENNReal.ofReal_mul hmu.le]
          congr 1; ring
      _ ≤ ENNReal.ofReal P.mu * ∫⁻ ε, K ε t ∂(expMeasure 1) := by gcongr
  · rw [Set.indicator_of_notMem ht]; exact zero_le

lemma integral_exp_neg_const_mul' (a T : ℝ) (ha : 0 < a) :
    ∫ t in (0 : ℝ)..T, Real.exp (-(a * t)) = (1 - Real.exp (-(a * T))) / a := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) T, HasDerivAt (fun t => -(1 / a) * Real.exp (-(a * t)))
      (Real.exp (-(a * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun t => -(a * t)) (-(a * 1)) x := ((hasDerivAt_id x).const_mul a).neg
    refine ((h1.exp).const_mul (-(1 / a))).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun t => Real.exp (-(a * t)))).intervalIntegrable _ _)]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  field_simp; ring

lemma Qfin (P : Params) (K x : ℝ) (hK : 0 ≤ K) (hx : 0 ≤ x) :
    ∫⁻ t in employed (ENNReal.ofReal x), ENNReal.ofReal (K * Real.exp (-(P.r * t))) =
      ENNReal.ofReal (K * (1 - Real.exp (-(P.r * x))) / P.r) := by
  have hE : employed (ENNReal.ofReal x) = Icc 0 x := by
    ext t
    simp only [employed, Set.mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨h0, (ENNReal.ofReal_le_ofReal_iff hx).mp h1⟩
    · rintro ⟨h0, h1⟩; exact ⟨h0, ENNReal.ofReal_le_ofReal h1⟩
  rw [hE, ← ofReal_integral_eq_lintegral_ofReal
    ((by fun_prop : Continuous (fun t => K * Real.exp (-(P.r * t)))).integrableOn_Icc)
    (ae_of_all _ (fun t => mul_nonneg hK (Real.exp_pos _).le))]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_const_mul, integral_exp_neg_const_mul' _ _ P.r_pos]
  congr 1; ring

lemma Qtop (P : Params) (K : ℝ) (hK : 0 ≤ K) :
    ∫⁻ t in employed ⊤, ENNReal.ofReal (K * Real.exp (-(P.r * t))) =
      ENNReal.ofReal (K / P.r) := by
  have hr := P.r_pos
  have hE : employed ⊤ = Ici 0 := by
    ext t; simp [employed]
  rw [hE, ← setLIntegral_congr Ioi_ae_eq_Ici]
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun t => ENNReal.ofReal (K / P.r) *
    ENNReal.ofReal (P.r * Real.exp (-(P.r * t)))) (fun t _ => by
      show _ = ENNReal.ofReal (K / P.r) * ENNReal.ofReal (P.r * Real.exp (-(P.r * t)))
      rw [← ENNReal.ofReal_mul (div_nonneg hK hr.le)]; congr 1; field_simp)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, exp_tail]
  simp

lemma flow_nonneg_of_le (P : Params) (wbar w u : ℝ) (hw0 : 0 ≤ w) (hww : w ≤ wbar)
    (hu0 : 0 ≤ u) (hu : ENNReal.ofReal u ≤ hitZero P wbar w 0) : 0 ≤ flow P wbar w 0 u := by
  have hr := P.r_pos
  simp only [flow, sub_zero]
  unfold hitZero at hu
  split_ifs at hu with h1 h2
  · have : u = 0 := by
      have := (ENNReal.ofReal_le_ofReal_iff le_rfl).mp hu; linarith
    subst this; simp; linarith
  · have : w = wbar := le_antisymm hww h2
    subst this; simpa using hw0
  · push Not at h1 h2
    have hL : 0 ≤ Real.log (wbar / (wbar - w)) := by
      apply Real.log_nonneg; rw [le_div_iff₀ (by linarith)]; linarith
    have hu' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hu
    have h3 : Real.exp (P.r * u) ≤ wbar / (wbar - w) := by
      rw [← Real.exp_log (show 0 < wbar / (wbar - w) from div_pos (by linarith) (by linarith))]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hu' hr.le
      rw [zero_add, mul_div_cancel₀ _ hr.ne'] at this
      exact this
    rw [le_div_iff₀ (by linarith)] at h3
    nlinarith

lemma Qtheta (P : Params) (wbar w J : ℝ) (hw0 : 0 ≤ w) (hww : w ≤ wbar) (hJ : 0 ≤ J)
    (hpk : P.r * wbar = P.mu * J) (hwb : 0 < wbar) :
    ∫⁻ t in employed (hitZero P wbar w 0), ENNReal.ofReal (P.mu * J * Real.exp (-(P.r * t))) ≤
      ENNReal.ofReal w := by
  have hr := P.r_pos
  have hmu := P.mu_pos
  have hK : 0 ≤ P.mu * J := mul_nonneg hmu.le hJ
  unfold hitZero
  split_ifs with h1 h2
  · rw [Qfin P _ 0 hK le_rfl]; simp
  · rw [Qtop P _ hK, ← hpk, mul_div_cancel_left₀ _ hr.ne']
    exact ENNReal.ofReal_le_ofReal (le_antisymm hww h2 ▸ le_rfl)
  · push Not at h1 h2
    have hL : 0 ≤ Real.log (wbar / (wbar - w)) := by
      apply Real.log_nonneg; rw [le_div_iff₀ (by linarith)]; linarith
    rw [Qfin P _ _ hK (by positivity)]
    apply le_of_eq; congr 1
    have h3 : Real.exp (-(P.r * (0 + Real.log (wbar / (wbar - w)) / P.r))) = (wbar - w) / wbar := by
      rw [zero_add, mul_div_cancel₀ _ hr.ne', Real.exp_neg,
        Real.exp_log (div_pos hwb (by linarith))]
      field_simp
    rw [h3, ← hpk]
    field_simp
    ring

lemma pathwise (P : Params) (e : ℝ → Bool) (wbar w J : ℝ)
    (hw0 : 0 ≤ w) (hww : w ≤ wbar) (hJ : 0 ≤ J) (hpk : P.r * wbar = P.mu * J)
    (hc : P.c ≤ P.mu * J) (hwb : 0 < wbar) (ε : ℝ) :
    oneStage P e wbar w J ε + ENNReal.ofReal (P.mu * J) * Xf P e (hitZero P wbar w 0) ε ≤
      ENNReal.ofReal w + ENNReal.ofReal J * Yf P e (hitZero P wbar w 0) ε := by
  have hr := P.r_pos
  have hmu := P.mu_pos
  have hK : 0 ≤ P.mu * J := mul_nonneg hmu.le hJ
  set θ := hitZero P wbar w 0 with hθ
  set T := nextArrival P e 0 ε with hT
  have hSX : (∫⁻ t in employed (min θ T),
      if e t then 0 else ENNReal.ofReal (Real.exp (-(P.r * t)) * P.c)) +
      ENNReal.ofReal (P.mu * J) * Xf P e θ ε ≤
      ∫⁻ t in employed (min θ T), ENNReal.ofReal (P.mu * J * Real.exp (-(P.r * t))) := by
    unfold Xf
    rw [← hT, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (le_lintegral_add _ _).trans (lintegral_mono (fun t => ?_))
    unfold indE
    by_cases h : e t = true
    · rw [if_pos h, if_pos h, zero_add, mul_one, ← ENNReal.ofReal_mul hK]
    · rw [if_neg h, if_neg h, mul_zero, ENNReal.ofReal_zero, mul_zero, add_zero]
      apply ENNReal.ofReal_le_ofReal
      have := Real.exp_pos (-(P.r * t))
      nlinarith
  have hsplit : oneStage P e wbar w J ε + ENNReal.ofReal (P.mu * J) * Xf P e θ ε =
      ((∫⁻ t in employed (min θ T),
        if e t then 0 else ENNReal.ofReal (Real.exp (-(P.r * t)) * P.c)) +
        ENNReal.ofReal (P.mu * J) * Xf P e θ ε) +
      (if T ≤ θ ∧ T ≠ ⊤ then
        ENNReal.ofReal (Real.exp (-(P.r * T.toReal)) * (flow P wbar w 0 T.toReal + J)) else 0) := by
    unfold oneStage; rw [← hθ, ← hT]; ring
  rw [hsplit]
  refine (add_le_add_left hSX _).trans ?_
  unfold Yf
  rw [← hT]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    set u := T.toReal with hu
    have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
    have hTu : T = ENNReal.ofReal u := (ENNReal.ofReal_toReal h2).symm
    have hm : min θ T = ENNReal.ofReal u := by rw [min_eq_right h1, hTu]
    rw [hm, Qfin P _ u hK hu0]
    have hW := flow_nonneg_of_le P wbar w u hw0 hww hu0 (hTu ▸ h1)
    have hE1 : Real.exp (-(P.r * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hEp := Real.exp_pos (-(P.r * u))
    rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg hK (by linarith)) hr.le)
        (mul_nonneg hEp.le (by linarith)),
      ← ENNReal.ofReal_mul hJ, ← ENNReal.ofReal_add hw0 (mul_nonneg hJ hEp.le)]
    apply ENNReal.ofReal_le_ofReal
    have hEX : Real.exp (-(P.r * u)) * Real.exp (P.r * u) = 1 := by
      rw [← Real.exp_add]; simp
    have h' : P.mu * J * (1 - Real.exp (-(P.r * u))) / P.r = wbar * (1 - Real.exp (-(P.r * u))) := by
      rw [← hpk]; field_simp
    rw [h', flow, sub_zero]
    apply le_of_eq
    linear_combination (-(wbar - w)) * hEX
  · have hm : min θ T = θ := by
      apply min_eq_left
      by_cases h1 : T ≤ θ
      · have : T = ⊤ := by
          by_contra h2; exact h ⟨h1, h2⟩
        rw [this]; exact le_top
      · exact (not_le.mp h1).le
    rw [hm, add_zero, mul_zero, add_zero]
    exact Qtheta P wbar w J hw0 hww hJ hpk hwb

/-- The one-stage inequality behind incentive compatibility of tenure contracts. -/
theorem one_stage (P : Params) (e : ℝ → Bool) (he : Measurable e) (wbar w J : ℝ)
    (hw0 : 0 ≤ w) (hww : w ≤ wbar) (hJ : 0 ≤ J) (hpk : P.r * wbar = P.mu * J)
    (hc : P.c ≤ P.mu * J) :
    ∫⁻ ε, oneStage P e wbar w J ε ∂(expMeasure 1) ≤ ENNReal.ofReal w := by
  have hr := P.r_pos
  have hmu := P.mu_pos
  have hwb : 0 < wbar := by
    have := P.c_pos
    have : 0 < P.r * wbar := by linarith
    exact pos_of_mul_pos_right this hr.le
  set θ := hitZero P wbar w 0 with hθ
  have hXfin : ∫⁻ ε, Xf P e θ ε ∂(expMeasure 1) ≠ ⊤ := by
    have hb : ∀ ε, Xf P e θ ε ≤ ENNReal.ofReal (1 / P.r) := by
      intro ε
      unfold Xf
      calc ∫⁻ t in employed (min θ (nextArrival P e 0 ε)),
            ENNReal.ofReal (Real.exp (-(P.r * t)) * indE e t)
          ≤ ∫⁻ t in employed ⊤, ENNReal.ofReal (1 * Real.exp (-(P.r * t))) := by
            refine (lintegral_mono_set (fun t (ht : t ∈ employed _) =>
              (⟨ht.1, le_top⟩ : t ∈ employed ⊤))).trans
              (lintegral_mono (fun t => ENNReal.ofReal_le_ofReal ?_))
            have := indE_le_one e t
            have := Real.exp_pos (-(P.r * t))
            nlinarith
        _ = ENNReal.ofReal (1 / P.r) := Qtop P 1 zero_le_one
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hb)
    rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top
  have hK : ∫⁻ ε, Yf P e θ ε ∂(expMeasure 1) ≤
      ENNReal.ofReal P.mu * ∫⁻ ε, Xf P e θ ε ∂(expMeasure 1) :=
    (K1 P e he θ).trans ((K2 P e he θ).trans (K3 P e he θ))
  have key : ∫⁻ ε, oneStage P e wbar w J ε ∂(expMeasure 1) +
      ENNReal.ofReal (P.mu * J) * ∫⁻ ε, Xf P e θ ε ∂(expMeasure 1) ≤
      ENNReal.ofReal w + ENNReal.ofReal (P.mu * J) * ∫⁻ ε, Xf P e θ ε ∂(expMeasure 1) := by
    calc ∫⁻ ε, oneStage P e wbar w J ε ∂(expMeasure 1) +
          ENNReal.ofReal (P.mu * J) * ∫⁻ ε, Xf P e θ ε ∂(expMeasure 1)
        = ∫⁻ ε, oneStage P e wbar w J ε ∂(expMeasure 1) +
          ∫⁻ ε, ENNReal.ofReal (P.mu * J) * Xf P e θ ε ∂(expMeasure 1) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ ε, (oneStage P e wbar w J ε + ENNReal.ofReal (P.mu * J) * Xf P e θ ε)
            ∂(expMeasure 1) := le_lintegral_add _ _
      _ ≤ ∫⁻ ε, (ENNReal.ofReal w + ENNReal.ofReal J * Yf P e θ ε) ∂(expMeasure 1) :=
          lintegral_mono (fun ε => pathwise P e wbar w J hw0 hww hJ hpk hc hwb ε)
      _ = ENNReal.ofReal w + ENNReal.ofReal J * ∫⁻ ε, Yf P e θ ε ∂(expMeasure 1) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal w + ENNReal.ofReal J *
            (ENNReal.ofReal P.mu * ∫⁻ ε, Xf P e θ ε ∂(expMeasure 1)) := by gcongr
      _ = ENNReal.ofReal w + ENNReal.ofReal (P.mu * J) * ∫⁻ ε, Xf P e θ ε ∂(expMeasure 1) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hJ, mul_comm J P.mu]
  exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXfin) key

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/GenShift1.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ### Generic shift lemmas (independent of the first-arrival definitions) -/

lemma nextArrival_shift (P : Params) (e : ℝ → Bool) (t1 a ε : ℝ) (ht1 : 0 ≤ t1) (ha : 0 ≤ a) :
    nextArrival P e (t1 + a) ε = ENNReal.ofReal t1 + nextArrival P (fun s => e (t1 + s)) a ε := by
  unfold nextArrival
  have hint : ∀ s, (∫ x in a..s, (if e (t1 + x) then (1 : ℝ) else 0)) =
      ∫ x in (t1 + a)..(t1 + s), (if e x then (1 : ℝ) else 0) :=
    fun s => intervalIntegral.integral_comp_add_left (fun x => if e x then (1 : ℝ) else 0) t1
  apply le_antisymm
  · rw [ENNReal.add_iInf]
    refine le_iInf fun s => ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun hs => ?_
    refine (iInf₂_le (t1 + s) ⟨by linarith [hs.1], by rw [← hint]; exact hs.2⟩).trans ?_
    rw [ENNReal.ofReal_add ht1 (by linarith [hs.1])]
  · refine le_iInf₂ fun t ht => ?_
    have hs : a ≤ t - t1 := by linarith [ht.1]
    calc ENNReal.ofReal t1 + _ ≤ ENNReal.ofReal t1 + ENNReal.ofReal (t - t1) := by
          gcongr
          refine iInf₂_le (t - t1) ⟨hs, ?_⟩
          rw [hint, add_sub_cancel]; exact ht.2
      _ = ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_add ht1 (by linarith), add_sub_cancel]

lemma flow_flow (P : Params) (wbar w t1 x : ℝ) :
    flow P wbar (flow P wbar w 0 t1) t1 x = flow P wbar w 0 x := by
  unfold flow
  have : Real.exp (P.r * (t1 - 0)) * Real.exp (P.r * (x - t1)) = Real.exp (P.r * (x - 0)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← this]; ring

lemma tStep_flow (P : Params) (wbar ju jo w t1 c : ℝ) (e : ℝ × Bool) :
    tStep P wbar ju jo (w, 0, c) e = tStep P wbar ju jo (flow P wbar w 0 t1, t1, c) e := by
  simp only [tStep, flow_flow]

lemma hitZero_flow (P : Params) (wbar w t1 : ℝ) (hwb : 0 < wbar) (hw0 : 0 ≤ w)
    (hww : w ≤ wbar) (ht1 : 0 ≤ t1) (hle : ENNReal.ofReal t1 ≤ hitZero P wbar w 0) :
    hitZero P wbar (flow P wbar w 0 t1) t1 = hitZero P wbar w 0 := by
  have hr := P.r_pos
  rcases eq_or_lt_of_le hw0 with h0 | hpos
  · subst h0
    have : t1 = 0 := by
      simp only [hitZero, le_refl, if_true, ENNReal.ofReal_zero, nonpos_iff_eq_zero,
        ENNReal.ofReal_eq_zero] at hle
      linarith
    subst this
    simp [flow]
  rcases eq_or_lt_of_le hww with h1 | hlt
  · subst h1
    have hf : flow P w w 0 t1 = w := by simp [flow]
    rw [hf]
    simp [hitZero, not_le.mpr hpos]
  have hd : 0 < wbar - w := by linarith
  set L := Real.log (wbar / (wbar - w)) / P.r with hL
  have hθ : hitZero P wbar w 0 = ENNReal.ofReal L := by
    simp [hitZero, not_le.mpr hpos, not_le.mpr hlt, hL]
  rw [hθ] at hle ⊢
  have hL0 : 0 ≤ L := by
    apply div_nonneg _ hr.le
    apply Real.log_nonneg
    rw [le_div_iff₀ hd]; linarith
  have ht1L : t1 ≤ L := (ENNReal.ofReal_le_ofReal_iff hL0).mp hle
  have hW : flow P wbar w 0 t1 = wbar - (wbar - w) * Real.exp (P.r * t1) := by
    simp [flow]
  have hlog : Real.log (wbar / (wbar - w)) = P.r * L := by
    rw [hL]; field_simp
  unfold hitZero
  rw [hW]
  split_ifs with h2 h3
  · -- W1 ≤ 0 : then t1 = L
    congr 1
    apply le_antisymm ht1L
    have : wbar / (wbar - w) ≤ Real.exp (P.r * t1) := by
      rw [div_le_iff₀ hd]; nlinarith
    have := Real.log_le_log (by positivity) this
    rw [Real.log_exp, hlog] at this
    exact le_of_mul_le_mul_left this hr
  · exfalso
    have : 0 < (wbar - w) * Real.exp (P.r * t1) := by positivity
    linarith
  · congr 1
    have hpos2 : 0 < (wbar - w) * Real.exp (P.r * t1) := by positivity
    rw [show wbar - (wbar - (wbar - w) * Real.exp (P.r * t1)) =
      (wbar - w) * Real.exp (P.r * t1) by ring]
    rw [Real.log_div hwb.ne' hpos2.ne', Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [Real.log_div hwb.ne' hd.ne'] at hlog
    field_simp
    linarith

lemma foldl_time_nonneg (P : Params) (wbar ju jo : ℝ) (p : PubHistory)
    (hp : ∀ e ∈ p, 0 ≤ e.1) : ∀ st : ℝ × ℝ × ℝ, 0 ≤ st.2.1 →
      0 ≤ (p.foldl (tStep P wbar ju jo) st).2.1 := by
  induction p with
  | nil => intro st h; simpa using h
  | cons e p ih =>
    intro st h
    simp only [List.foldl_cons]
    apply ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    simp only [tStep]
    exact hp e (List.mem_cons_self)

/-! ### Run times -/

lemma run_hist_time_nonneg (P : Params) (σ : Strategy) (ω : Omega) (k : ℕ) :
    ∀ x ∈ (run P σ ω k).1, 0 ≤ x.1 := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rcases run_succ_cases P σ ω k with ⟨_, h⟩ | ⟨_, _, h⟩
    · rw [h]; exact ih
    · rw [h]; intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih x hx
      · simp only [List.mem_singleton] at hx; rw [hx]; exact ENNReal.toReal_nonneg

lemma publicPart_time_nonneg (h : AgentHistory) (hh : ∀ x ∈ h, 0 ≤ x.1) :
    ∀ e ∈ publicPart h, 0 ≤ e.1 := by
  intro e he
  simp only [publicPart, List.mem_map, List.mem_filter] at he
  obtain ⟨x, ⟨hx, _⟩, rfl⟩ := he
  exact hh x hx

lemma arrival_some (P : Params) (σ : Strategy) (ω : Omega) (k : ℕ) (x : ℝ × Bool × Bool)
    (hx : arrival P σ ω k = some x) :
    (run P σ ω (k + 1)).2 ≠ ⊤ ∧ x.1 = (run P σ ω (k + 1)).2.toReal := by
  unfold arrival at hx
  rcases run_succ_cases P σ ω k with ⟨_, h⟩ | ⟨h0, h1, h⟩
  · rw [h] at hx
    have := run_length_le P σ ω k
    rw [List.getElem?_eq_none (by omega)] at hx
    exact absurd hx (by simp)
  · rw [h, List.getElem?_append_right (by rw [run_length_eq P σ ω k h0])] at hx
    simp only [run_length_eq P σ ω k h0, Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at hx
    exact ⟨h1, by rw [← hx]⟩

lemma run_time_ge_sT (P : Params) (σ : Strategy) (ω : Omega) (k : ℕ) :
    ENNReal.ofReal (sT P ω k) ≤ (run P σ ω k).2 := by
  induction k with
  | zero => simp [run, sT]
  | succ k ih =>
    by_cases h1 : (run P σ ω k).2 = ⊤
    · rw [run_succ_top_of_top P σ ω k h1]; exact le_top
    · have hrun : (run P σ ω (k + 1)).2 =
          nextArrival P (σ.effort (run P σ ω k).1) (run P σ ω k).2.toReal (ω k).1 := by
        rw [run_succ_eq]; simp only [h1, if_false]; split_ifs with h2 <;> simp [h2]
      rw [hrun]
      have ha : sT P ω k ≤ (run P σ ω k).2.toReal :=
        (ENNReal.ofReal_le_iff_le_toReal h1).mp ih
      refine le_trans ?_ (nextArrival_ge P _ _ _)
      apply ENNReal.ofReal_le_ofReal
      rw [sT_succ]; linarith

lemma finite_arrivals_le (P : Params) (σ : Strategy) (ω : Omega) (hω : IsGood P ω) (x : ℝ) :
    {k : ℕ | 0 < k ∧ (run P σ ω k).2 ≤ ENNReal.ofReal x}.Finite := by
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hω.2 (max x 0 + 1)).exists_forall_of_atTop
  refine (Set.finite_lt_nat N).subset fun k hk => ?_
  simp only [Set.mem_ofPred_eq] at hk ⊢
  by_contra hlt; push Not at hlt
  have h1 := hN k hlt
  have h2 := ((run_time_ge_sT P σ ω k).trans hk.2).trans
    (ENNReal.ofReal_le_ofReal (le_max_left x 0))
  have h3 : sT P ω k ≤ max x 0 := (ENNReal.ofReal_le_ofReal_iff (le_max_right x 0)).mp h2
  linarith

lemma finite_arrivals_lt (P : Params) (σ : Strategy) (ω : Omega) (hω : IsGood P ω) (x : ℝ) :
    {k : ℕ | 0 < k ∧ (run P σ ω k).2 < ENNReal.ofReal x}.Finite :=
  (finite_arrivals_le P σ ω hω x).subset fun _ hk => ⟨hk.1, hk.2.le⟩

/-! ### Counting under a shift -/

lemma ncard_shift_le (A B : ℕ → ℝ≥0∞) (t1 t : ℝ) (ht1 : 0 ≤ t1) (htt : t1 ≤ t)
    (hA : ∀ k, A (k + 1) = ENNReal.ofReal t1 + B k) (hB0 : B 0 = 0)
    (hfin : {k | 0 < k ∧ B k ≤ ENNReal.ofReal (t - t1)}.Finite) :
    {k | 0 < k ∧ A k ≤ ENNReal.ofReal t}.ncard =
      {k | 0 < k ∧ B k ≤ ENNReal.ofReal (t - t1)}.ncard + 1 := by
  have ht : ENNReal.ofReal t = ENNReal.ofReal t1 + ENNReal.ofReal (t - t1) := by
    rw [← ENNReal.ofReal_add ht1 (by linarith), add_sub_cancel]
  have hset : {k | 0 < k ∧ A k ≤ ENNReal.ofReal t} =
      insert 1 ((fun j => j + 1) '' {k | 0 < k ∧ B k ≤ ENNReal.ofReal (t - t1)}) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
    rcases k with _ | k
    · simp
    · rw [hA k, ht, ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top]
      rcases k with _ | k
      · simp [hB0]
      · constructor
        · rintro ⟨_, h⟩; right; exact ⟨k + 1, ⟨Nat.succ_pos k, h⟩, rfl⟩
        · rintro (h | ⟨j, ⟨_, hj⟩, hjk⟩)
          · omega
          · have : j = k + 1 := by omega
            subst this; exact ⟨Nat.succ_pos _, hj⟩
  rw [hset, Set.ncard_insert_of_notMem _ (hfin.image _),
    Set.ncard_image_of_injective _ (add_left_injective 1)]
  rintro ⟨j, ⟨hj, _⟩, hj1⟩
  simp only at hj1
  omega

lemma ncard_shift_lt (A B : ℕ → ℝ≥0∞) (t1 t : ℝ) (ht1 : 0 ≤ t1) (htt : t1 < t)
    (hA : ∀ k, A (k + 1) = ENNReal.ofReal t1 + B k) (hB0 : B 0 = 0)
    (hfin : {k | 0 < k ∧ B k < ENNReal.ofReal (t - t1)}.Finite) :
    {k | 0 < k ∧ A k < ENNReal.ofReal t}.ncard =
      {k | 0 < k ∧ B k < ENNReal.ofReal (t - t1)}.ncard + 1 := by
  have ht : ENNReal.ofReal t = ENNReal.ofReal t1 + ENNReal.ofReal (t - t1) := by
    rw [← ENNReal.ofReal_add ht1 (by linarith), add_sub_cancel]
  have hset : {k | 0 < k ∧ A k < ENNReal.ofReal t} =
      insert 1 ((fun j => j + 1) '' {k | 0 < k ∧ B k < ENNReal.ofReal (t - t1)}) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
    rcases k with _ | k
    · simp
    · rw [hA k, ht, ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top]
      rcases k with _ | k
      · simp [hB0, sub_pos.mpr htt]
      · constructor
        · rintro ⟨_, h⟩; right; exact ⟨k + 1, ⟨Nat.succ_pos k, h⟩, rfl⟩
        · rintro (h | ⟨j, ⟨_, hj⟩, hjk⟩)
          · omega
          · have : j = k + 1 := by omega
            subst this; exact ⟨Nat.succ_pos _, hj⟩
  rw [hset, Set.ncard_insert_of_notMem _ (hfin.image _),
    Set.ncard_image_of_injective _ (add_left_injective 1)]
  rintro ⟨j, ⟨hj, _⟩, hj1⟩
  simp only at hj1
  omega

lemma ncard_empty_of_lt (A : ℕ → ℝ≥0∞) (x T : ℝ≥0∞) (hA : ∀ k, 0 < k → T ≤ A k) (hx : x < T) :
    {k | 0 < k ∧ A k ≤ x}.ncard = 0 := by
  have : {k | 0 < k ∧ A k ≤ x} = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hk h; exact absurd (lt_of_le_of_lt h hx) (not_lt.mpr (hA k hk))
  rw [this, Set.ncard_empty]

lemma ncard_empty_of_le (A : ℕ → ℝ≥0∞) (x T : ℝ≥0∞) (hA : ∀ k, 0 < k → T ≤ A k) (hx : x ≤ T) :
    {k | 0 < k ∧ A k < x}.ncard = 0 := by
  have : {k | 0 < k ∧ A k < x} = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hk h; exact absurd (lt_of_lt_of_le h hx) (not_lt.mpr (hA k hk))
  rw [this, Set.ncard_empty]

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/GenShift2.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-! ### Stieltjes measures of shifted / vanishing paths -/

lemma rightLim_zero_of (f : ℝ → ℝ) (z x : ℝ) (hz : ∀ t < z, f t = 0) (hx : x < z) :
    Function.rightLim f x = 0 := by
  apply rightLim_eq_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT hx] with t ht
  exact (hz t ht.2).symm

lemma stieltjes_tendsto_bot (f : ℝ → ℝ) (hf : Monotone f) (z : ℝ) (hz : ∀ t < z, f t = 0) :
    Tendsto hf.stieltjesFunction atBot (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_lt_atBot z] with x hx
  rw [Monotone.stieltjesFunction_eq, rightLim_zero_of f z x hz hx]

lemma stieltjes_Iic_zero (f : ℝ → ℝ) (hf : Monotone f) (z : ℝ) (hz : ∀ t < z, f t = 0)
    (x : ℝ) (hx : x < z) : hf.stieltjesFunction.measure (Iic x) = 0 := by
  rw [StieltjesFunction.measure_Iic _ (stieltjes_tendsto_bot f hf z hz),
    Monotone.stieltjesFunction_eq, rightLim_zero_of f z x hz hx]
  simp

lemma stieltjes_Iio_zero (g : ℝ → ℝ) (hg : Monotone g) (hg0 : ∀ s < 0, g s = 0) :
    hg.stieltjesFunction.measure (Iio 0) = 0 := by
  have hsub : Iio (0 : ℝ) ⊆ ⋃ n : ℕ, Iic (-(1 / ((n : ℝ) + 1))) := by
    intro x hx
    simp only [mem_Iio] at hx
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-x))
    simp only [mem_iUnion, mem_Iic]
    refine ⟨n, ?_⟩
    have hx' : 0 < -x := by linarith
    have h1 : 1 / ((n : ℝ) + 1) < -x := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hx'] at hn
      nlinarith
    linarith
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  exact stieltjes_Iic_zero g hg 0 hg0 _ (by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith)

lemma stieltjes_shift (f g : ℝ → ℝ) (hf : Monotone f) (hg : Monotone g) (t1 c1 : ℝ)
    (hc1 : 0 ≤ c1) (hg0 : ∀ s < 0, g s = 0)
    (hfg : ∀ t, f t = if t < t1 then 0 else c1 + g (t - t1)) :
    hf.stieltjesFunction.measure = ENNReal.ofReal c1 • Measure.dirac t1 +
      hg.stieltjesFunction.measure.map (fun s => s + t1) := by
  have hG0 : ∀ s < 0, hg.stieltjesFunction s = 0 := by
    intro s hs
    rw [Monotone.stieltjesFunction_eq, rightLim_zero_of g 0 s hg0 hs]
  have hGnn : ∀ s, 0 ≤ hg.stieltjesFunction s := by
    intro s
    rcases lt_or_ge s 0 with hs | hs
    · rw [hG0 s hs]
    · rw [← hG0 (-1) (by norm_num)]
      exact hg.stieltjesFunction.mono (by linarith)
  have hF : ∀ x, hf.stieltjesFunction x =
      if x < t1 then 0 else c1 + hg.stieltjesFunction (x - t1) := by
    intro x
    rw [Monotone.stieltjesFunction_eq]
    split_ifs with hx
    · exact rightLim_zero_of f t1 x (fun t ht => by rw [hfg t, if_pos ht]) hx
    · rw [Monotone.stieltjesFunction_eq]
      apply rightLim_eq_of_tendsto
      have hsh : Tendsto (fun z => z - t1) (𝓝[>] x) (𝓝[>] (x - t1)) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact ((continuous_sub_right t1).tendsto x).mono_left nhdsWithin_le_nhds
        · exact eventually_nhdsWithin_of_forall fun z hz =>
            (sub_lt_sub_right (mem_Ioi.mp hz) t1 : x - t1 < z - t1)
      have h2 := ((hg.tendsto_rightLim (x - t1)).comp hsh).const_add c1
      apply h2.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Function.comp_apply]
      rw [hfg z, if_neg (by push Not at hx ⊢; exact hx.trans (le_of_lt (mem_Ioi.mp hz)))]
  refine Measure.ext_of_Ioc _ _ (fun a b hab => ?_)
  rw [StieltjesFunction.measure_Ioc, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ measurableSet_Ioc,
    Measure.map_apply (measurable_add_const t1) measurableSet_Ioc]
  have hpre : (fun s => s + t1) ⁻¹' Ioc a b = Ioc (a - t1) (b - t1) := by
    ext s; simp only [mem_preimage, mem_Ioc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hpre, StieltjesFunction.measure_Ioc, hF a, hF b, smul_eq_mul]
  rcases lt_or_ge b t1 with hb | hb
  · have ha : a < t1 := hab.trans hb
    rw [if_pos hb, if_pos ha, hG0 _ (by linarith), hG0 _ (by linarith)]
    have : t1 ∉ Ioc a b := fun h => absurd h.2 (not_le.mpr hb)
    simp [this]
  · rcases lt_or_ge a t1 with ha | ha
    · rw [if_neg (not_lt.mpr hb), if_pos ha, hG0 (a - t1) (by linarith)]
      have : t1 ∈ Ioc a b := ⟨ha, hb⟩
      simp only [indicator_of_mem this, Pi.one_apply, mul_one, sub_zero]
      exact ENNReal.ofReal_add hc1 (hGnn _)
    · rw [if_neg (not_lt.mpr hb), if_neg (not_lt.mpr ha)]
      have : t1 ∉ Ioc a b := fun h => absurd h.1 (not_lt.mpr ha)
      simp only [indicator_of_notMem this, mul_zero, zero_add]
      congr 1; ring

lemma measurable_expneg (r : ℝ) :
    Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-(r * t)))) :=
  ENNReal.measurable_ofReal.comp (by fun_prop)

lemma disc_shift_le (f g : ℝ → ℝ) (hf : Monotone f) (hg : Monotone g) (t1 c1 r : ℝ)
    (ht1 : 0 ≤ t1) (hc1 : 0 ≤ c1) (hg0 : ∀ s < 0, g s = 0)
    (hfg : ∀ t, f t = if t < t1 then 0 else c1 + g (t - t1)) (τ τ' : ℝ≥0∞)
    (hτ : τ ≤ ENNReal.ofReal t1 + τ') :
    ∫⁻ t in employed τ, ENNReal.ofReal (Real.exp (-(r * t))) ∂hf.stieltjesFunction.measure ≤
      ENNReal.ofReal (Real.exp (-(r * t1))) * (ENNReal.ofReal c1 +
        ∫⁻ s in employed τ', ENNReal.ofReal (Real.exp (-(r * s)))
          ∂hg.stieltjesFunction.measure) := by
  classical
  rw [stieltjes_shift f g hf hg t1 c1 hc1 hg0 hfg, Measure.restrict_add,
    lintegral_add_measure, Measure.restrict_smul, lintegral_smul_measure,
    setLIntegral_dirac,
    setLIntegral_map (measurableSet_employed τ) (measurable_expneg r) (measurable_add_const t1)]
  rw [mul_add]
  gcongr
  · rw [smul_eq_mul, mul_comm]
    gcongr
    split_ifs <;> simp
  · have hsub : (fun s => s + t1) ⁻¹' employed τ ⊆ employed τ' ∪ Iio 0 := by
      intro x hx
      simp only [mem_preimage, employed, mem_ofPred_eq] at hx
      rcases lt_or_ge x 0 with h | h
      · exact Or.inr h
      · left
        refine ⟨h, ?_⟩
        have := hx.2.trans hτ
        rw [ENNReal.ofReal_add h ht1, add_comm] at this
        exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp this
    calc ∫⁻ x in (fun s => s + t1) ⁻¹' employed τ, ENNReal.ofReal (Real.exp (-(r * (x + t1))))
          ∂hg.stieltjesFunction.measure
        ≤ ∫⁻ x in employed τ' ∪ Iio 0, ENNReal.ofReal (Real.exp (-(r * (x + t1))))
          ∂hg.stieltjesFunction.measure := lintegral_mono_set hsub
      _ ≤ (∫⁻ x in employed τ', ENNReal.ofReal (Real.exp (-(r * (x + t1))))
          ∂hg.stieltjesFunction.measure) + ∫⁻ x in Iio 0,
            ENNReal.ofReal (Real.exp (-(r * (x + t1)))) ∂hg.stieltjesFunction.measure :=
          lintegral_union_le _ _ _
      _ = ∫⁻ x in employed τ', ENNReal.ofReal (Real.exp (-(r * t1))) *
            ENNReal.ofReal (Real.exp (-(r * x))) ∂hg.stieltjesFunction.measure := by
          rw [setLIntegral_measure_zero _ _ (stieltjes_Iio_zero g hg hg0), add_zero]
          apply lintegral_congr; intro x
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; ring
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

lemma stieltjes_int_zero (f : ℝ → ℝ) (hf : Monotone f) (z : ℝ) (hz : ∀ t < z, f t = 0)
    (τ : ℝ≥0∞) (hτ : τ < ENNReal.ofReal z) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ t in employed τ, φ t ∂hf.stieltjesFunction.measure = 0 := by
  have hτt : τ ≠ ⊤ := ne_top_of_lt hτ
  have hlt : τ.toReal < z := ENNReal.toReal_lt_of_lt_ofReal hτ
  apply setLIntegral_measure_zero
  refine measure_mono_null ?_ (stieltjes_Iic_zero f hf z hz τ.toReal hlt)
  intro t ht
  exact (ENNReal.ofReal_le_iff_le_toReal hτt).mp ht.2

/-! ### Bounding a Stieltjes integral of `e^{-rt}` by integrating the path -/

lemma lintegral_Ici_exp (r a : ℝ) (hr : 0 < r) :
    ∫⁻ s in Ici a, ENNReal.ofReal (r * Real.exp (-(r * s))) =
      ENNReal.ofReal (Real.exp (-(r * a))) := by
  rw [← setLIntegral_congr Ioi_ae_eq_Ici]
  have hI : IntegrableOn (fun s => r * Real.exp (-(r * s))) (Ioi a) := by
    have := (integrableOn_exp_mul_Ioi (a := -r) (by linarith) a).const_mul r
    simp only [neg_mul] at this
    exact this
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall (fun t => by positivity))]
  congr 1
  rw [integral_const_mul]
  have := integral_exp_mul_Ioi (a := -r) (by linarith) a
  simp only [neg_mul] at this
  rw [this]; field_simp

lemma stieltjes_exp_bound (f : ℝ → ℝ) (hf : Monotone f) (hf0 : ∀ s < 0, f s = 0) (r : ℝ)
    (hr : 0 < r) (C : ℝ → ℝ≥0∞)
    (hFC : ∀ s, 0 ≤ s → ENNReal.ofReal (Function.rightLim f s) ≤ C s) (τ : ℝ≥0∞) :
    ∫⁻ t in employed τ, ENNReal.ofReal (Real.exp (-(r * t))) ∂hf.stieltjesFunction.measure ≤
      ∫⁻ s in Ici 0, ENNReal.ofReal (r * Real.exp (-(r * s))) * C s := by
  set μ := hf.stieltjesFunction.measure
  set ψ : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (r * Real.exp (-(r * s))) with hψ
  have hψm : Measurable ψ := ENNReal.measurable_ofReal.comp (by fun_prop)
  have hsub : employed τ ⊆ Ici 0 := fun t ht => ht.1
  have hkey : ∀ t, ENNReal.ofReal (Real.exp (-(r * t))) =
      ∫⁻ s, {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => ψ p.2) (t, s) := by
    intro t
    rw [← lintegral_Ici_exp r t hr, ← lintegral_indicator measurableSet_Ici]
    congr 1
  have hmeas : Measurable ({p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => ψ p.2)) :=
    (hψm.comp measurable_snd).indicator (measurableSet_le measurable_fst measurable_snd)
  calc ∫⁻ t in employed τ, ENNReal.ofReal (Real.exp (-(r * t))) ∂μ
      ≤ ∫⁻ t in Ici 0, ENNReal.ofReal (Real.exp (-(r * t))) ∂μ := lintegral_mono_set hsub
    _ = ∫⁻ t, ∫⁻ s, {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => ψ p.2) (t, s) ∂volume
          ∂(μ.restrict (Ici 0)) := by
        congr 1; ext t; exact hkey t
    _ = ∫⁻ s, ∫⁻ t, {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => ψ p.2) (t, s)
          ∂(μ.restrict (Ici 0)) ∂volume :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ s, (Ici 0).indicator (fun s => ψ s * C s) s := by
        apply lintegral_mono; intro s
        have hin : (∫⁻ t, {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => ψ p.2) (t, s)
            ∂(μ.restrict (Ici 0))) = ψ s * μ (Iic s ∩ Ici 0) := by
          have : (fun t => {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => ψ p.2) (t, s)) =
              (Iic s).indicator (fun _ => ψ s) := by
            ext t; simp [indicator]
          rw [this, lintegral_indicator_const measurableSet_Iic,
            Measure.restrict_apply measurableSet_Iic]
        beta_reduce
        rw [hin]
        rcases lt_or_ge s 0 with hs | hs
        · have : Iic s ∩ Ici (0 : ℝ) = ∅ := by
            ext x; simp only [mem_inter_iff, mem_Iic, mem_Ici, mem_empty_iff_false, iff_false,
              not_and, not_le]
            intro h; linarith
          rw [this, measure_empty, mul_zero]; exact zero_le
        · rw [indicator_of_mem (mem_Ici.mpr hs)]
          gcongr
          calc μ (Iic s ∩ Ici 0) ≤ μ (Iic s) := measure_mono inter_subset_left
            _ = ENNReal.ofReal (hf.stieltjesFunction s - 0) :=
                StieltjesFunction.measure_Iic _ (stieltjes_tendsto_bot f hf 0 hf0) s
            _ ≤ C s := by
                rw [sub_zero, Monotone.stieltjesFunction_eq]; exact hFC s hs
    _ = ∫⁻ s in Ici 0, ψ s * C s := lintegral_indicator measurableSet_Ici _

lemma lintegral_count_bound (r : ℝ) (hr : 0 < r) (M : ℝ≥0∞) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) :
    ∫⁻ s in Ici 0, ENNReal.ofReal (r * Real.exp (-(r * s))) *
      ∑' k, M * (Ici (a k)).indicator 1 s = M * ∑' k, ENNReal.ofReal (Real.exp (-(r * a k))) := by
  have hψm : Measurable (fun s : ℝ => ENNReal.ofReal (r * Real.exp (-(r * s)))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  simp_rw [← ENNReal.tsum_mul_left]
  rw [lintegral_tsum]
  · congr 1; ext k
    have : (fun s => ENNReal.ofReal (r * Real.exp (-(r * s))) * (M * (Ici (a k)).indicator 1 s)) =
        fun s => M * (Ici (a k)).indicator (fun s => ENNReal.ofReal (r * Real.exp (-(r * s)))) s := by
      ext s; simp only [indicator]; split_ifs <;> simp [mul_comm]
    rw [this, lintegral_const_mul _ (hψm.indicator measurableSet_Ici),
      lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have hsub : Ici (a k) ∩ Ici 0 = Ici (a k) := by
      ext x; simp only [mem_inter_iff, mem_Ici]; constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, (ha k).trans h⟩
    rw [hsub, lintegral_Ici_exp r (a k) hr]
  · intro k
    exact (hψm.mul (measurable_const.mul
      ((measurable_const.indicator measurableSet_Ici)))).aemeasurable

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/GenShift3.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-! ### Uniform pathwise bound on the agent's payoff under a tenure contract -/

section Bound
variable (P : Params) (σ : Strategy) (wbar ju jo w : ℝ)

lemma tStep_fst_le (st : ℝ × ℝ × ℝ) (e : ℝ × Bool) : (tStep P wbar ju jo st e).1 ≤ wbar := by
  simp only [tStep]; exact min_le_right _ _

lemma tStep_pay_le (st : ℝ × ℝ × ℝ) (e : ℝ × Bool) (hst : st.1 ≤ wbar) (hju : 0 ≤ ju)
    (hjo : 0 ≤ jo) :
    st.2.2 ≤ (tStep P wbar ju jo st e).2.2 ∧ (tStep P wbar ju jo st e).2.2 ≤ st.2.2 + (ju + jo) := by
  simp only [tStep]
  have hfl : flow P wbar st.1 st.2.1 e.1 ≤ wbar := by
    unfold flow
    have : 0 ≤ (wbar - st.1) * Real.exp (P.r * (e.1 - st.2.1)) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith
  have hj : (if e.2 then ju else jo) ≤ ju + jo := by split_ifs <;> linarith
  have hj0 : 0 ≤ (if e.2 then ju else jo) := by split_ifs <;> linarith
  constructor
  · linarith [le_max_right (flow P wbar st.1 st.2.1 e.1 + (if e.2 then ju else jo) - wbar) 0]
  · have : max (flow P wbar st.1 st.2.1 e.1 + (if e.2 then ju else jo) - wbar) 0 ≤ ju + jo :=
      max_le (by linarith) (by linarith)
    linarith

lemma gS_fst_le (hww : w ≤ wbar) (ω : Omega) (k : ℕ) : (gS P σ wbar ju jo w ω k).1 ≤ wbar := by
  induction k with
  | zero => rw [gS_zero]; exact hww
  | succ k ih =>
    rw [gS_succ]; split_ifs
    · exact tStep_fst_le P wbar ju jo _ _
    · exact ih

lemma gS_pay_succ (hww : w ≤ wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo) (ω : Omega) (k : ℕ) :
    (gS P σ wbar ju jo w ω k).2.2 ≤ (gS P σ wbar ju jo w ω (k + 1)).2.2 ∧
    (gS P σ wbar ju jo w ω (k + 1)).2.2 ≤ (gS P σ wbar ju jo w ω k).2.2 + (ju + jo) := by
  rw [gS_succ]; split_ifs
  · exact tStep_pay_le P wbar ju jo _ _ (gS_fst_le P σ wbar ju jo w hww ω k) hju hjo
  · constructor <;> linarith

lemma gS_pay_mono (hww : w ≤ wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo) (ω : Omega) :
    Monotone (fun k => (gS P σ wbar ju jo w ω k).2.2) :=
  monotone_nat_of_le_succ fun k => (gS_pay_succ P σ wbar ju jo w hww hju hjo ω k).1

lemma gS_pay_le (hww : w ≤ wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo) (ω : Omega) (k : ℕ) :
    (gS P σ wbar ju jo w ω k).2.2 ≤ (ju + jo) * k := by
  induction k with
  | zero => rw [gS_zero]; simp
  | succ k ih =>
    have := (gS_pay_succ P σ wbar ju jo w hww hju hjo ω k).2
    push_cast; linarith

lemma gS_pay_nonneg (hww : w ≤ wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo) (ω : Omega) (k : ℕ) :
    0 ≤ (gS P σ wbar ju jo w ω k).2.2 := by
  have := gS_pay_mono P σ wbar ju jo w hww hju hjo ω (Nat.zero_le k)
  simp only [gS_zero] at this; exact this

lemma numArrivals_mono (ω : Omega) (hω : IsGood P ω) : Monotone (numArrivals P σ ω) := by
  intro x y hxy
  unfold numArrivals
  apply Set.ncard_le_ncard _ (finite_arrivals_le P σ ω hω y)
  intro k hk
  exact ⟨hk.1, hk.2.trans (ENNReal.ofReal_le_ofReal hxy)⟩

lemma payPath_mono_gen (hww : w ≤ wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo) (ω : Omega)
    (hω : IsGood P ω) : Monotone (payPath P (tenureContract P wbar ju jo w) σ ω) := by
  intro x y hxy
  have hx := payPath_tenure_gen P σ wbar ju jo w (ω, x)
  have hy := payPath_tenure_gen P σ wbar ju jo w (ω, y)
  simp only at hx hy
  rw [hx, hy]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact gS_pay_nonneg P σ wbar ju jo w hww hju hjo ω _
  · linarith
  · exact gS_pay_mono P σ wbar ju jo w hww hju hjo ω (numArrivals_mono P σ ω hω hxy)

lemma numArrivals_le_firstAfter (ω : Omega) (hω : IsGood P ω) (y : ℝ) (hy : 0 ≤ y) :
    numArrivals P σ ω y ≤
      firstAfter (fun k => sT P ω (k + 1)) (sT_succ_tendsto P ω hω) y := by
  unfold numArrivals
  have hsub : {k : ℕ | 0 < k ∧ (run P σ ω k).2 ≤ ENNReal.ofReal y} ⊆
      (fun j => j + 1) '' ↑(Finset.range
        (firstAfter (fun k => sT P ω (k + 1)) (sT_succ_tendsto P ω hω) y)) := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk.1
    refine ⟨j, ?_, by ring⟩
    simp only [Finset.coe_range, mem_Iio]
    rw [lt_firstAfter_iff _ (sT_succ_strictMono P ω hω)]
    have h2 := (run_time_ge_sT P σ ω (0 + j + 1)).trans hk.2
    rw [ENNReal.ofReal_le_ofReal_iff hy] at h2
    simpa [add_comm] using h2
  calc _ ≤ ((fun j => j + 1) '' ↑(Finset.range
        (firstAfter (fun k => sT P ω (k + 1)) (sT_succ_tendsto P ω hω) y))).ncard :=
        Set.ncard_le_ncard hsub ((Finset.finite_toSet _).image _)
    _ = _ := by
        rw [Set.ncard_image_of_injective _ (add_left_injective 1), Set.ncard_coe_finset,
          Finset.card_range]

lemma payPath_rightLim_le (hww : w ≤ wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo) (ω : Omega)
    (hω : IsGood P ω) (s : ℝ) (hs : 0 ≤ s) :
    ENNReal.ofReal (Function.rightLim (payPath P (tenureContract P wbar ju jo w) σ ω) s) ≤
      ∑' k, ENNReal.ofReal (ju + jo) * (Ici (sT P ω (k + 1))).indicator 1 s := by
  set a := fun k => sT P ω (k + 1)
  have hmono := sT_succ_strictMono P ω hω
  have hten := sT_succ_tendsto P ω hω
  set n := firstAfter a hten s with hn
  have hspec : s < a n := firstAfter_spec a hten s
  set y := (s + a n) / 2 with hy
  have hsy : s < y := by rw [hy]; linarith
  have hyn : y < a n := by rw [hy]; linarith
  have hL := payPath_mono_gen P σ wbar ju jo w hww hju hjo ω hω
  have h1 : Function.rightLim (payPath P (tenureContract P wbar ju jo w) σ ω) s ≤
      (ju + jo) * n := by
    refine (hL.rightLim_le hsy).trans ?_
    have hp := payPath_tenure_gen P σ wbar ju jo w (ω, y)
    simp only at hp
    rw [hp, if_neg (by linarith)]
    refine (gS_pay_le P σ wbar ju jo w hww hju hjo ω _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have := numArrivals_le_firstAfter P σ ω hω y (by linarith)
    rw [firstAfter_eq_of_mem a hmono hten s y hsy.le hyn] at this
    exact_mod_cast this
  calc ENNReal.ofReal (Function.rightLim (payPath P (tenureContract P wbar ju jo w) σ ω) s)
      ≤ ENNReal.ofReal ((ju + jo) * n) := ENNReal.ofReal_le_ofReal h1
    _ = ∑ k ∈ Finset.range n, ENNReal.ofReal (ju + jo) * (Ici (a k)).indicator 1 s := by
        rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_natCast]
        rw [Finset.sum_congr rfl (g := fun _ => ENNReal.ofReal (ju + jo))]
        · simp [mul_comm]
        · intro k hk
          rw [Finset.mem_range, hn, lt_firstAfter_iff a hmono hten] at hk
          simp [indicator, hk]
    _ ≤ _ := ENNReal.sum_le_tsum _

lemma disc_le_bound (hww : w ≤ wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo) (ω : Omega)
    (hω : IsGood P ω) :
    discPayment P (tenureContract P wbar ju jo w) σ ω ≤ ENNReal.ofReal (ju + jo) * Zsum P ω := by
  unfold discPayment
  split_ifs with hL
  · refine (stieltjes_exp_bound _ hL (fun s hs => by unfold payPath; simp [hs]) P.r P.r_pos
      (fun s => ∑' k, ENNReal.ofReal (ju + jo) * (Ici (sT P ω (k + 1))).indicator 1 s)
      (fun s hs => payPath_rightLim_le P σ wbar ju jo w hww hju hjo ω hω s hs) _).trans ?_
    rw [lintegral_count_bound P.r P.r_pos _ (fun k => sT P ω (k + 1)) (fun k => sT_nonneg P ω _)]
    rfl
  · exact zero_le

lemma divert_le_bound (γ : Contract) (ω : Omega) :
    divertedCash P γ σ ω ≤ ENNReal.ofReal P.Ru * Zsum P ω := by
  unfold divertedCash Zsum
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  split
  · next t ch rep h =>
    obtain ⟨hne, ht⟩ := arrival_some P σ ω k (t, ch, rep) h
    simp only at ht
    have hst : sT P ω (k + 1) ≤ t := by
      rw [ht]
      exact (ENNReal.ofReal_le_iff_le_toReal hne).mp (run_time_ge_sT P σ ω (k + 1))
    split_ifs
    · rw [← ENNReal.ofReal_mul P.Ru_pos.le]
      apply ENNReal.ofReal_le_ofReal
      have hexp : Real.exp (-(P.r * t)) ≤ Real.exp (-(P.r * sT P ω (k + 1))) := by
        apply Real.exp_le_exp.mpr
        nlinarith [P.r_pos]
      nlinarith [P.Ru_pos, hexp, Real.exp_pos (-(P.r * t))]
    · exact zero_le
  · exact zero_le

lemma shirk_le_bound (γ : Contract) (ω : Omega) :
    shirkBenefit P γ σ ω ≤ ENNReal.ofReal (P.c / P.r) := by
  calc shirkBenefit P γ σ ω ≤ effortCost P γ σ ω := by
        unfold shirkBenefit effortCost
        apply lintegral_mono; intro t
        beta_reduce
        split_ifs <;> simp
    _ = costF P (termTime P γ σ ω) := effortCost_eq P γ σ ω
    _ ≤ _ := by
        unfold costF
        split_ifs
        · exact le_rfl
        · apply ENNReal.ofReal_le_ofReal
          have h1 : 0 ≤ P.c / P.r := div_nonneg P.c_pos.le P.r_pos.le
          have h2 : 0 < Real.exp (-(P.r * (termTime P γ σ ω).toReal)) := Real.exp_pos _
          nlinarith

theorem Xa_bound_gen (hww : w ≤ wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo) (ω : Omega)
    (hω : IsGood P ω) :
    divertedCash P (tenureContract P wbar ju jo w) σ ω +
      discPayment P (tenureContract P wbar ju jo w) σ ω +
      shirkBenefit P (tenureContract P wbar ju jo w) σ ω ≤
      ENNReal.ofReal (P.Ru + ju + jo) * Zsum P ω + ENNReal.ofReal (P.c / P.r) := by
  have h1 := divert_le_bound P σ (tenureContract P wbar ju jo w) ω
  have h2 := disc_le_bound P σ wbar ju jo w hww hju hjo ω hω
  have h3 := shirk_le_bound P σ (tenureContract P wbar ju jo w) ω
  calc _ ≤ ENNReal.ofReal P.Ru * Zsum P ω + ENNReal.ofReal (ju + jo) * Zsum P ω +
        ENNReal.ofReal (P.c / P.r) := by gcongr
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add P.Ru_pos.le (by linarith), add_assoc]

end Bound

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Gen.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

/-! ### First-arrival decomposition for a general strategy (statements) -/

/-- Shift the times of an agent history by `t1`. -/
def shiftH (t1 : ℝ) (h : AgentHistory) : AgentHistory := h.map (fun x => (t1 + x.1, x.2))

/-- The continuation strategy after a first arrival `a1 = (t1, mark, reported)`, in time
measured from `t1`. -/
def shiftStrat (σ : Strategy) (a1 : ℝ × Bool × Bool) : Strategy :=
  ⟨fun h s => σ.effort (a1 :: shiftH a1.1 h) (a1.1 + s),
   fun h s => σ.report (a1 :: shiftH a1.1 h) (a1.1 + s)⟩

/-- First arrival time under `σ` with first clock/mark `y`. -/
noncomputable def T1 (P : Params) (σ : Strategy) (y : ℝ × Bool) : ℝ≥0∞ :=
  nextArrival P (σ.effort []) 0 y.1

noncomputable def rep1 (P : Params) (σ : Strategy) (y : ℝ × Bool) : Bool :=
  if y.2 then σ.report [] (T1 P σ y).toReal else true

noncomputable def a1 (P : Params) (σ : Strategy) (y : ℝ × Bool) : ℝ × Bool × Bool :=
  ((T1 P σ y).toReal, y.2, rep1 P σ y)

noncomputable def contStrat (P : Params) (σ : Strategy) (y : ℝ × Bool) : Strategy :=
  shiftStrat σ (a1 P σ y)

/-- Whether the first arrival is a hidden `u`-arrival. -/
noncomputable def hidden1 (P : Params) (σ : Strategy) (y : ℝ × Bool) : Bool :=
  y.2 && !rep1 P σ y

/-- The agent's realized payoff. -/
noncomputable def Xa (P : Params) (γ : Contract) (σ : Strategy) (ω : Omega) : ℝ≥0∞ :=
  divertedCash P γ σ ω + discPayment P γ σ ω + shirkBenefit P γ σ ω

/-- Promised utility just before the first arrival. -/
noncomputable def Wm1 (P : Params) (wbar w : ℝ) (σ : Strategy) (y : ℝ × Bool) : ℝ :=
  flow P wbar w 0 (T1 P σ y).toReal

/-- Promised utility right after the first arrival (unchanged if it is hidden). -/
noncomputable def W1g (P : Params) (wbar ju jo w : ℝ) (σ : Strategy) (y : ℝ × Bool) : ℝ :=
  if hidden1 P σ y then Wm1 P wbar w σ y
  else min (Wm1 P wbar w σ y + (if y.2 then ju else jo)) wbar

/-- Cash the agent gets at the first arrival: diverted revenue if hidden, else the payment. -/
noncomputable def gain1 (P : Params) (wbar ju jo w : ℝ) (σ : Strategy) (y : ℝ × Bool) : ℝ :=
  if hidden1 P σ y then P.Ru
  else max (Wm1 P wbar w σ y + (if y.2 then ju else jo) - wbar) 0

/-- Shirking benefit during the first stage. -/
noncomputable def stageShirk (P : Params) (wbar w : ℝ) (σ : Strategy) (y : ℝ × Bool) : ℝ≥0∞ :=
  ∫⁻ t in employed (min (hitZero P wbar w 0) (T1 P σ y)),
    if σ.effort [] t then 0 else ENNReal.ofReal (Real.exp (-(P.r * t)) * P.c)


/-! ### First-arrival shift of the run (helpers) -/

section ConsShift
variable (P : Params) (σ : Strategy) (y : ℝ × Bool) (ω : Omega)

lemma consΩ_succ (k : ℕ) : consΩ y ω (k + 1) = ω k := rfl
lemma consΩ_zero : consΩ y ω 0 = y := rfl

lemma run_zero_eq (σ' : Strategy) (ω' : Omega) : run P σ' ω' 0 = ([], 0) := rfl

lemma run_cons_one_time : (run P σ (consΩ y ω) 1).2 = T1 P σ y := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, run_succ_eq, run_zero_eq]
  simp only [ENNReal.zero_ne_top, if_false, ENNReal.toReal_zero, consΩ_zero]
  by_cases h : nextArrival P (σ.effort []) 0 y.1 = ⊤
  · simp [h, T1]
  · simp [h, T1]

lemma run_cons_top (hT : T1 P σ y = ⊤) (k : ℕ) :
    run P σ (consΩ y ω) (k + 1) = ([], ⊤) := by
  induction k with
  | zero =>
    rw [run_succ_eq, run_zero_eq]
    simp only [ENNReal.zero_ne_top, if_false, ENNReal.toReal_zero, consΩ_zero]
    have : nextArrival P (σ.effort []) 0 y.1 = ⊤ := hT
    simp [this]
  | succ k ih =>
    rw [run_succ_eq, ih]; simp

lemma run_cons (hT : T1 P σ y ≠ ⊤) (k : ℕ) :
    run P σ (consΩ y ω) (k + 1) =
      (a1 P σ y :: shiftH (T1 P σ y).toReal (run P (contStrat P σ y) ω k).1,
        ENNReal.ofReal (T1 P σ y).toReal + (run P (contStrat P σ y) ω k).2) := by
  set t1 := (T1 P σ y).toReal with ht1def
  have ht1 : 0 ≤ t1 := ENNReal.toReal_nonneg
  have hofT : ENNReal.ofReal t1 = T1 P σ y := ENNReal.ofReal_toReal hT
  induction k with
  | zero =>
    rw [run_succ_eq, run_zero_eq, run_zero_eq]
    simp only [ENNReal.zero_ne_top, if_false, ENNReal.toReal_zero, consΩ_zero]
    have hN' : nextArrival P (σ.effort []) 0 y.1 ≠ ⊤ := hT
    simp only [hN', if_false]
    simp [a1, rep1, shiftH, T1, ht1def, ENNReal.ofReal_toReal hN']
    split_ifs with h <;> simp [h]
  | succ k ih =>
    rw [run_succ_eq P σ (consΩ y ω) (k + 1), ih, run_succ_eq P (contStrat P σ y) ω k,
      consΩ_succ]
    set h' := (run P (contStrat P σ y) ω k).1
    set R' := (run P (contStrat P σ y) ω k).2
    by_cases hR : R' = ⊤
    · simp [hR]
    · have hsum : ENNReal.ofReal t1 + R' ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hR⟩
      have htr : (ENNReal.ofReal t1 + R').toReal = t1 + R'.toReal := by
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hR, ENNReal.toReal_ofReal ht1]
      simp only [hsum, hR, if_false, htr,
        nextArrival_shift P _ t1 R'.toReal _ ht1 ENNReal.toReal_nonneg]
      have heff : (fun s => σ.effort (a1 P σ y :: shiftH t1 h') (t1 + s)) =
          (contStrat P σ y).effort h' := rfl
      simp only [heff]
      set N := nextArrival P ((contStrat P σ y).effort h') R'.toReal (ω k).1
      by_cases hN : N = ⊤
      · simp [hN]
      · have hsum2 : ENNReal.ofReal t1 + N ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hN⟩
        have htr2 : (ENNReal.ofReal t1 + N).toReal = t1 + N.toReal := by
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hN, ENNReal.toReal_ofReal ht1]
        simp only [hsum2, hN, if_false, htr2]
        simp only [shiftH, List.map_append, List.map_cons, List.map_nil, List.cons_append]
        rfl

lemma run_cons_time (hT : T1 P σ y ≠ ⊤) (k : ℕ) :
    (run P σ (consΩ y ω) (k + 1)).2 =
      ENNReal.ofReal (T1 P σ y).toReal + (run P (contStrat P σ y) ω k).2 := by
  rw [run_cons P σ y ω hT]

lemma run_cons_ge (k : ℕ) (hk : 0 < k) : T1 P σ y ≤ (run P σ (consΩ y ω) k).2 := by
  rw [← run_cons_one_time P σ y ω]
  exact run_time_mono P σ (consΩ y ω) hk

lemma numArrivals_cons_zero (t : ℝ) (ht : ENNReal.ofReal t < T1 P σ y) :
    numArrivals P σ (consΩ y ω) t = 0 :=
  ncard_empty_of_lt _ _ _ (run_cons_ge P σ y ω) ht

lemma numArrivalsBefore_cons_zero (t : ℝ) (ht : ENNReal.ofReal t ≤ T1 P σ y) :
    numArrivalsBefore P σ (consΩ y ω) t = 0 :=
  ncard_empty_of_le _ _ _ (run_cons_ge P σ y ω) ht

lemma numArrivals_cons_succ (hT : T1 P σ y ≠ ⊤) (hω : IsGood P ω) (t : ℝ)
    (ht : (T1 P σ y).toReal ≤ t) :
    numArrivals P σ (consΩ y ω) t =
      numArrivals P (contStrat P σ y) ω (t - (T1 P σ y).toReal) + 1 :=
  ncard_shift_le _ _ _ _ ENNReal.toReal_nonneg ht (run_cons_time P σ y ω hT) rfl
    (finite_arrivals_le P _ ω hω _)

lemma numArrivalsBefore_cons_succ (hT : T1 P σ y ≠ ⊤) (hω : IsGood P ω) (t : ℝ)
    (ht : (T1 P σ y).toReal < t) :
    numArrivalsBefore P σ (consΩ y ω) t =
      numArrivalsBefore P (contStrat P σ y) ω (t - (T1 P σ y).toReal) + 1 :=
  ncard_shift_lt _ _ _ _ ENNReal.toReal_nonneg ht (run_cons_time P σ y ω hT) rfl
    (finite_arrivals_lt P _ ω hω _)

lemma effortAt_cons_le (t : ℝ) (ht : ENNReal.ofReal t ≤ T1 P σ y) :
    effortAt P σ (consΩ y ω) t = σ.effort [] t := by
  unfold effortAt
  rw [numArrivalsBefore_cons_zero P σ y ω t ht]; rfl

lemma effortAt_cons_gt (hT : T1 P σ y ≠ ⊤) (hω : IsGood P ω) (t : ℝ)
    (ht : (T1 P σ y).toReal < t) :
    effortAt P σ (consΩ y ω) t =
      effortAt P (contStrat P σ y) ω (t - (T1 P σ y).toReal) := by
  unfold effortAt
  rw [numArrivalsBefore_cons_succ P σ y ω hT hω t ht, run_cons P σ y ω hT]
  show σ.effort _ t = σ.effort _ ((a1 P σ y).1 + (t - (T1 P σ y).toReal))
  congr 1
  simp [a1]

lemma arrival_cons_zero (hT : T1 P σ y ≠ ⊤) : arrival P σ (consΩ y ω) 0 = some (a1 P σ y) := by
  unfold arrival
  rw [run_cons P σ y ω hT]; rfl

lemma arrival_cons_succ (hT : T1 P σ y ≠ ⊤) (k : ℕ) :
    arrival P σ (consΩ y ω) (k + 1) =
      (arrival P (contStrat P σ y) ω k).map
        (fun x => ((T1 P σ y).toReal + x.1, x.2)) := by
  unfold arrival
  rw [run_cons P σ y ω hT]
  simp [shiftH]

end ConsShift

/-! ### The tenure contract along the first-arrival decomposition -/

section ConsTenure
variable (P : Params) (σ : Strategy) (y : ℝ × Bool) (ω : Omega) (wbar ju jo w : ℝ)

lemma publicPart_cons (h : AgentHistory) :
    publicPart (a1 P σ y :: shiftH (T1 P σ y).toReal h) =
      (if hidden1 P σ y then [] else [((T1 P σ y).toReal, y.2)]) ++
        (publicPart h).map (fun e => ((T1 P σ y).toReal + e.1, e.2)) := by
  have hmap : publicPart (shiftH (T1 P σ y).toReal h) =
      (publicPart h).map (fun e => ((T1 P σ y).toReal + e.1, e.2)) := by
    simp only [publicPart, shiftH, List.filter_map, List.map_map]
    rfl
  have h1 : publicPart (a1 P σ y :: shiftH (T1 P σ y).toReal h) =
      publicPart [a1 P σ y] ++ publicPart (shiftH (T1 P σ y).toReal h) := by
    rw [← publicPart_append]; rfl
  rw [h1, hmap]
  congr 1
  simp only [publicPart, hidden1, a1]
  rcases Bool.eq_false_or_eq_true y.2 with hb | hb <;>
    rcases Bool.eq_false_or_eq_true (rep1 P σ y) with hr | hr <;> simp [hb, hr]

/-- Key lemma: tenure state of the history after a first arrival. -/
lemma tenure_cons (hwb : 0 < wbar) (hw0 : 0 ≤ w) (hww : w ≤ wbar)
    (hT : T1 P σ y ≠ ⊤) (hle : T1 P σ y ≤ hitZero P wbar w 0) (p : PubHistory)
    (hp : ∀ e ∈ p, 0 ≤ e.1) :
    (tenureState P wbar ju jo w ((if hidden1 P σ y then [] else [((T1 P σ y).toReal, y.2)]) ++
        p.map (fun e => ((T1 P σ y).toReal + e.1, e.2)))).2.2 =
      (if hidden1 P σ y then 0 else gain1 P wbar ju jo w σ y) +
        (tenureState P wbar ju jo (W1g P wbar ju jo w σ y) p).2.2 ∧
    hitZero P wbar
        (tenureState P wbar ju jo w ((if hidden1 P σ y then [] else [((T1 P σ y).toReal, y.2)]) ++
          p.map (fun e => ((T1 P σ y).toReal + e.1, e.2)))).1
        (tenureState P wbar ju jo w ((if hidden1 P σ y then [] else [((T1 P σ y).toReal, y.2)]) ++
          p.map (fun e => ((T1 P σ y).toReal + e.1, e.2)))).2.1 =
      ENNReal.ofReal (T1 P σ y).toReal +
        hitZero P wbar (tenureState P wbar ju jo (W1g P wbar ju jo w σ y) p).1
          (tenureState P wbar ju jo (W1g P wbar ju jo w σ y) p).2.1 := by
  set t1 := (T1 P σ y).toReal with ht1def
  have ht1 : 0 ≤ t1 := ENNReal.toReal_nonneg
  have hofT : ENNReal.ofReal t1 = T1 P σ y := ENNReal.ofReal_toReal hT
  set W1 := W1g P wbar ju jo w σ y with hW1
  have hshift : ∀ c : ℝ, (p.map (fun e => (t1 + e.1, e.2))).foldl (tStep P wbar ju jo)
      (W1, t1 + 0, c) = ((p.foldl (tStep P wbar ju jo) (W1, 0, 0)).1,
        t1 + (p.foldl (tStep P wbar ju jo) (W1, 0, 0)).2.1,
        c - 0 + (p.foldl (tStep P wbar ju jo) (W1, 0, 0)).2.2) :=
    fun c => foldl_shift P wbar ju jo t1 p W1 0 c 0
  have hnn : 0 ≤ (p.foldl (tStep P wbar ju jo) (W1, 0, 0)).2.1 :=
    foldl_time_nonneg P wbar ju jo p hp _ le_rfl
  have hstop : ∀ X : ℝ, hitZero P wbar X (t1 + (p.foldl (tStep P wbar ju jo) (W1, 0, 0)).2.1) =
      ENNReal.ofReal t1 + hitZero P wbar X (p.foldl (tStep P wbar ju jo) (W1, 0, 0)).2.1 :=
    fun X => hitZero_shift P wbar X t1 _ ht1 hnn
  simp only [tenureState_eq_foldl]
  by_cases hh : hidden1 P σ y = true
  · simp only [hh, if_true, List.nil_append, zero_add]
    have hW1' : W1 = flow P wbar w 0 t1 := by simp [hW1, W1g, hh, Wm1, ht1def]
    cases p with
    | nil =>
      simp only [List.map_nil, List.foldl_nil]
      refine ⟨by simp, ?_⟩
      rw [← hitZero_shift P wbar W1 t1 0 ht1 le_rfl, add_zero, hW1']
      exact (hitZero_flow P wbar w t1 hwb hw0 hww ht1 (hofT ▸ hle)).symm
    | cons e p' =>
      have hfold : (List.map (fun e => (t1 + e.1, e.2)) (e :: p')).foldl (tStep P wbar ju jo)
          (w, 0, 0) = (List.map (fun e => (t1 + e.1, e.2)) (e :: p')).foldl
            (tStep P wbar ju jo) (W1, t1 + 0, 0) := by
        simp only [List.map_cons, List.foldl_cons, add_zero]
        rw [tStep_flow P wbar ju jo w t1 0, ← hW1']
      rw [hfold, hshift 0]
      refine ⟨by simp, ?_⟩
      exact hstop _
  · have hh' : hidden1 P σ y = false := by simpa using hh
    simp only [hh', Bool.false_eq_true, if_false, List.singleton_append, List.foldl_cons]
    have hstep : tStep P wbar ju jo (w, 0, 0) (t1, y.2) =
        (W1, t1 + 0, gain1 P wbar ju jo w σ y) := by
      simp [tStep, hW1, W1g, gain1, hh', Wm1, ht1def]
    rw [hstep, hshift]
    refine ⟨by simp, ?_⟩
    exact hstop _

lemma stop_cons (hwb : 0 < wbar) (hw0 : 0 ≤ w) (hww : w ≤ wbar)
    (hT : T1 P σ y ≠ ⊤) (hle : T1 P σ y ≤ hitZero P wbar w 0) (h : AgentHistory)
    (hh : ∀ x ∈ h, 0 ≤ x.1) :
    (tenureContract P wbar ju jo w).stop (publicPart (a1 P σ y :: shiftH (T1 P σ y).toReal h)) =
      ENNReal.ofReal (T1 P σ y).toReal +
        (tenureContract P wbar ju jo (W1g P wbar ju jo w σ y)).stop (publicPart h) := by
  simp only [tenureContract]
  rw [publicPart_cons]
  exact (tenure_cons P σ y wbar ju jo w hwb hw0 hww hT hle _
    (publicPart_time_nonneg h hh)).2

lemma pay_cons (hwb : 0 < wbar) (hw0 : 0 ≤ w) (hww : w ≤ wbar)
    (hT : T1 P σ y ≠ ⊤) (hle : T1 P σ y ≤ hitZero P wbar w 0) (h : AgentHistory)
    (hh : ∀ x ∈ h, 0 ≤ x.1) (t : ℝ) (ht : (T1 P σ y).toReal ≤ t) :
    (tenureContract P wbar ju jo w).pay (publicPart (a1 P σ y :: shiftH (T1 P σ y).toReal h)) t =
      (if hidden1 P σ y then 0 else gain1 P wbar ju jo w σ y) +
        (tenureContract P wbar ju jo (W1g P wbar ju jo w σ y)).pay (publicPart h)
          (t - (T1 P σ y).toReal) := by
  have ht0 : ¬ t < 0 := not_lt.mpr ((ENNReal.toReal_nonneg).trans ht)
  have ht0' : ¬ t - (T1 P σ y).toReal < 0 := by push Not; linarith
  simp only [tenureContract, ht0, ht0', if_false]
  rw [publicPart_cons]
  exact (tenure_cons P σ y wbar ju jo w hwb hw0 hww hT hle _
    (publicPart_time_nonneg h hh)).1

lemma stop_nil : (tenureContract P wbar ju jo w).stop (publicPart (run P σ (consΩ y ω) 0).1) =
    hitZero P wbar w 0 := by
  simp [tenureContract, run_zero_eq, publicPart, tenureState]

lemma termTime_cons_stop (hθ : hitZero P wbar w 0 < T1 P σ y) :
    termTime P (tenureContract P wbar ju jo w) σ (consΩ y ω) ≤ hitZero P wbar w 0 := by
  unfold termTime
  refine (iInf_le _ 0).trans ?_
  rw [stop_nil, run_cons_one_time]
  rw [iInf_pos hθ, run_zero_eq]
  simp

lemma termTime_cons_cont (hwb : 0 < wbar) (hw0 : 0 ≤ w) (hww : w ≤ wbar)
    (hT : T1 P σ y ≠ ⊤) (hle : T1 P σ y ≤ hitZero P wbar w 0) :
    termTime P (tenureContract P wbar ju jo w) σ (consΩ y ω) =
      ENNReal.ofReal (T1 P σ y).toReal +
        termTime P (tenureContract P wbar ju jo (W1g P wbar ju jo w σ y)) (contStrat P σ y) ω := by
  unfold termTime
  rw [iInf_nat_split]
  have h0 : (⨅ (_ : (tenureContract P wbar ju jo w).stop (publicPart (run P σ (consΩ y ω) 0).1) <
      (run P σ (consΩ y ω) (0 + 1)).2), max (run P σ (consΩ y ω) 0).2
        ((tenureContract P wbar ju jo w).stop (publicPart (run P σ (consΩ y ω) 0).1))) = ⊤ := by
    rw [stop_nil, run_cons_one_time]
    exact iInf_neg (not_lt.mpr hle)
  rw [h0, top_inf_eq]
  have hk : ∀ k : ℕ,
      (⨅ (_ : (tenureContract P wbar ju jo w).stop (publicPart (run P σ (consΩ y ω) (k + 1)).1) <
        (run P σ (consΩ y ω) (k + 1 + 1)).2), max (run P σ (consΩ y ω) (k + 1)).2
          ((tenureContract P wbar ju jo w).stop (publicPart (run P σ (consΩ y ω) (k + 1)).1))) =
      ENNReal.ofReal (T1 P σ y).toReal +
        ⨅ (_ : (tenureContract P wbar ju jo (W1g P wbar ju jo w σ y)).stop
            (publicPart (run P (contStrat P σ y) ω k).1) < (run P (contStrat P σ y) ω (k + 1)).2),
          max (run P (contStrat P σ y) ω k).2
            ((tenureContract P wbar ju jo (W1g P wbar ju jo w σ y)).stop
              (publicPart (run P (contStrat P σ y) ω k).1)) := by
    intro k
    rw [run_cons P σ y ω hT (k + 1), run_cons P σ y ω hT k]
    simp only
    rw [stop_cons P σ y wbar ju jo w hwb hw0 hww hT hle _
      (run_hist_time_nonneg P _ ω k)]
    rw [ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top]
    by_cases hc : (tenureContract P wbar ju jo (W1g P wbar ju jo w σ y)).stop
        (publicPart (run P (contStrat P σ y) ω k).1) < (run P (contStrat P σ y) ω (k + 1)).2
    · rw [iInf_pos hc, iInf_pos hc]
      exact max_add_add_left _ _ _
    · rw [iInf_neg hc, iInf_neg hc]; simp
  simp only [hk]
  rw [← ENNReal.add_iInf]

lemma payPath_cons_zero (t : ℝ) (ht : ENNReal.ofReal t < T1 P σ y) :
    payPath P (tenureContract P wbar ju jo w) σ (consΩ y ω) t = 0 := by
  unfold payPath
  rw [numArrivals_cons_zero P σ y ω t ht, run_zero_eq]
  split_ifs with h
  · rfl
  · simp [tenureContract, h, publicPart, tenureState]

lemma payPath_cons (hwb : 0 < wbar) (hw0 : 0 ≤ w) (hww : w ≤ wbar)
    (hT : T1 P σ y ≠ ⊤) (hle : T1 P σ y ≤ hitZero P wbar w 0) (hω : IsGood P ω) (t : ℝ) :
    payPath P (tenureContract P wbar ju jo w) σ (consΩ y ω) t =
      if t < (T1 P σ y).toReal then 0 else
        (if hidden1 P σ y then 0 else gain1 P wbar ju jo w σ y) +
          payPath P (tenureContract P wbar ju jo (W1g P wbar ju jo w σ y)) (contStrat P σ y) ω
            (t - (T1 P σ y).toReal) := by
  have hofT : ENNReal.ofReal (T1 P σ y).toReal = T1 P σ y := ENNReal.ofReal_toReal hT
  by_cases ht : t < (T1 P σ y).toReal
  · rw [if_pos ht]
    rcases lt_or_ge t 0 with h0 | h0
    · unfold payPath; rw [if_pos h0]
    · apply payPath_cons_zero
      rw [← hofT]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).mpr ht
  · rw [if_neg ht]
    push Not at ht
    have ht0 : ¬ t < 0 := not_lt.mpr ((ENNReal.toReal_nonneg).trans ht)
    have ht0' : ¬ t - (T1 P σ y).toReal < 0 := by push Not; linarith
    unfold payPath
    rw [if_neg ht0, if_neg ht0', numArrivals_cons_succ P σ y ω hT hω t ht, run_cons P σ y ω hT]
    exact pay_cons P σ y wbar ju jo w hwb hw0 hww hT hle _ (run_hist_time_nonneg P _ ω _) t ht

end ConsTenure

/-! ### Splitting the agent's payoff at the first arrival -/

section ConsMain
variable (P : Params) (σ : Strategy) (y : ℝ × Bool) (ω : Omega) (wbar ju jo w : ℝ)

lemma flow_le_g (P : Params) (wbar W s t : ℝ) (hW : W ≤ wbar) : flow P wbar W s t ≤ wbar := by
  unfold flow
  have : 0 ≤ (wbar - W) * Real.exp (P.r * (t - s)) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  linarith

lemma W1g_le (hww : w ≤ wbar) : W1g P wbar ju jo w σ y ≤ wbar := by
  unfold W1g
  split_ifs <;> first | exact flow_le_g P wbar w 0 _ hww | exact min_le_right _ _

lemma gain1_nonneg : 0 ≤ gain1 P wbar ju jo w σ y := by
  unfold gain1
  split_ifs <;> first | exact P.Ru_pos.le | exact le_max_right _ _

lemma payPath_neg (γ : Contract) (σ' : Strategy) (ω' : Omega) (s : ℝ) (hs : s < 0) :
    payPath P γ σ' ω' s = 0 := by
  unfold payPath; rw [if_pos hs]

lemma payPath_nonneg_of_mono (γ : Contract) (σ' : Strategy) (ω' : Omega)
    (hm : Monotone (payPath P γ σ' ω')) (s : ℝ) : 0 ≤ payPath P γ σ' ω' s := by
  rcases lt_or_ge s 0 with h | h
  · rw [payPath_neg P γ σ' ω' s h]
  · have := hm (show (-1 : ℝ) ≤ s by linarith)
    rwa [payPath_neg P γ σ' ω' (-1) (by norm_num)] at this

lemma disc_cons_le (hwb : 0 < wbar) (hw0 : 0 ≤ w) (hww : w ≤ wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo)
    (hT : T1 P σ y ≠ ⊤) (hle : T1 P σ y ≤ hitZero P wbar w 0) (hω : IsGood P ω) :
    discPayment P (tenureContract P wbar ju jo w) σ (consΩ y ω) ≤
      ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal))) *
        (ENNReal.ofReal (if hidden1 P σ y then 0 else gain1 P wbar ju jo w σ y) +
          discPayment P (tenureContract P wbar ju jo (W1g P wbar ju jo w σ y))
            (contStrat P σ y) ω) := by
  set c1 := (if hidden1 P σ y then 0 else gain1 P wbar ju jo w σ y) with hc1def
  have hc1 : 0 ≤ c1 := by
    rw [hc1def]; split_ifs
    · exact le_rfl
    · exact gain1_nonneg P σ y wbar ju jo w
  have hg := payPath_mono_gen P (contStrat P σ y) wbar ju jo (W1g P wbar ju jo w σ y)
    (W1g_le P σ y wbar ju jo w hww) hju hjo ω hω
  have hfg : ∀ t, payPath P (tenureContract P wbar ju jo w) σ (consΩ y ω) t =
      if t < (T1 P σ y).toReal then 0 else c1 + payPath P (tenureContract P wbar ju jo
        (W1g P wbar ju jo w σ y)) (contStrat P σ y) ω (t - (T1 P σ y).toReal) :=
    payPath_cons P σ y ω wbar ju jo w hwb hw0 hww hT hle hω
  have hg0 := payPath_neg P (tenureContract P wbar ju jo (W1g P wbar ju jo w σ y))
    (contStrat P σ y) ω
  have hgnn := payPath_nonneg_of_mono P _ _ _ hg
  have hf : Monotone (payPath P (tenureContract P wbar ju jo w) σ (consΩ y ω)) := by
    intro a b hab
    rw [hfg a, hfg b]
    split_ifs with ha hb hb
    · exact le_rfl
    · linarith [hgnn (b - (T1 P σ y).toReal)]
    · exact absurd (lt_of_le_of_lt hab hb) ha
    · linarith [hg (show a - (T1 P σ y).toReal ≤ b - (T1 P σ y).toReal by linarith)]
  unfold discPayment
  rw [dif_pos hf, dif_pos hg]
  exact disc_shift_le _ _ hf hg _ c1 P.r ENNReal.toReal_nonneg hc1 hg0 hfg _ _
    (termTime_cons_cont P σ y ω wbar ju jo w hwb hw0 hww hT hle).le

lemma divert_cons_le (hwb : 0 < wbar) (hw0 : 0 ≤ w) (hww : w ≤ wbar)
    (hT : T1 P σ y ≠ ⊤) (hle : T1 P σ y ≤ hitZero P wbar w 0) :
    divertedCash P (tenureContract P wbar ju jo w) σ (consΩ y ω) ≤
      (if hidden1 P σ y then ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal)) * P.Ru)
        else 0) +
      ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal))) *
        divertedCash P (tenureContract P wbar ju jo (W1g P wbar ju jo w σ y))
          (contStrat P σ y) ω := by
  have hτ := termTime_cons_cont P σ y ω wbar ju jo w hwb hw0 hww hT hle
  unfold divertedCash
  rw [tsum_eq_zero_add' ENNReal.summable, ← ENNReal.tsum_mul_left]
  refine add_le_add ?_ (ENNReal.tsum_le_tsum fun k => ?_)
  · rw [arrival_cons_zero P σ y ω hT]
    simp only [a1, hidden1]
    split_ifs with h1 h2 <;> simp_all
  · rw [arrival_cons_succ P σ y ω hT k]
    rcases hk : arrival P (contStrat P σ y) ω k with _ | ⟨t, ch, rep⟩
    · simp
    · have ht0 : 0 ≤ t := by
        have := (arrival_some P _ ω k _ hk).2
        simp only at this
        rw [this]; exact ENNReal.toReal_nonneg
      simp only [Option.map_some]
      rw [hτ]
      split_ifs with h1 h2
      · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        apply le_of_eq; congr 1
        rw [show -(P.r * ((T1 P σ y).toReal + t)) = -(P.r * (T1 P σ y).toReal) + -(P.r * t) by ring,
          Real.exp_add]
        ring
      · exfalso; apply h2
        refine ⟨?_, h1.2⟩
        have h11 := h1.1
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ht0] at h11
        exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h11
      · exact bot_le
      · simp

lemma shirk_cons_le (hwb : 0 < wbar) (hw0 : 0 ≤ w) (hww : w ≤ wbar)
    (hT : T1 P σ y ≠ ⊤) (hle : T1 P σ y ≤ hitZero P wbar w 0) (hω : IsGood P ω) :
    shirkBenefit P (tenureContract P wbar ju jo w) σ (consΩ y ω) ≤ stageShirk P wbar w σ y +
      ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal))) *
        shirkBenefit P (tenureContract P wbar ju jo (W1g P wbar ju jo w σ y))
          (contStrat P σ y) ω := by
  have hτ := termTime_cons_cont P σ y ω wbar ju jo w hwb hw0 hww hT hle
  set t1 := (T1 P σ y).toReal with ht1def
  have ht1 : 0 ≤ t1 := ENNReal.toReal_nonneg
  have hofT : ENNReal.ofReal t1 = T1 P σ y := ENNReal.ofReal_toReal hT
  set τ' := termTime P (tenureContract P wbar ju jo (W1g P wbar ju jo w σ y))
    (contStrat P σ y) ω with hτ'
  set e := ENNReal.ofReal (Real.exp (-(P.r * t1))) with he
  set ψ : ℝ → ℝ≥0∞ := fun s => if effortAt P (contStrat P σ y) ω s then 0
    else ENNReal.ofReal (Real.exp (-(P.r * s)) * P.c) with hψ
  set B := (fun t : ℝ => t - t1) ⁻¹' (employed τ' ∩ Ioi 0) with hB
  have hmeasB : MeasurableSet B :=
    (measurable_sub_const t1) ((measurableSet_employed τ').inter measurableSet_Ioi)
  have hsub : employed (termTime P (tenureContract P wbar ju jo w) σ (consΩ y ω)) ⊆
      employed (min (hitZero P wbar w 0) (T1 P σ y)) ∪ ({t1} ∪ B) := by
    intro t ht
    have ht2 : ENNReal.ofReal t ≤ termTime P (tenureContract P wbar ju jo w) σ (consΩ y ω) :=
      ht.2
    rw [hτ] at ht2
    rcases lt_trichotomy t t1 with h | h | h
    · left
      refine ⟨ht.1, ?_⟩
      rw [min_eq_right hle, ← hofT]
      exact ENNReal.ofReal_le_ofReal h.le
    · right; left; exact h
    · right; right
      refine ⟨⟨sub_nonneg.mpr h.le, ?_⟩, sub_pos.mpr h⟩
      have hsplit : ENNReal.ofReal t = ENNReal.ofReal t1 + ENNReal.ofReal (t - t1) := by
        rw [← ENNReal.ofReal_add ht1 (by linarith)]; congr 1; ring
      rw [hsplit] at ht2
      exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp ht2
  have hmp : MeasurePreserving (fun t : ℝ => t - t1) volume volume :=
    measurePreserving_sub_right volume t1
  have hemb : MeasurableEmbedding (fun t : ℝ => t - t1) :=
    (MeasurableEquiv.subRight t1).measurableEmbedding
  have htrans : ∫⁻ t in (fun t : ℝ => t - t1) ⁻¹' employed τ', e * ψ (t - t1) =
      ∫⁻ s in employed τ', e * ψ s :=
    hmp.setLIntegral_comp_preimage_emb hemb (fun s => e * ψ s) (employed τ')
  unfold shirkBenefit
  calc _ ≤ ∫⁻ t in employed (min (hitZero P wbar w 0) (T1 P σ y)) ∪ ({t1} ∪ B),
          (if effortAt P σ (consΩ y ω) t then 0
            else ENNReal.ofReal (Real.exp (-(P.r * t)) * P.c)) := lintegral_mono_set hsub
    _ ≤ (∫⁻ t in employed (min (hitZero P wbar w 0) (T1 P σ y)),
          (if effortAt P σ (consΩ y ω) t then 0
            else ENNReal.ofReal (Real.exp (-(P.r * t)) * P.c))) +
        ((∫⁻ t in {t1}, (if effortAt P σ (consΩ y ω) t then 0
            else ENNReal.ofReal (Real.exp (-(P.r * t)) * P.c))) +
         ∫⁻ t in B, (if effortAt P σ (consΩ y ω) t then 0
            else ENNReal.ofReal (Real.exp (-(P.r * t)) * P.c))) :=
        (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
    _ = stageShirk P wbar w σ y + (0 + ∫⁻ t in B, e * ψ (t - t1)) := by
        congr 1
        · unfold stageShirk
          apply setLIntegral_congr_fun (measurableSet_employed _)
          intro t ht
          have ht2 : ENNReal.ofReal t ≤ min (hitZero P wbar w 0) (T1 P σ y) := ht.2
          simp only
          rw [effortAt_cons_le P σ y ω t (ht2.trans (min_le_right _ _))]
        · congr 1
          · exact setLIntegral_measure_zero _ _ (by simp)
          · apply setLIntegral_congr_fun hmeasB
            intro t ht
            have hpos : 0 < t - t1 := ht.2
            have htt : t1 < t := by linarith
            simp only [hψ]
            rw [effortAt_cons_gt P σ y ω hT hω t htt]
            split_ifs
            · simp
            · rw [he, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
              congr 1
              rw [show -(P.r * t) = -(P.r * t1) + -(P.r * (t - t1)) by ring, Real.exp_add]
              ring
    _ ≤ stageShirk P wbar w σ y + ∫⁻ t in (fun t : ℝ => t - t1) ⁻¹' employed τ', e * ψ (t - t1) := by
        rw [zero_add]
        exact add_le_add le_rfl (lintegral_mono_set (preimage_mono inter_subset_left))
    _ = _ := by
        rw [htrans, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-! ### The case without a continuation -/

lemma theta_lt_T1 (hne : ¬ (T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤))
    (hT : T1 P σ y ≠ ⊤) : hitZero P wbar w 0 < T1 P σ y := by
  by_contra h; push Not at h; exact hne ⟨h, hT⟩

lemma termTime_cons_le_min (hne : ¬ (T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤)) :
    termTime P (tenureContract P wbar ju jo w) σ (consΩ y ω) ≤
      min (hitZero P wbar w 0) (T1 P σ y) := by
  by_cases hT : T1 P σ y = ⊤
  · rw [hT, min_top_right]
    by_cases hθ : hitZero P wbar w 0 = ⊤
    · rw [hθ]; exact le_top
    · exact termTime_cons_stop P σ y ω wbar ju jo w (by rw [hT]; exact lt_top_iff_ne_top.mpr hθ)
  · have hθ := theta_lt_T1 P σ y wbar w hne hT
    have h1 := termTime_cons_stop P σ y ω wbar ju jo w hθ
    exact le_min h1 (h1.trans hθ.le)

lemma divert_cons_zero (hne : ¬ (T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤)) :
    divertedCash P (tenureContract P wbar ju jo w) σ (consΩ y ω) = 0 := by
  unfold divertedCash
  apply ENNReal.tsum_eq_zero.mpr
  intro k
  rcases hk : arrival P σ (consΩ y ω) k with _ | ⟨t, ch, rep⟩
  · rfl
  · obtain ⟨hne', ht⟩ := arrival_some P σ (consΩ y ω) k _ hk
    have hge := run_cons_ge P σ y ω (k + 1) (Nat.succ_pos k)
    have hT : T1 P σ y ≠ ⊤ := ne_top_of_le_ne_top hne' hge
    have hθ := theta_lt_T1 P σ y wbar w hne hT
    have hlt := (termTime_cons_stop P σ y ω wbar ju jo w hθ).trans_lt hθ
    have hofr : ENNReal.ofReal t = (run P σ (consΩ y ω) (k + 1)).2 := by
      simp only at ht; rw [ht, ENNReal.ofReal_toReal hne']
    show (if ENNReal.ofReal t ≤ termTime P (tenureContract P wbar ju jo w) σ (consΩ y ω) ∧
      ch = true ∧ rep = false then ENNReal.ofReal (Real.exp (-(P.r * t)) * P.Ru) else 0) = 0
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact absurd (h1.trans_lt hlt) (not_lt.mpr (hofr ▸ hge))

lemma disc_cons_zero (hne : ¬ (T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤)) :
    discPayment P (tenureContract P wbar ju jo w) σ (consΩ y ω) = 0 := by
  unfold discPayment
  split_ifs with hf
  · by_cases hT : T1 P σ y = ⊤
    · have hz : ∀ t, payPath P (tenureContract P wbar ju jo w) σ (consΩ y ω) t = 0 := fun t => by
        rcases lt_or_ge t 0 with h | h
        · exact payPath_neg P _ _ _ t h
        · exact payPath_cons_zero P σ y ω wbar ju jo w t (by rw [hT]; exact ENNReal.ofReal_lt_top)
      apply setLIntegral_measure_zero
      have hU : employed (termTime P (tenureContract P wbar ju jo w) σ (consΩ y ω)) ⊆
          ⋃ n : ℕ, Iic (n : ℝ) := fun t _ => mem_iUnion.mpr ⟨⌈t⌉₊, Nat.le_ceil t⟩
      refine measure_mono_null hU (measure_iUnion_null fun n => ?_)
      exact stieltjes_Iic_zero _ hf ((n : ℝ) + 1) (fun t _ => hz t) n (by linarith)
    · have hθ := theta_lt_T1 P σ y wbar w hne hT
      have hlt := (termTime_cons_stop P σ y ω wbar ju jo w hθ).trans_lt hθ
      have hofT : ENNReal.ofReal (T1 P σ y).toReal = T1 P σ y := ENNReal.ofReal_toReal hT
      refine stieltjes_int_zero _ hf (T1 P σ y).toReal (fun t ht => ?_) _ (by rw [hofT]; exact hlt) _
      rcases lt_or_ge t 0 with h | h
      · exact payPath_neg P _ _ _ t h
      · apply payPath_cons_zero
        rw [← hofT]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h).mpr ht
  · rfl

lemma shirk_cons_le_stage (hne : ¬ (T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤)) :
    shirkBenefit P (tenureContract P wbar ju jo w) σ (consΩ y ω) ≤ stageShirk P wbar w σ y := by
  have hle := termTime_cons_le_min P σ y ω wbar ju jo w hne
  unfold shirkBenefit stageShirk
  calc _ ≤ ∫⁻ t in employed (min (hitZero P wbar w 0) (T1 P σ y)),
          (if effortAt P σ (consΩ y ω) t then 0
            else ENNReal.ofReal (Real.exp (-(P.r * t)) * P.c)) :=
        lintegral_mono_set (fun t ht => ⟨ht.1, ht.2.trans hle⟩)
    _ = _ := by
        apply setLIntegral_congr_fun (measurableSet_employed _)
        intro t ht
        have ht2 : ENNReal.ofReal t ≤ min (hitZero P wbar w 0) (T1 P σ y) := ht.2
        simp only
        rw [effortAt_cons_le P σ y ω t (ht2.trans (min_le_right _ _))]

end ConsMain

/-- Pathwise first-arrival recursion of the agent's payoff under a tenure contract. -/
theorem Xa_cons_le (P : Params) (wbar ju jo w : ℝ) (hwb : 0 < wbar) (hw0 : 0 ≤ w)
    (hww : w ≤ wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo) (σ : Strategy)
    (y : ℝ × Bool) (hy : 0 < y.1) (ω : Omega) (hω : IsGood P ω) :
    Xa P (tenureContract P wbar ju jo w) σ (consΩ y ω) ≤ stageShirk P wbar w σ y +
      (if T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤ then
        ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal))) *
          (ENNReal.ofReal (gain1 P wbar ju jo w σ y) +
            Xa P (tenureContract P wbar ju jo (W1g P wbar ju jo w σ y)) (contStrat P σ y) ω)
       else 0) := by
  unfold Xa
  split_ifs with hc
  · obtain ⟨hle, hT⟩ := hc
    have hD := divert_cons_le P σ y ω wbar ju jo w hwb hw0 hww hT hle
    have hP := disc_cons_le P σ y ω wbar ju jo w hwb hw0 hww hju hjo hT hle hω
    have hS := shirk_cons_le P σ y ω wbar ju jo w hwb hw0 hww hT hle hω
    refine (add_le_add (add_le_add hD hP) hS).trans (le_of_eq ?_)
    by_cases hh : hidden1 P σ y = true
    · have hg : gain1 P wbar ju jo w σ y = P.Ru := by simp [gain1, hh]
      simp only [hh, if_true, hg, ENNReal.ofReal_zero]
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      ring
    · simp only [hh, Bool.false_eq_true, if_false, ENNReal.ofReal_zero]
      ring
  · rw [divert_cons_zero P σ y ω wbar ju jo w hc, disc_cons_zero P σ y ω wbar ju jo w hc,
      zero_add, zero_add, add_zero]
    exact shirk_cons_le_stage P σ y ω wbar ju jo w hc

/-- A pathwise bound on the agent's payoff under a tenure contract, uniform in the strategy. -/
theorem Xa_le_bound (P : Params) (wbar ju jo w : ℝ) (hwb : 0 < wbar) (hw0 : 0 ≤ w)
    (hww : w ≤ wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo) (σ : Strategy) (ω : Omega)
    (hω : IsGood P ω) :
    Xa P (tenureContract P wbar ju jo w) σ ω ≤
      ENNReal.ofReal (P.Ru + ju + jo) * Zsum P ω + ENNReal.ofReal (P.c / P.r) := by
  unfold Xa
  exact Xa_bound_gen P σ wbar ju jo w hww hju hjo ω hω

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Good.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

lemma stepLaw_nonpos (P : Params) : stepLaw P {y | y.1 ≤ 0} = 0 := by
  have hS : MeasurableSet {y : ℝ × Bool | y.1 ≤ 0} :=
    measurableSet_le measurable_fst measurable_const
  rw [← lintegral_indicator_one hS, lintegral_stepLaw P _ ((measurable_one).indicator hS)]
  apply setLIntegral_eq_zero measurableSet_Ioi
  intro x hx
  have hx' : ¬ x ≤ 0 := not_le.mpr hx
  simp [Set.indicator, hx']

lemma ae_clock_pos (P : Params) : ∀ᵐ ω ∂(law P), ∀ k, 0 < (ω k).1 := by
  rw [ae_all_iff]
  intro k
  have hmp : MeasurePreserving (fun ω : Omega => ω k) (law P) (stepLaw P) :=
    measurePreserving_eval_infinitePi (fun _ => stepLaw P) k
  have : (law P) {ω | ¬ 0 < (ω k).1} = 0 := by
    have hS : MeasurableSet {y : ℝ × Bool | y.1 ≤ 0} :=
      measurableSet_le measurable_fst measurable_const
    have := hmp.measure_preimage hS.nullMeasurableSet
    simp only [Set.preimage_setOf_eq] at this
    simp only [not_lt]
    rw [this, stepLaw_nonpos]
  exact measure_eq_zero_iff_ae_notMem.mp this |>.mono (fun ω h => by simpa using h)

lemma ae_sT_tendsto (P : Params) : ∀ᵐ ω ∂(law P), Tendsto (sT P ω) atTop atTop := by
  have hfin := ae_lt_top (measurable_Zsum P) (lintegral_Zsum_ne_top P)
  filter_upwards [hfin] with ω hω
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h2 : Tendsto (fun n => Real.exp (-(P.r * sT P ω (n + 1)))) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simpa [Function.comp_def, ENNReal.toReal_ofReal (Real.exp_pos _).le] using this
  have h3 : Tendsto (fun n => Real.exp (-(P.r * sT P ω (n + 1)))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h2, Eventually.of_forall (fun n => Real.exp_pos _)⟩
  have h4 := Real.tendsto_log_nhdsGT_zero.comp h3
  simp only [Function.comp_def, Real.log_exp] at h4
  have h5 : Tendsto (fun n => sT P ω (n + 1)) atTop atTop := by
    have := (tendsto_neg_atBot_atTop.comp h4)
    have h6 := this.atTop_div_const P.r_pos
    refine h6.congr (fun n => ?_)
    simp only [Function.comp_def, neg_neg]
    field_simp [P.r_pos.ne']
  exact (tendsto_add_atTop_iff_nat 1).mp h5

lemma ae_good (P : Params) : ∀ᵐ ω ∂(law P), IsGood P ω := by
  filter_upwards [ae_clock_pos P, ae_sT_tendsto P] with ω h1 h2
  exact ⟨h1, h2⟩

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Ana.lean =====

namespace DoubleMoralHazard.Baseline
open Set Filter Topology

/-- Generic value-function equation for a tenure contract with threshold `wbar` and jumps
`ju` (u-arrivals), `jo` (o-arrivals). Scenario i is the instance (w̄ⁱ, jumps of γⁱ). -/
def IsSolG (P : Params) (wbar ju jo : ℝ) (F : ℝ → ℝ) : Prop :=
  ContinuousOn F (Ici 0) ∧
  (∀ w, wbar ≤ w → F w = F wbar - (w - wbar)) ∧
  (∀ w ∈ Ico 0 wbar, DifferentiableWithinAt ℝ F (Ici 0) w ∧
    P.r * F w = P.r * P.Vbar + P.mu * P.p * (F (w + ju) - F w)
      + P.mu * (1 - P.p) * (F (w + jo) - F w)
      + P.r * (w - wbar) * derivWithin F (Ici 0) w) ∧
  F 0 = 0

/-- Time for the flow started at `w ∈ [0, wbar)` to reach `0`. -/
noncomputable def hitT (P : Params) (wbar w : ℝ) : ℝ := Real.log (wbar / (wbar - w)) / P.r

lemma hitT_nonneg (P : Params) (wbar w : ℝ) (hwb : 0 < wbar) (hw0 : 0 ≤ w) (hw1 : w < wbar) :
    0 ≤ hitT P wbar w := by
  unfold hitT
  apply div_nonneg _ P.r_pos.le
  apply Real.log_nonneg
  rw [le_div_iff₀ (by linarith)]; linarith

lemma exp_r_hitT (P : Params) (wbar w : ℝ) (hwb : 0 < wbar) (hw1 : w < wbar) :
    Real.exp (P.r * hitT P wbar w) = wbar / (wbar - w) := by
  unfold hitT
  rw [mul_div_cancel₀ _ P.r_pos.ne', Real.exp_log (div_pos hwb (by linarith))]

lemma flow_zero_eq (P : Params) (wbar w t : ℝ) :
    flow P wbar w 0 t = wbar - (wbar - w) * Real.exp (P.r * t) := by
  simp [flow]

lemma ana_agent (P : Params) (wbar ju jo w : ℝ) (hwb : 0 < wbar)
    (hj : P.r * wbar = P.mu * (P.p * ju + (1 - P.p) * jo)) (hw0 : 0 ≤ w) (hw1 : w < wbar) :
    ∫ t in (0 : ℝ)..(hitT P wbar w), P.mu * Real.exp (-((P.mu + P.r) * t)) *
      (flow P wbar w 0 t + (P.p * ju + (1 - P.p) * jo)) = w := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) (hitT P wbar w),
      HasDerivAt (fun t => -wbar * Real.exp (-((P.mu + P.r) * t))
        + (wbar - w) * Real.exp (-(P.mu * t)))
      (P.mu * Real.exp (-((P.mu + P.r) * x)) *
        (flow P wbar w 0 x + (P.p * ju + (1 - P.p) * jo))) x := by
    intro x _
    have h1 : HasDerivAt (fun t => -((P.mu + P.r) * t)) (-((P.mu + P.r) * 1)) x :=
      ((hasDerivAt_id x).const_mul _).neg
    have h2 : HasDerivAt (fun t => -(P.mu * t)) (-(P.mu * 1)) x :=
      ((hasDerivAt_id x).const_mul _).neg
    have h3 := ((h1.exp).const_mul (-wbar)).add ((h2.exp).const_mul (wbar - w))
    refine h3.congr_deriv ?_
    rw [flow_zero_eq]
    have he : Real.exp (-(P.mu * x)) = Real.exp (-((P.mu + P.r) * x)) * Real.exp (P.r * x) := by
      rw [← Real.exp_add]; ring_nf
    rw [he]
    linear_combination (Real.exp (-((P.mu + P.r) * x))) * hj
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by unfold flow; fun_prop : Continuous (fun t => P.mu * Real.exp (-((P.mu + P.r) * t)) *
      (flow P wbar w 0 t + (P.p * ju + (1 - P.p) * jo)))).intervalIntegrable _ _)]
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
  have hX := exp_r_hitT P wbar w hwb hw1
  have he : Real.exp (-(P.mu * hitT P wbar w)) =
      Real.exp (-((P.mu + P.r) * hitT P wbar w)) * Real.exp (P.r * hitT P wbar w) := by
    rw [← Real.exp_add]; ring_nf
  rw [he, hX]
  have hD : wbar - w ≠ 0 := by linarith
  field_simp
  ring

lemma ana_principal (P : Params) (wbar ju jo : ℝ) (F : ℝ → ℝ) (hF : IsSolG P wbar ju jo F)
    (hwb : 0 < wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w < wbar) :
    F w = ∫ t in (0 : ℝ)..(hitT P wbar w), Real.exp (-((P.mu + P.r) * t)) *
      (P.r * P.Vbar + P.mu * (P.p * F (flow P wbar w 0 t + ju)
        + (1 - P.p) * F (flow P wbar w 0 t + jo))) := by
  obtain ⟨hcont, hext, hode, hF0⟩ := hF
  have hr := P.r_pos
  have hT0 := hitT_nonneg P wbar w hwb hw0 hw1
  have hX := exp_r_hitT P wbar w hwb hw1
  have hDpos : 0 < wbar - w := by linarith
  have hφc : Continuous (fun t => flow P wbar w 0 t) := by unfold flow; fun_prop
  have hφnn : ∀ t ∈ Icc 0 (hitT P wbar w), 0 ≤ flow P wbar w 0 t := by
    intro t ht; rw [flow_zero_eq]
    have : Real.exp (P.r * t) ≤ wbar / (wbar - w) := by
      rw [← hX]; exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
    rw [le_div_iff₀ hDpos] at this; nlinarith
  have hφpos : ∀ t ∈ Ioo 0 (hitT P wbar w), 0 < flow P wbar w 0 t := by
    intro t ht; rw [flow_zero_eq]
    have : Real.exp (P.r * t) < wbar / (wbar - w) := by
      rw [← hX]; exact Real.exp_lt_exp.mpr (by nlinarith [ht.2])
    rw [lt_div_iff₀ hDpos] at this; nlinarith
  have hφle : ∀ t ∈ Ioo 0 (hitT P wbar w), flow P wbar w 0 t ≤ w := by
    intro t ht; rw [flow_zero_eq]
    have : 1 ≤ Real.exp (P.r * t) := Real.one_le_exp (by nlinarith [ht.1])
    nlinarith
  have hGc : ContinuousOn (fun t => Real.exp (-((P.mu + P.r) * t)) * F (flow P wbar w 0 t))
      (Icc 0 (hitT P wbar w)) := by
    apply ContinuousOn.mul (by fun_prop)
    exact hcont.comp hφc.continuousOn (fun t ht => mem_Ici.mpr (hφnn t ht))
  have hGd : ∀ t ∈ Ioo 0 (hitT P wbar w),
      HasDerivAt (fun t => Real.exp (-((P.mu + P.r) * t)) * F (flow P wbar w 0 t))
        (-(Real.exp (-((P.mu + P.r) * t)) *
          (P.r * P.Vbar + P.mu * (P.p * F (flow P wbar w 0 t + ju)
            + (1 - P.p) * F (flow P wbar w 0 t + jo))))) t := by
    intro t ht
    have hmem : flow P wbar w 0 t ∈ Ico 0 wbar :=
      ⟨(hφpos t ht).le, lt_of_le_of_lt (hφle t ht) hw1⟩
    obtain ⟨hdw, hE⟩ := hode _ hmem
    have hFd : HasDerivAt F (derivWithin F (Ici 0) (flow P wbar w 0 t)) (flow P wbar w 0 t) :=
      hdw.hasDerivWithinAt.hasDerivAt (Ici_mem_nhds (hφpos t ht))
    have hφd : HasDerivAt (fun t => flow P wbar w 0 t)
        (-((wbar - w) * (Real.exp (P.r * t) * (P.r * 1)))) t := by
      have := (((hasDerivAt_id t).const_mul P.r).exp.const_mul (wbar - w)).const_sub wbar
      refine (this.congr_deriv (by simp)).congr_of_eventuallyEq ?_
      exact Eventually.of_forall (fun s => by simp [flow_zero_eq])
    have h1 : HasDerivAt (fun t => -((P.mu + P.r) * t)) (-((P.mu + P.r) * 1)) t :=
      ((hasDerivAt_id t).const_mul _).neg
    have hprod := (h1.exp).mul (hFd.comp t hφd)
    refine hprod.congr_deriv ?_
    have hφt := flow_zero_eq P wbar w t
    simp only [Function.comp_apply]
    linear_combination (-(Real.exp (-((P.mu + P.r) * t)))) * hE
      - Real.exp (-((P.mu + P.r) * t)) * P.r * derivWithin F (Ici 0) (flow P wbar w 0 t) * hφt
  have hgc : ContinuousOn (fun t => -(Real.exp (-((P.mu + P.r) * t)) *
          (P.r * P.Vbar + P.mu * (P.p * F (flow P wbar w 0 t + ju)
            + (1 - P.p) * F (flow P wbar w 0 t + jo))))) (Icc 0 (hitT P wbar w)) := by
    have hju' : ContinuousOn (fun t => F (flow P wbar w 0 t + ju)) (Icc 0 (hitT P wbar w)) :=
      hcont.comp (hφc.add continuous_const).continuousOn
        (fun t ht => mem_Ici.mpr (by have := hφnn t ht; linarith))
    have hjo' : ContinuousOn (fun t => F (flow P wbar w 0 t + jo)) (Icc 0 (hitT P wbar w)) :=
      hcont.comp (hφc.add continuous_const).continuousOn
        (fun t ht => mem_Ici.mpr (by have := hφnn t ht; linarith))
    apply ContinuousOn.neg
    apply ContinuousOn.mul (by fun_prop)
    exact continuousOn_const.add (continuousOn_const.mul
      ((continuousOn_const.mul hju').add (continuousOn_const.mul hjo')))
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT0 hGc hGd
    (hgc.intervalIntegrable_of_Icc hT0)
  rw [intervalIntegral.integral_neg] at key
  have hφT : flow P wbar w 0 (hitT P wbar w) = 0 := by
    rw [flow_zero_eq, hX]; field_simp; ring
  have hφ0 : flow P wbar w 0 0 = w := by rw [flow_zero_eq]; simp
  simp only [hφT, hφ0, hF0, mul_zero, neg_zero, Real.exp_zero, one_mul, zero_sub] at key
  linarith

lemma ana_wbar (P : Params) (wbar ju jo : ℝ) (F : ℝ → ℝ) (hF : IsSolG P wbar ju jo F)
    (hwb : 0 < wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo)
    (hj : P.r * wbar = P.mu * (P.p * ju + (1 - P.p) * jo))
    (hconc : ConcaveOn ℝ (Ici 0) F) (hdiff : DifferentiableOn ℝ F (Ici 0))
    (hder : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w) :
    F wbar = P.Vbar - wbar := by
  obtain ⟨hcont, hext, hode, hF0⟩ := hF
  have hr := P.r_pos
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.mono (Icc_subset_Ici_self : Icc (0 : ℝ) wbar ⊆ Ici 0))
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 ⟨le_rfl, hwb.le⟩)
  set M := 1 + 2 * C / wbar with hM
  have hbd : ∀ w ∈ Ioo (wbar / 2) wbar, |derivWithin F (Ici 0) w| ≤ M := by
    intro w hw
    have hw0 : 0 < w := by linarith [hw.1]
    have h1 := hder w hw0.le
    have h2 := hconc.derivWithin_le_slope (x := 0) (y := w) (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr hw0.le) hw0 (hdiff w (mem_Ici.mpr hw0.le))
    rw [slope_def_field, hF0, sub_zero, sub_zero] at h2
    have hFw : F w ≤ C := (abs_le.mp (by simpa using hC w ⟨hw0.le, hw.2.le⟩)).2
    have h3 : F w / w ≤ 2 * C / wbar := by
      rw [div_le_div_iff₀ hw0 hwb]; nlinarith [hw.1]
    have h4 : 0 ≤ 2 * C / wbar := by positivity
    rw [abs_le]; constructor <;> linarith
  have hT1 : Tendsto (fun w => P.r * (w - wbar) * derivWithin F (Ici 0) w) (𝓝[<] wbar) (𝓝 0) := by
    have hlim : Tendsto (fun w => P.r * (wbar - w) * M) (𝓝[<] wbar) (𝓝 0) := by
      have : Tendsto (fun w => P.r * (wbar - w) * M) (𝓝 wbar) (𝓝 (P.r * (wbar - wbar) * M)) :=
        ((by fun_prop : Continuous (fun w => P.r * (wbar - w) * M)).tendsto wbar)
      simpa using this.mono_left nhdsWithin_le_nhds
    apply squeeze_zero_norm' _ hlim
    have hmem : Ioo (wbar / 2) wbar ∈ 𝓝[<] wbar := Ioo_mem_nhdsLT (by linarith)
    filter_upwards [hmem] with w hw
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr, abs_of_neg (by linarith [hw.2])]
    have := hbd w hw
    have : 0 ≤ P.r * -(w - wbar) := by nlinarith [hw.2]
    nlinarith
  have hFa : ∀ x, 0 < x → ContinuousAt F x := fun x hx => hcont.continuousAt (Ici_mem_nhds hx)
  have hcA : ContinuousAt (fun w => P.r * F w - P.r * P.Vbar - P.mu * P.p * (F (w + ju) - F w)
      - P.mu * (1 - P.p) * (F (w + jo) - F w)) wbar := by
    have a1 := hFa wbar hwb
    have a2 : ContinuousAt (fun w => F (w + ju)) wbar :=
      ContinuousAt.comp (g := F) (f := fun w => w + ju) (x := wbar)
        (hFa (wbar + ju) (by linarith)) (continuous_add_right ju).continuousAt
    have a3 : ContinuousAt (fun w => F (w + jo)) wbar :=
      ContinuousAt.comp (g := F) (f := fun w => w + jo) (x := wbar)
        (hFa (wbar + jo) (by linarith)) (continuous_add_right jo).continuousAt
    exact ((((continuousAt_const.mul a1).sub continuousAt_const).sub
      (continuousAt_const.mul (a2.sub a1))).sub (continuousAt_const.mul (a3.sub a1)))
  have hT2 := hcA.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio wbar))
  have heq : (fun w => P.r * F w - P.r * P.Vbar - P.mu * P.p * (F (w + ju) - F w)
      - P.mu * (1 - P.p) * (F (w + jo) - F w)) =ᶠ[𝓝[<] wbar]
      (fun w => P.r * (w - wbar) * derivWithin F (Ici 0) w) := by
    have hmem : Ioo 0 wbar ∈ 𝓝[<] wbar := Ioo_mem_nhdsLT hwb
    filter_upwards [hmem] with w hw
    have := (hode w ⟨hw.1.le, hw.2⟩).2
    linarith
  have hlim0 := tendsto_nhds_unique (hT2.congr' heq) hT1
  rw [hext (wbar + ju) (by linarith), hext (wbar + jo) (by linarith)] at hlim0
  have h5 : P.r * (F wbar - (P.Vbar - wbar)) = 0 := by linear_combination hlim0 + hj
  rcases mul_eq_zero.mp h5 with h | h
  · linarith
  · linarith

lemma isSolG_of_1 (P : Params) (F : ℝ → ℝ) (hF : IsSol1 P F) : IsSolG P P.wbar1 P.Ru 0 F := by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  refine ⟨h1, h2, fun w hw => ⟨(h3 w hw).1, ?_⟩, h4⟩
  have := (h3 w hw).2
  simp only [add_zero, sub_self, mul_zero]
  linarith

lemma isSolG_of_2 (P : Params) (F : ℝ → ℝ) (hF : IsSol2 P F) :
    IsSolG P P.wbar2 P.Ru P.betaO F := hF

lemma isSolG_of_3 (P : Params) (F : ℝ → ℝ) (hF : IsSol3 P F) :
    IsSolG P P.wbar3 P.beta P.beta F := by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  refine ⟨h1, h2, fun w hw => ⟨(h3 w hw).1, ?_⟩, h4⟩
  have := (h3 w hw).2
  linear_combination this

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Conv.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

lemma dT_pos_eq (P : Params) (x : ℝ) (b : Bool) (hx : 0 < x) : dT P (x, b) = x / P.mu := by
  simp [dT, max_eq_left hx.le]

lemma measurable_dT (P : Params) : Measurable (fun y : ℝ × Bool => dT P y) :=
  (measurable_fst.max measurable_const).div_const _

/-- Generic one-stage integral, finite horizon `T`. -/
lemma stage_fin (P : Params) (T : ℝ) (hT : 0 ≤ T) (φ : ℝ → Bool → ℝ)
    (hφ : ∀ t ∈ Icc 0 T, ∀ b, 0 ≤ φ t b) (hc : ∀ b, ContinuousOn (fun t => φ t b) (Icc 0 T)) :
    ∫⁻ y, (if ENNReal.ofReal T < ENNReal.ofReal (dT P y) then 0 else
      ENNReal.ofReal (Real.exp (-(P.r * dT P y)) * φ (dT P y) y.2)) ∂(stepLaw P) =
    ENNReal.ofReal (∫ t in (0 : ℝ)..T, P.mu * Real.exp (-((P.mu + P.r) * t)) *
      (P.p * φ t true + (1 - P.p) * φ t false)) := by
  have hmu := P.mu_pos
  have hr := P.r_pos
  have hp0 := P.p_pos
  have hp1 := P.p_lt_one
  -- clamped version
  set ψ : ℝ → Bool → ℝ := fun t b => φ (projIcc 0 T hT t) b with hψ
  have hψc : ∀ b, Continuous (fun t => ψ t b) := fun b =>
    (hc b).comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun t => Subtype.mem _)
  have hψn : ∀ t b, 0 ≤ ψ t b := fun t b => hφ _ (Subtype.mem _) b
  have hψeq : ∀ t ∈ Icc 0 T, ∀ b, ψ t b = φ t b := by
    intro t ht b; simp only [hψ, projIcc_of_mem hT ht]
  -- replace φ by ψ in the integrand
  have hcongr : ∀ y : ℝ × Bool, (if ENNReal.ofReal T < ENNReal.ofReal (dT P y) then 0 else
      ENNReal.ofReal (Real.exp (-(P.r * dT P y)) * φ (dT P y) y.2)) =
      (if ENNReal.ofReal T < ENNReal.ofReal (dT P y) then 0 else
      ENNReal.ofReal (Real.exp (-(P.r * dT P y)) * ψ (dT P y) y.2)) := by
    intro y
    split_ifs with h
    · rfl
    · have hd : dT P y ≤ T := by
        rw [not_lt, ENNReal.ofReal_le_ofReal_iff hT] at h; exact h
      rw [hψeq _ ⟨dT_nonneg P y, hd⟩]
  simp only [hcongr]
  have hmeas : Measurable (fun y : ℝ × Bool => if ENNReal.ofReal T < ENNReal.ofReal (dT P y)
      then 0 else ENNReal.ofReal (Real.exp (-(P.r * dT P y)) * ψ (dT P y) y.2)) := by
    refine Measurable.ite (measurableSet_lt measurable_const
      (ENNReal.measurable_ofReal.comp (measurable_dT P))) measurable_const ?_
    refine ENNReal.measurable_ofReal.comp ?_
    refine (Real.measurable_exp.comp ((measurable_dT P).const_mul P.r).neg).mul ?_
    have : Measurable (fun q : ℝ × Bool => ψ q.1 q.2) :=
      measurable_from_prod_countable_left (fun b => (hψc b).measurable)
    exact this.comp ((measurable_dT P).prodMk measurable_snd)
  rw [lintegral_stepLaw P _ hmeas]
  -- the real integrand on (0, ∞)
  set g : ℝ → ℝ := fun t => Real.exp (-(P.mu * t)) * (P.p * (Real.exp (-(P.r * t)) * ψ t true)
    + (1 - P.p) * (Real.exp (-(P.r * t)) * ψ t false)) with hg
  have hgc : Continuous g := by
    simp only [hg]
    have := hψc true; have := hψc false
    fun_prop
  have hgn : ∀ t, 0 ≤ g t := by
    intro t; simp only [hg]
    have := hψn t true; have := hψn t false
    have : 0 ≤ 1 - P.p := by linarith
    positivity
  have hpt : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x)) *
      (ENNReal.ofReal P.p * (if ENNReal.ofReal T < ENNReal.ofReal (dT P (x, true)) then 0 else
        ENNReal.ofReal (Real.exp (-(P.r * dT P (x, true))) * ψ (dT P (x, true)) true)) +
       ENNReal.ofReal (1 - P.p) * (if ENNReal.ofReal T < ENNReal.ofReal (dT P (x, false)) then 0
        else ENNReal.ofReal (Real.exp (-(P.r * dT P (x, false))) * ψ (dT P (x, false)) false))) =
      (Ioc 0 (P.mu * T)).indicator (fun x => ENNReal.ofReal (g (x / P.mu))) x := by
    intro x hx
    have hx' : (0 : ℝ) < x := hx
    rw [dT_pos_eq P x true hx', dT_pos_eq P x false hx']
    have hxm : 0 < x / P.mu := div_pos hx' hmu
    simp only [ENNReal.ofReal_lt_ofReal_iff hxm]
    by_cases h : T < x / P.mu
    · have : x ∉ Ioc 0 (P.mu * T) := by
        rintro ⟨_, h2⟩
        rw [lt_div_iff₀ hmu] at h; linarith
      simp [h, this]
    · have hmem : x ∈ Ioc 0 (P.mu * T) := by
        refine ⟨hx', ?_⟩
        push Not at h
        rw [div_le_iff₀ hmu] at h; linarith
      rw [indicator_of_mem hmem, if_neg h, if_neg h]
      have e1 : Real.exp (-x) = Real.exp (-(P.mu * (x / P.mu))) := by
        rw [mul_div_cancel₀ _ hmu.ne']
      have h1 := hψn (x / P.mu) true
      have h2 := hψn (x / P.mu) false
      have hq : 0 ≤ 1 - P.p := by linarith
      rw [← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul hq,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, e1]
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_indicator measurableSet_Ioc]
  have hsub : Ioc (0 : ℝ) (P.mu * T) ⊆ Ioi 0 := Ioc_subset_Ioi_self
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
  have hgc' : Continuous (fun x => g (x / P.mu)) := hgc.comp (continuous_id.div_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hgc'.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Eventually.of_forall (fun x => hgn _))]
  congr 1
  rw [← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_comp_div _ hmu.ne']
  rw [zero_div, mul_div_cancel_left₀ _ hmu.ne', smul_eq_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hT] at ht
  simp only [hg, hψeq t ht]
  rw [show -((P.mu + P.r) * t) = -(P.mu * t) + -(P.r * t) by ring, Real.exp_add]
  ring

/-- No-termination one-stage integral (constant continuation payoff per channel). -/
lemma stage_inf (P : Params) (φ : Bool → ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-(P.r * dT P y))) * ENNReal.ofReal (φ y.2) ∂(stepLaw P) =
      ENNReal.ofReal (P.mu / (P.mu + P.r)) *
        (ENNReal.ofReal P.p * ENNReal.ofReal (φ true) +
          ENNReal.ofReal (1 - P.p) * ENNReal.ofReal (φ false)) := by
  set e1 : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-(P.r * (max x 0 / P.mu)))) with he1
  have he1m : Measurable e1 := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((measurable_id.max measurable_const).div_const _).const_mul P.r).neg)
  have hgm : Measurable (fun b : Bool => ENNReal.ofReal (φ b)) := measurable_of_countable _
  have h1 : ∫⁻ y, ENNReal.ofReal (Real.exp (-(P.r * dT P y))) * ENNReal.ofReal (φ y.2)
      ∂(stepLaw P) = (∫⁻ x, e1 x ∂(expMeasure 1)) * ∫⁻ b, ENNReal.ofReal (φ b) ∂(markLaw P) :=
    lintegral_prod_mul he1m.aemeasurable hgm.aemeasurable
  have h2 : ∫⁻ y, ENNReal.ofReal (Real.exp (-(P.r * dT P y))) ∂(stepLaw P) =
      (∫⁻ x, e1 x ∂(expMeasure 1)) * ∫⁻ b, (1 : ℝ≥0∞) ∂(markLaw P) := by
    have := lintegral_prod_mul (μ := expMeasure 1) (ν := markLaw P) he1m.aemeasurable
      (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
    simp only [mul_one] at this
    exact this
  rw [lintegral_disc, lintegral_const, measure_univ, mul_one, mul_one] at h2
  rw [h1, ← h2, lintegral_markLaw]

lemma integral_exp_neg_const_mul (a T : ℝ) (ha : 0 < a) :
    ∫ t in (0 : ℝ)..T, Real.exp (-(a * t)) = (1 - Real.exp (-(a * T))) / a := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) T, HasDerivAt (fun t => -(1 / a) * Real.exp (-(a * t)))
      (Real.exp (-(a * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun t => -(a * t)) (-(a * 1)) x := ((hasDerivAt_id x).const_mul a).neg
    refine ((h1.exp).const_mul (-(1 / a))).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun t => Real.exp (-(a * t)))).intervalIntegrable _ _)]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  field_simp; ring

/-- Expected effort cost of one stage with termination horizon `T`. -/
lemma stagecost_fin (P : Params) (T : ℝ) (hT : 0 ≤ T) :
    ∫⁻ y, (if ENNReal.ofReal T < ENNReal.ofReal (dT P y) then costF P (ENNReal.ofReal T)
      else ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * dT P y))))) ∂(stepLaw P) =
    ENNReal.ofReal (P.c / (P.mu + P.r) * (1 - Real.exp (-((P.mu + P.r) * T)))) := by
  have hmu := P.mu_pos
  have hr := P.r_pos
  have hc := P.c_pos
  set s : ℝ → ℝ := fun d => P.c / P.r * (1 - Real.exp (-(P.r * min d T))) with hs
  have hsn : ∀ d, 0 ≤ d → 0 ≤ s d := by
    intro d hd; simp only [hs]
    have : Real.exp (-(P.r * min d T)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := le_min hd hT; nlinarith)
    have : 0 ≤ P.c / P.r := by positivity
    nlinarith
  have hpt : ∀ y : ℝ × Bool, (if ENNReal.ofReal T < ENNReal.ofReal (dT P y)
      then costF P (ENNReal.ofReal T)
      else ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * dT P y))))) =
      ENNReal.ofReal (s (dT P y)) := by
    intro y
    have hd := dT_nonneg P y
    split_ifs with h
    · rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hT] at h
      simp only [costF, ENNReal.ofReal_ne_top, if_false, ENNReal.toReal_ofReal hT, hs,
        min_eq_right h.le]
    · rw [not_lt, ENNReal.ofReal_le_ofReal_iff hT] at h
      simp only [hs, min_eq_left h]
  simp only [hpt]
  have hsc : Continuous s := by simp only [hs]; fun_prop
  have hm : Measurable (fun y : ℝ × Bool => ENNReal.ofReal (s (dT P y))) :=
    ENNReal.measurable_ofReal.comp (hsc.measurable.comp (measurable_dT P))
  rw [lintegral_stepLaw P _ hm]
  have hpt2 : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x)) *
      (ENNReal.ofReal P.p * ENNReal.ofReal (s (dT P (x, true))) +
        ENNReal.ofReal (1 - P.p) * ENNReal.ofReal (s (dT P (x, false)))) =
      ENNReal.ofReal (Real.exp (-x) * s (x / P.mu)) := by
    intro x hx
    rw [dT_pos_eq P x true hx, dT_pos_eq P x false hx, ← add_mul,
      ← ENNReal.ofReal_add P.p_pos.le (by linarith [P.p_lt_one])]
    rw [show P.p + (1 - P.p) = 1 by ring, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt2]
  have hμT : 0 ≤ P.mu * T := by positivity
  rw [← Ioc_union_Ioi_eq_Ioi hμT, lintegral_union measurableSet_Ioi
    (Ioc_disjoint_Ioi le_rfl)]
  -- piece 1
  have hcont : Continuous (fun x => Real.exp (-x) * s (x / P.mu)) :=
    (by fun_prop : Continuous fun x : ℝ => Real.exp (-x)).mul (hsc.comp (continuous_id.div_const _))
  set I := ∫ x in (0 : ℝ)..(P.mu * T), Real.exp (-x) * s (x / P.mu) with hIdef
  have hInn : 0 ≤ I := by
    apply intervalIntegral.integral_nonneg hμT
    intro x hx
    exact mul_nonneg (Real.exp_pos _).le (hsn _ (div_nonneg hx.1 hmu.le))
  have hA : ∫⁻ x in Ioc 0 (P.mu * T), ENNReal.ofReal (Real.exp (-x) * s (x / P.mu)) =
      ENNReal.ofReal I := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
    · rw [hIdef, intervalIntegral.integral_of_le hμT]
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall (fun x hx => ?_))
      exact mul_nonneg (Real.exp_pos _).le (hsn _ (div_nonneg hx.1.le hmu.le))
  have hIval : I = P.c / P.r * ((1 - Real.exp (-(P.mu * T))) -
        (1 - Real.exp (-((P.mu + P.r) * T))) * (P.mu / (P.mu + P.r))) := by
    have heq : ∀ x ∈ uIcc (0 : ℝ) (P.mu * T), Real.exp (-x) * s (x / P.mu) =
        P.c / P.r * (Real.exp (-(1 * x)) - Real.exp (-(((P.mu + P.r) / P.mu) * x))) := by
      intro x hx
      rw [uIcc_of_le hμT] at hx
      have hle : x / P.mu ≤ T := by rw [div_le_iff₀ hmu]; linarith [hx.2]
      simp only [hs, min_eq_left hle]
      rw [show ((P.mu + P.r) / P.mu) * x = x + P.r * (x / P.mu) by field_simp,
        neg_add, Real.exp_add, one_mul]
      ring
    rw [hIdef, intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ => Real.exp (-(1 * x))).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x : ℝ =>
          Real.exp (-(((P.mu + P.r) / P.mu) * x))).intervalIntegrable _ _),
      integral_exp_neg_const_mul 1 _ one_pos,
      integral_exp_neg_const_mul _ _ (by positivity)]
    rw [show (P.mu + P.r) / P.mu * (P.mu * T) = (P.mu + P.r) * T by field_simp]
    field_simp
  -- piece 2
  have hB : ∫⁻ x in Ioi (P.mu * T), ENNReal.ofReal (Real.exp (-x) * s (x / P.mu)) =
      ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * T))) * Real.exp (-(P.mu * T))) := by
    have heq : ∀ x ∈ Ioi (P.mu * T), ENNReal.ofReal (Real.exp (-x) * s (x / P.mu)) =
        ENNReal.ofReal (Real.exp (-x) * (P.c / P.r * (1 - Real.exp (-(P.r * T))))) := by
      intro x hx
      have hle : T ≤ x / P.mu := by rw [le_div_iff₀ hmu]; linarith [show P.mu * T < x from hx]
      simp only [hs, min_eq_right hle]
    rw [setLIntegral_congr_fun measurableSet_Ioi heq]
    have hC : 0 ≤ P.c / P.r * (1 - Real.exp (-(P.r * T))) := by
      have := hsn T hT; simpa [hs] using this
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_neg_Ioi _).mul_const _)
      (Eventually.of_forall (fun x => mul_nonneg (Real.exp_pos _).le hC))]
    rw [integral_mul_const, integral_exp_neg_Ioi, mul_comm]
  rw [hA, hB, ← ENNReal.ofReal_add hInn]
  · congr 1
    rw [hIval, show -((P.mu + P.r) * T) = -(P.mu * T) + -(P.r * T) by ring, Real.exp_add]
    field_simp
    ring
  · have := hsn T hT
    have : 0 ≤ P.c / P.r * (1 - Real.exp (-(P.r * T))) := by simpa [hs] using this
    positivity

lemma stagecost_inf (P : Params) :
    ∫⁻ y, ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * dT P y)))) ∂(stepLaw P) =
      ENNReal.ofReal (P.c / (P.mu + P.r)) := by
  have hmu := P.mu_pos
  have hr := P.r_pos
  have hc := P.c_pos
  have hm : Measurable (fun y : ℝ × Bool =>
      ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * dT P y))))) :=
    ENNReal.measurable_ofReal.comp ((by fun_prop : Continuous fun d : ℝ =>
      P.c / P.r * (1 - Real.exp (-(P.r * d)))).measurable.comp (measurable_dT P))
  rw [lintegral_stepLaw P _ hm]
  set a : ℝ := (P.mu + P.r) / P.mu with ha
  have ha1 : 1 < a := by rw [ha, lt_div_iff₀ hmu]; linarith
  have hpt : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x)) *
      (ENNReal.ofReal P.p * ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * dT P (x, true))))) +
        ENNReal.ofReal (1 - P.p) *
          ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * dT P (x, false)))))) =
      ENNReal.ofReal (P.c / P.r * (Real.exp (-x) - Real.exp ((-a) * x))) := by
    intro x hx
    rw [dT_pos_eq P x true hx, dT_pos_eq P x false hx, ← add_mul,
      ← ENNReal.ofReal_add P.p_pos.le (by linarith [P.p_lt_one])]
    rw [show P.p + (1 - P.p) = 1 by ring, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [show (-a) * x = -x + -(P.r * (x / P.mu)) by rw [ha]; field_simp; ring, Real.exp_add]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt]
  have hI1 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi 0) := integrableOn_exp_neg_Ioi 0
  have hI2 : IntegrableOn (fun x : ℝ => Real.exp ((-a) * x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hI3 : IntegrableOn (fun x : ℝ => P.c / P.r * (Real.exp (-x) - Real.exp ((-a) * x)))
      (Ioi 0) := (hI1.sub hI2).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hI3]
  · congr 1
    rw [integral_const_mul, integral_sub hI1 hI2, integral_exp_neg_Ioi_zero,
      integral_exp_mul_Ioi (by linarith) 0]
    simp only [mul_zero, Real.exp_zero, ha]
    field_simp
    ring
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun x hx => ?_))
    have hx' : (0 : ℝ) < x := hx
    apply mul_nonneg (by positivity)
    rw [sub_nonneg, Real.exp_le_exp]; nlinarith

lemma theta_lt (P : Params) (wbar w : ℝ) (hwb : 0 < wbar) (hw0 : 0 ≤ w) (hw1 : w < wbar) :
    theta P wbar w = ENNReal.ofReal (hitT P wbar w) := by
  unfold theta hitZero hitT
  split_ifs with h1 h2
  · have : w = 0 := le_antisymm h1 hw0
    subst this; simp
  · exact absurd h2 (not_le.mpr hw1)
  · rw [zero_add]

lemma theta_top (P : Params) (wbar : ℝ) (hwb : 0 < wbar) : theta P wbar wbar = ⊤ := by
  unfold theta hitZero
  rw [if_neg (not_le.mpr hwb), if_pos le_rfl]

lemma flow_nonneg_le (P : Params) (wbar w t : ℝ) (hwb : 0 < wbar) (hw1 : w < wbar)
    (ht : t ≤ hitT P wbar w) : 0 ≤ flow P wbar w 0 t := by
  rw [flow_zero_eq]
  have h1 : Real.exp (P.r * t) ≤ Real.exp (P.r * hitT P wbar w) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht P.r_pos.le)
  rw [exp_r_hitT P wbar w hwb hw1] at h1
  have hd : 0 < wbar - w := by linarith
  have : (wbar - w) * Real.exp (P.r * t) ≤ wbar := by
    calc (wbar - w) * Real.exp (P.r * t) ≤ (wbar - w) * (wbar / (wbar - w)) :=
          mul_le_mul_of_nonneg_left h1 hd.le
      _ = wbar := by field_simp
  linarith

lemma flow_const (P : Params) (wbar t : ℝ) : flow P wbar wbar 0 t = wbar := by
  simp [flow]

lemma st1_fst (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) :
    (st1 P wbar ju jo w y).1 = min (flow P wbar w 0 (dT P y) + (if y.2 then ju else jo)) wbar := rfl

lemma st1_pay (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) :
    (st1 P wbar ju jo w y).2.2 =
      max (flow P wbar w 0 (dT P y) + (if y.2 then ju else jo) - wbar) 0 := by
  simp [st1, tStep]

lemma max_add_min_eq (a b : ℝ) : max (a - b) 0 + min a b = a := by
  rcases le_total a b with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]; ring
  · rw [max_eq_left (by linarith), min_eq_right h]; ring

lemma H_cap (P : Params) (wbar ju jo : ℝ) (F : ℝ → ℝ) (hF : IsSolG P wbar ju jo F) (a : ℝ) :
    F (min a wbar) + min a wbar = F a + a := by
  rcases le_total a wbar with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, hF.2.1 a h]; ring

/-- Discount over the first inter-arrival time. -/
noncomputable def eDisc (P : Params) (y : ℝ × Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(P.r * dT P y)))

/-- Effort cost of the first stage (until the first arrival or termination). -/
noncomputable def stageCost (P : Params) (wbar w : ℝ) (y : ℝ × Bool) : ℝ≥0∞ :=
  if theta P wbar w < ENNReal.ofReal (dT P y) then costF P (theta P wbar w)
  else ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * dT P y))))

/-- Promise keeping over one stage: the agent's value `w` equals the expected discounted value
right after the first arrival (payment plus new promised utility). -/
lemma conv_agent (P : Params) (wbar ju jo : ℝ) (hwb : 0 < wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo)
    (hj : P.r * wbar = P.mu * (P.p * ju + (1 - P.p) * jo)) (w : ℝ) (hw0 : 0 ≤ w)
    (hw1 : w ≤ wbar) :
    ∫⁻ y, (if theta P wbar w < ENNReal.ofReal (dT P y) then 0 else
      eDisc P y * (ENNReal.ofReal (st1 P wbar ju jo w y).2.2 +
        ENNReal.ofReal (st1 P wbar ju jo w y).1)) ∂(stepLaw P) = ENNReal.ofReal w := by
  have hmu := P.mu_pos
  have hr := P.r_pos
  have hp0 := P.p_pos
  have hp1 := P.p_lt_one
  have hjb : ∀ b : Bool, 0 ≤ (if b then ju else jo) := fun b => by cases b <;> simp [hju, hjo]
  rcases lt_or_eq_of_le hw1 with hlt | heq
  · set T := hitT P wbar w with hTdef
    have hT0 : 0 ≤ T := hitT_nonneg P wbar w hwb hw0 hlt
    rw [theta_lt P wbar w hwb hw0 hlt]
    set φ : ℝ → Bool → ℝ := fun t b => flow P wbar w 0 t + (if b then ju else jo) with hφ
    have hcongr : ∀ y : ℝ × Bool, (if ENNReal.ofReal T < ENNReal.ofReal (dT P y) then 0 else
        eDisc P y * (ENNReal.ofReal (st1 P wbar ju jo w y).2.2 +
          ENNReal.ofReal (st1 P wbar ju jo w y).1)) =
        (if ENNReal.ofReal T < ENNReal.ofReal (dT P y) then 0 else
          ENNReal.ofReal (Real.exp (-(P.r * dT P y)) * φ (dT P y) y.2)) := by
      intro y
      split_ifs with h
      · rfl
      · rw [not_lt, ENNReal.ofReal_le_ofReal_iff hT0] at h
        have hfl := flow_nonneg_le P wbar w (dT P y) hwb hlt h
        have ha : 0 ≤ flow P wbar w 0 (dT P y) + (if y.2 then ju else jo) := by
          have := hjb y.2; linarith
        rw [st1_pay, st1_fst, ← ENNReal.ofReal_add (le_max_right _ _) (le_min ha hwb.le),
          max_add_min_eq, eDisc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_congr hcongr]
    rw [stage_fin P T hT0 φ]
    · congr 1
      rw [← ana_agent P wbar ju jo w hwb hj hw0 hlt]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [hφ, Bool.false_eq_true, if_true, if_false]
      ring
    · intro t ht b
      have := flow_nonneg_le P wbar w t hwb hlt ht.2
      have := hjb b
      simp only [hφ]; linarith
    · intro b
      exact (by unfold flow; fun_prop : Continuous fun t =>
        flow P wbar w 0 t + (if b then ju else jo)).continuousOn
  · subst heq
    rw [theta_top P w hwb]
    have hcongr : ∀ y : ℝ × Bool, (if (⊤ : ℝ≥0∞) < ENNReal.ofReal (dT P y) then 0 else
        eDisc P y * (ENNReal.ofReal (st1 P w ju jo w y).2.2 +
          ENNReal.ofReal (st1 P w ju jo w y).1)) =
        ENNReal.ofReal (Real.exp (-(P.r * dT P y))) *
          ENNReal.ofReal (w + (if y.2 then ju else jo)) := by
      intro y
      rw [if_neg (not_lt.mpr le_top), st1_pay, st1_fst, flow_const, eDisc,
        ← ENNReal.ofReal_add (le_max_right _ _) (le_min (by linarith [hjb y.2]) hwb.le),
        max_add_min_eq]
    have hq : 0 ≤ 1 - P.p := by linarith
    rw [lintegral_congr hcongr, stage_inf P (fun b => w + if b then ju else jo)]
    simp only [if_true, Bool.false_eq_true, if_false]
    have h1 := hjb true; have h2 := hjb false
    simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
    rw [← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul hq,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    linear_combination (-1 : ℝ) * hj

/-- One-stage identity for the principal, with `H = F + id`. -/
lemma conv_principal (P : Params) (wbar ju jo : ℝ) (F : ℝ → ℝ) (hF : IsSolG P wbar ju jo F)
    (hFw : F wbar = P.Vbar - wbar) (hH : ∀ x, 0 ≤ x → 0 ≤ F x + x)
    (hwb : 0 < wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo)
    (hj : P.r * wbar = P.mu * (P.p * ju + (1 - P.p) * jo)) (w : ℝ) (hw0 : 0 ≤ w)
    (hw1 : w ≤ wbar) :
    ∫⁻ y, (if theta P wbar w < ENNReal.ofReal (dT P y) then 0 else
      eDisc P y * (ENNReal.ofReal (Rm P y.2) +
        ENNReal.ofReal (F (st1 P wbar ju jo w y).1 + (st1 P wbar ju jo w y).1))) ∂(stepLaw P) =
      ENNReal.ofReal (F w + w) + ∫⁻ y, stageCost P wbar w y ∂(stepLaw P) := by
  have hmu := P.mu_pos
  have hr := P.r_pos
  have hc := P.c_pos
  have hp0 := P.p_pos
  have hp1 := P.p_lt_one
  have hq : 0 ≤ 1 - P.p := by linarith
  have hjb : ∀ b : Bool, 0 ≤ (if b then ju else jo) := fun b => by cases b <;> simp [hju, hjo]
  have hRm : ∀ b, 0 ≤ Rm P b := fun b => by
    cases b <;> simp [Rm, P.Ru_pos.le, P.Ro_nonneg]
  have hVbar : P.r * P.Vbar = P.mu * (P.p * P.Ru + (1 - P.p) * P.Ro) - P.c := by
    unfold Params.Vbar; field_simp
  rcases lt_or_eq_of_le hw1 with hlt | heq
  · set T := hitT P wbar w with hTdef
    have hT0 : 0 ≤ T := hitT_nonneg P wbar w hwb hw0 hlt
    have hth : theta P wbar w = ENNReal.ofReal T := theta_lt P wbar w hwb hw0 hlt
    set φ : ℝ → Bool → ℝ := fun t b => Rm P b + (F (flow P wbar w 0 t + (if b then ju else jo))
      + (flow P wbar w 0 t + (if b then ju else jo))) with hφ
    have hcongr : ∀ y : ℝ × Bool, (if theta P wbar w < ENNReal.ofReal (dT P y) then 0 else
        eDisc P y * (ENNReal.ofReal (Rm P y.2) +
          ENNReal.ofReal (F (st1 P wbar ju jo w y).1 + (st1 P wbar ju jo w y).1))) =
        (if ENNReal.ofReal T < ENNReal.ofReal (dT P y) then 0 else
          ENNReal.ofReal (Real.exp (-(P.r * dT P y)) * φ (dT P y) y.2)) := by
      intro y
      rw [hth]
      split_ifs with h
      · rfl
      · rw [not_lt, ENNReal.ofReal_le_ofReal_iff hT0] at h
        have hfl := flow_nonneg_le P wbar w (dT P y) hwb hlt h
        have ha : 0 ≤ flow P wbar w 0 (dT P y) + (if y.2 then ju else jo) := by
          have := hjb y.2; linarith
        rw [st1_fst, H_cap P wbar ju jo F hF, ← ENNReal.ofReal_add (hRm _) (hH _ ha), eDisc,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hcost : ∀ y : ℝ × Bool, stageCost P wbar w y =
        (if ENNReal.ofReal T < ENNReal.ofReal (dT P y) then costF P (ENNReal.ofReal T)
          else ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * dT P y))))) := by
      intro y; simp only [stageCost, hth]
    rw [lintegral_congr hcongr, lintegral_congr hcost, stagecost_fin P T hT0]
    have hflc : ∀ b : Bool, ContinuousOn (fun t => flow P wbar w 0 t + (if b then ju else jo))
        (Icc 0 T) := fun b =>
      (by unfold flow; fun_prop : Continuous fun t =>
        flow P wbar w 0 t + (if b then ju else jo)).continuousOn
    have hmaps : ∀ b : Bool, MapsTo (fun t => flow P wbar w 0 t + (if b then ju else jo))
        (Icc 0 T) (Ici 0) := by
      intro b t ht
      have := flow_nonneg_le P wbar w t hwb hlt ht.2
      have := hjb b
      show (0 : ℝ) ≤ _; linarith
    have hFc : ∀ b : Bool, ContinuousOn (fun t => F (flow P wbar w 0 t + (if b then ju else jo)))
        (Icc 0 T) := fun b => hF.1.comp (hflc b) (hmaps b)
    rw [stage_fin P T hT0 φ]
    · rw [← ENNReal.ofReal_add (hH w hw0) (by
        have : Real.exp (-((P.mu + P.r) * T)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        have : 0 ≤ P.c / (P.mu + P.r) := by positivity
        nlinarith)]
      congr 1
      -- real identity
      have hA := ana_agent P wbar ju jo w hwb hj hw0 hlt
      have hP := ana_principal P wbar ju jo F hF hwb hju hjo w hw0 hlt
      have hC : ∫ t in (0 : ℝ)..T, P.c * Real.exp (-((P.mu + P.r) * t)) =
          P.c / (P.mu + P.r) * (1 - Real.exp (-((P.mu + P.r) * T))) := by
        rw [intervalIntegral.integral_const_mul, integral_exp_neg_const_mul _ _ (by linarith)]
        ring
      have hii : ∀ (g : ℝ → ℝ), ContinuousOn g (Icc 0 T) →
          IntervalIntegrable g MeasureTheory.volume 0 T := by
        intro g hg
        exact (hg.mono (by rw [uIcc_of_le hT0])).intervalIntegrable
      have hE : Continuous fun t : ℝ => Real.exp (-((P.mu + P.r) * t)) := by fun_prop
      have hfl' : ∀ b : Bool, Continuous fun t => flow P wbar w 0 t + (if b then ju else jo) :=
        fun b => by unfold flow; fun_prop
      have i1 : IntervalIntegrable (fun t => Real.exp (-((P.mu + P.r) * t)) *
          (P.r * P.Vbar + P.mu * (P.p * F (flow P wbar w 0 t + ju)
            + (1 - P.p) * F (flow P wbar w 0 t + jo)))) MeasureTheory.volume 0 T := by
        apply hii
        have h1 := hFc true; have h2 := hFc false
        simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
        exact hE.continuousOn.mul (continuousOn_const.add (continuousOn_const.mul
          ((continuousOn_const.mul h1).add (continuousOn_const.mul h2))))
      have i2 : IntervalIntegrable (fun t => P.mu * Real.exp (-((P.mu + P.r) * t)) *
          (flow P wbar w 0 t + (P.p * ju + (1 - P.p) * jo))) MeasureTheory.volume 0 T := by
        apply hii
        exact ((continuous_const.mul hE).mul ((by unfold flow; fun_prop : Continuous fun t =>
          flow P wbar w 0 t).add continuous_const)).continuousOn
      have i3 : IntervalIntegrable (fun t => P.c * Real.exp (-((P.mu + P.r) * t)))
          MeasureTheory.volume 0 T := (continuous_const.mul hE).intervalIntegrable _ _
      have key : F w + w + P.c / (P.mu + P.r) * (1 - Real.exp (-((P.mu + P.r) * T))) =
          (∫ t in (0 : ℝ)..T, Real.exp (-((P.mu + P.r) * t)) *
            (P.r * P.Vbar + P.mu * (P.p * F (flow P wbar w 0 t + ju)
              + (1 - P.p) * F (flow P wbar w 0 t + jo)))) +
          (∫ t in (0 : ℝ)..T, P.mu * Real.exp (-((P.mu + P.r) * t)) *
            (flow P wbar w 0 t + (P.p * ju + (1 - P.p) * jo))) +
          (∫ t in (0 : ℝ)..T, P.c * Real.exp (-((P.mu + P.r) * t))) := by
        rw [← hP, hA, hC]
      rw [key, ← intervalIntegral.integral_add i1 i2,
        ← intervalIntegral.integral_add (i1.add i2) i3]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [hφ, if_true, Bool.false_eq_true, if_false, Rm, Pi.add_apply]
      rw [hVbar]
      ring
    · intro t ht b
      have := flow_nonneg_le P wbar w t hwb hlt ht.2
      have := hjb b
      have := hRm b
      have := hH (flow P wbar w 0 t + (if b then ju else jo)) (by linarith)
      simp only [hφ]; linarith
    · intro b
      exact continuousOn_const.add ((hFc b).add (hflc b))
  · subst heq
    have hth := theta_top P w hwb
    have hcongr : ∀ y : ℝ × Bool, (if theta P w w < ENNReal.ofReal (dT P y) then 0 else
        eDisc P y * (ENNReal.ofReal (Rm P y.2) +
          ENNReal.ofReal (F (st1 P w ju jo w y).1 + (st1 P w ju jo w y).1))) =
        ENNReal.ofReal (Real.exp (-(P.r * dT P y))) * ENNReal.ofReal (Rm P y.2 + (F w + w)) := by
      intro y
      rw [hth, if_neg (not_lt.mpr le_top), st1_fst, flow_const, eDisc,
        ← ENNReal.ofReal_add (hRm _) (hH _ (le_min (by linarith [hjb y.2]) hwb.le))]
      congr 2
      rw [min_eq_right (by linarith [hjb y.2])]
    have hcost : ∀ y : ℝ × Bool, stageCost P w w y =
        ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * dT P y)))) := by
      intro y; simp only [stageCost, hth, if_neg (not_lt.mpr le_top)]
    rw [lintegral_congr hcongr, lintegral_congr hcost,
      stage_inf P (fun b => Rm P b + (F w + w)), stagecost_inf]
    have hH0 := hH w hw0
    rw [← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul hq,
      ← ENNReal.ofReal_add (mul_nonneg hp0.le (add_nonneg (hRm _) hH0))
        (mul_nonneg hq (add_nonneg (hRm _) hH0)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hH0 (by positivity)]
    congr 1
    simp only [Rm, if_true, Bool.false_eq_true, if_false]
    rw [hFw]
    field_simp
    linear_combination (-1 : ℝ) * hVbar

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Value.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-! ### Generic contraction in `ℝ≥0∞` -/

lemma enn_contraction (S : Set ℝ) (X Y : ℝ → ℝ≥0∞) (q : ℝ≥0∞) (hq : q < 1) (B : ℝ≥0∞)
    (hB : B ≠ ⊤) (hXB : ∀ w ∈ S, X w ≤ B) (hYB : ∀ w ∈ S, Y w ≤ B)
    (hXY : ∀ c : ℝ≥0∞, (∀ v ∈ S, X v ≤ Y v + c) → ∀ w ∈ S, X w ≤ Y w + q * c)
    (hYX : ∀ c : ℝ≥0∞, (∀ v ∈ S, Y v ≤ X v + c) → ∀ w ∈ S, Y w ≤ X w + q * c) :
    ∀ w ∈ S, X w = Y w := by
  set M := ⨆ w ∈ S, max (X w - Y w) (Y w - X w) with hM
  have hMle : M ≤ B := iSup₂_le (fun w hw =>
    max_le (tsub_le_self.trans (hXB w hw)) (tsub_le_self.trans (hYB w hw)))
  have hMtop : M ≠ ⊤ := ne_top_of_le_ne_top hB hMle
  have h1 : ∀ v ∈ S, X v ≤ Y v + M := by
    intro v hv
    have : X v - Y v ≤ M := (le_max_left _ _).trans (le_iSup₂ (f := fun w _ =>
      max (X w - Y w) (Y w - X w)) v hv)
    rw [add_comm]; exact tsub_le_iff_right.mp this
  have h2 : ∀ v ∈ S, Y v ≤ X v + M := by
    intro v hv
    have : Y v - X v ≤ M := (le_max_right _ _).trans (le_iSup₂ (f := fun w _ =>
      max (X w - Y w) (Y w - X w)) v hv)
    rw [add_comm]; exact tsub_le_iff_right.mp this
  have hMq : M ≤ q * M := by
    refine iSup₂_le (fun w hw => max_le ?_ ?_)
    · exact tsub_le_iff_right.mpr (by rw [add_comm]; exact hXY M h1 w hw)
    · exact tsub_le_iff_right.mpr (by rw [add_comm]; exact hYX M h2 w hw)
  have hM0 : M = 0 := by
    by_contra hne
    have hqtop : q ≠ ⊤ := ne_top_of_lt hq
    have : q * M < 1 * M := ENNReal.mul_lt_mul_left hne hMtop hq
    rw [one_mul] at this
    exact absurd hMq (not_le.mpr this)
  intro w hw
  have hx : X w - Y w = 0 := le_antisymm (by
    rw [← hM0]; exact (le_max_left _ _).trans (le_iSup₂ (f := fun w _ =>
      max (X w - Y w) (Y w - X w)) w hw)) (zero_le)
  have hy : Y w - X w = 0 := le_antisymm (by
    rw [← hM0]; exact (le_max_right _ _).trans (le_iSup₂ (f := fun w _ =>
      max (X w - Y w) (Y w - X w)) w hw)) (zero_le)
  exact le_antisymm (tsub_eq_zero_iff_le.mp hx) (tsub_eq_zero_iff_le.mp hy)

lemma step_bound {ν : Measure (ℝ × Bool)} (S : Set ℝ) (stop : ℝ × Bool → Prop)
    [DecidablePred stop] (s0 s1 e : ℝ × Bool → ℝ≥0∞) (K : ℝ × Bool → ℝ)
    (hK : ∀ y, ¬ stop y → K y ∈ S) (hm : Measurable (fun y => if stop y then 0 else e y))
    (q : ℝ≥0∞) (hq : ∫⁻ y, (if stop y then 0 else e y) ∂ν ≤ q) (X Y : ℝ → ℝ≥0∞)
    (xw yw : ℝ≥0∞)
    (hX : xw = ∫⁻ y, (if stop y then s0 y else s1 y + e y * X (K y)) ∂ν)
    (hY : yw = ∫⁻ y, (if stop y then s0 y else s1 y + e y * Y (K y)) ∂ν)
    (c : ℝ≥0∞) (hc : ∀ v ∈ S, X v ≤ Y v + c) : xw ≤ yw + q * c := by
  rw [hX, hY]
  calc ∫⁻ y, (if stop y then s0 y else s1 y + e y * X (K y)) ∂ν
      ≤ ∫⁻ y, ((if stop y then s0 y else s1 y + e y * Y (K y)) +
          (if stop y then 0 else e y) * c) ∂ν := by
        apply lintegral_mono
        intro y
        by_cases hs : stop y
        · simp [hs]
        · simp only [hs, if_false]
          rw [add_assoc, ← mul_add]
          gcongr
          exact hc _ (hK y hs)
    _ = ∫⁻ y, (if stop y then s0 y else s1 y + e y * Y (K y)) ∂ν +
          (∫⁻ y, (if stop y then 0 else e y) ∂ν) * c := by
        rw [lintegral_add_right _ (hm.mul_const c), lintegral_mul_const _ hm]
    _ ≤ _ := by gcongr

/-! ### Closed-form recursions -/

lemma PayC_cons (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) :
    PayC P wbar ju jo w (consΩ y ω) =
      if theta P wbar w < ENNReal.ofReal (dT P y) then 0
      else eDisc P y * ENNReal.ofReal (st1 P wbar ju jo w y).2.2 +
        eDisc P y * PayC P wbar ju jo (st1 P wbar ju jo w y).1 ω := by
  unfold PayC tauT
  rw [termTime_cons]
  split_ifs with h
  · exact Gsum_cons_stop P y ω _ _ h
  · rw [Gsum_cons_cont, payInc_cons_zero, mul_add]
    simp only [payInc_cons_succ]
    rfl

lemma RevC_cons (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) :
    RevC P wbar ju jo w (consΩ y ω) =
      if theta P wbar w < ENNReal.ofReal (dT P y) then 0
      else eDisc P y * ENNReal.ofReal (Rm P y.2) +
        eDisc P y * RevC P wbar ju jo (st1 P wbar ju jo w y).1 ω := by
  unfold RevC tauT
  rw [termTime_cons]
  split_ifs with h
  · exact Gsum_cons_stop P y ω _ _ h
  · rw [Gsum_cons_cont, mul_add]
    rfl

lemma CostC_cons (P : Params) (wbar ju jo w : ℝ) (y : ℝ × Bool) (ω : Omega) :
    CostC P wbar ju jo w (consΩ y ω) =
      if theta P wbar w < ENNReal.ofReal (dT P y) then costF P (theta P wbar w)
      else ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * dT P y)))) +
        eDisc P y * CostC P wbar ju jo (st1 P wbar ju jo w y).1 ω := by
  unfold CostC tauT
  rw [termTime_cons]
  split_ifs with h
  · rfl
  · rw [costF_cons P _ (dT_nonneg P y)]; rfl

/-! ### Expected values and their recursions -/

noncomputable def VP (P : Params) (wbar ju jo w : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, PayC P wbar ju jo w ω ∂(law P)
noncomputable def VR (P : Params) (wbar ju jo w : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, RevC P wbar ju jo w ω ∂(law P)
noncomputable def VC (P : Params) (wbar ju jo w : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, CostC P wbar ju jo w ω ∂(law P)

lemma lintegral_ite_const_add_mul (P : Params) (b : Prop) [Decidable b] (s0 s1 e : ℝ≥0∞)
    (f : Omega → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, (if b then s0 else s1 + e * f ω) ∂(law P) =
      if b then s0 else s1 + e * ∫⁻ ω, f ω ∂(law P) := by
  split_ifs
  · simp
  · rw [lintegral_add_left measurable_const, lintegral_const_mul _ hf]
    simp

lemma VP_rec (P : Params) (wbar ju jo w : ℝ) :
    VP P wbar ju jo w = ∫⁻ y, (if theta P wbar w < ENNReal.ofReal (dT P y) then 0
      else eDisc P y * ENNReal.ofReal (st1 P wbar ju jo w y).2.2 +
        eDisc P y * VP P wbar ju jo (st1 P wbar ju jo w y).1) ∂(stepLaw P) := by
  unfold VP
  rw [lintegral_law_cons P (measurable_PayC P wbar ju jo w)]
  congr 1; ext y
  simp only [PayC_cons]
  exact lintegral_ite_const_add_mul P _ _ _ _ _ (measurable_PayC P wbar ju jo _)

lemma VR_rec (P : Params) (wbar ju jo w : ℝ) :
    VR P wbar ju jo w = ∫⁻ y, (if theta P wbar w < ENNReal.ofReal (dT P y) then 0
      else eDisc P y * ENNReal.ofReal (Rm P y.2) +
        eDisc P y * VR P wbar ju jo (st1 P wbar ju jo w y).1) ∂(stepLaw P) := by
  unfold VR
  rw [lintegral_law_cons P (measurable_RevC P wbar ju jo w)]
  congr 1; ext y
  simp only [RevC_cons]
  exact lintegral_ite_const_add_mul P _ _ _ _ _ (measurable_RevC P wbar ju jo _)

lemma VC_rec (P : Params) (wbar ju jo w : ℝ) :
    VC P wbar ju jo w = ∫⁻ y, (if theta P wbar w < ENNReal.ofReal (dT P y)
      then costF P (theta P wbar w)
      else ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * dT P y)))) +
        eDisc P y * VC P wbar ju jo (st1 P wbar ju jo w y).1) ∂(stepLaw P) := by
  unfold VC
  rw [lintegral_law_cons P (measurable_CostC P wbar ju jo w)]
  congr 1; ext y
  simp only [CostC_cons]
  exact lintegral_ite_const_add_mul P _ _ _ _ _ (measurable_CostC P wbar ju jo _)

/-! ### Stage weights, invariance, bounds -/

lemma measurable_eDisc (P : Params) : Measurable (eDisc P) := meas_disc_dT P

lemma measurable_stopSet (P : Params) (wbar w : ℝ) :
    MeasurableSet {y : ℝ × Bool | theta P wbar w < ENNReal.ofReal (dT P y)} :=
  measurableSet_lt measurable_const (ENNReal.measurable_ofReal.comp (measurable_dT P))

lemma measurable_weight (P : Params) (wbar w : ℝ) :
    Measurable (fun y => if theta P wbar w < ENNReal.ofReal (dT P y) then 0 else eDisc P y) :=
  Measurable.ite (measurable_stopSet P wbar w) measurable_const (measurable_eDisc P)

lemma weight_le (P : Params) (wbar w : ℝ) :
    ∫⁻ y, (if theta P wbar w < ENNReal.ofReal (dT P y) then 0 else eDisc P y) ∂(stepLaw P) ≤
      ENNReal.ofReal (P.mu / (P.mu + P.r)) := by
  rw [← lintegral_disc P]
  apply lintegral_mono
  intro y
  simp only
  split_ifs
  · exact zero_le
  · exact le_rfl

lemma flow_le (P : Params) (wbar W s t : ℝ) (hW : W ≤ wbar) : flow P wbar W s t ≤ wbar := by
  unfold flow
  have : 0 ≤ (wbar - W) * Real.exp (P.r * (t - s)) :=
    mul_nonneg (by linarith) (Real.exp_pos _).le
  linarith

lemma flow_nonneg_of_cont (P : Params) (wbar w : ℝ) (hwb : 0 < wbar) (hw0 : 0 ≤ w)
    (hw1 : w ≤ wbar) (y : ℝ × Bool) (hc : ¬ theta P wbar w < ENNReal.ofReal (dT P y)) :
    0 ≤ flow P wbar w 0 (dT P y) := by
  rw [not_lt] at hc
  unfold theta hitZero at hc
  unfold flow
  have hΔ := dT_nonneg P y
  split_ifs at hc with h1 h2
  · -- w ≤ 0, so w = 0 and Δ = 0
    have hw : w = 0 := le_antisymm h1 hw0
    simp only [ENNReal.ofReal_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hc
    have : dT P y = 0 := le_antisymm hc hΔ
    rw [this, hw]; simp
  · have hw : w = wbar := le_antisymm hw1 h2
    rw [hw]; simp only [sub_self, zero_mul, sub_zero]; exact hwb.le
  · push Not at h1 h2
    rw [zero_add, ENNReal.ofReal_le_ofReal_iff (by
      apply div_nonneg _ P.r_pos.le; apply Real.log_nonneg
      rw [le_div_iff₀ (by linarith)]; linarith)] at hc
    have h3 : P.r * (dT P y - 0) ≤ Real.log (wbar / (wbar - w)) := by
      rw [sub_zero]; rw [le_div_iff₀ P.r_pos] at hc; linarith
    have h4 : Real.exp (P.r * (dT P y - 0)) ≤ wbar / (wbar - w) := by
      calc _ ≤ Real.exp (Real.log (wbar / (wbar - w))) := Real.exp_le_exp.mpr h3
        _ = _ := Real.exp_log (div_pos hwb (by linarith))
    rw [le_div_iff₀ (by linarith)] at h4
    nlinarith

lemma st1_mem (P : Params) (wbar ju jo w : ℝ) (hwb : 0 < wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo)
    (hw0 : 0 ≤ w) (hw1 : w ≤ wbar) (y : ℝ × Bool)
    (hc : ¬ theta P wbar w < ENNReal.ofReal (dT P y)) :
    (st1 P wbar ju jo w y).1 ∈ Icc 0 wbar := by
  have hf := flow_nonneg_of_cont P wbar w hwb hw0 hw1 y hc
  simp only [st1, tStep]
  refine ⟨le_min ?_ hwb.le, min_le_right _ _⟩
  split_ifs <;> linarith

lemma tS_fst_le (P : Params) (wbar ju jo w : ℝ) (hw : w ≤ wbar) (ω : Omega) (k : ℕ) :
    (tS P wbar ju jo w ω k).1 ≤ wbar := by
  cases k with
  | zero => rw [tS_zero]; exact hw
  | succ k => rw [tS_succ]; exact min_le_right _ _

lemma payInc_le (P : Params) (wbar ju jo w : ℝ) (hw : w ≤ wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo)
    (ω : Omega) (k : ℕ) : payInc P wbar ju jo w ω k ≤ ju + jo := by
  unfold payInc
  rw [tS_succ]
  simp only [tStep, add_sub_cancel_left]
  have := flow_le P wbar (tS P wbar ju jo w ω k).1 (tS P wbar ju jo w ω k).2.1 (sT P ω (k + 1))
    (tS_fst_le P wbar ju jo w hw ω k)
  apply max_le _ (by linarith)
  split_ifs <;> linarith

lemma Gsum_le (P : Params) (ω : Omega) (τ : ℝ≥0∞) (c : ℕ → ℝ≥0∞) (C : ℝ≥0∞) (hc : ∀ k, c k ≤ C) :
    Gsum P ω τ c ≤ C * Zsum P ω := by
  unfold Gsum Zsum
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun k => ?_)
  split_ifs
  · rw [mul_comm]; gcongr; exact hc k
  · exact zero_le

lemma VP_le (P : Params) (wbar ju jo w : ℝ) (hw : w ≤ wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo) :
    VP P wbar ju jo w ≤ ENNReal.ofReal (ju + jo) * ∫⁻ ω, Zsum P ω ∂(law P) := by
  unfold VP
  rw [← lintegral_const_mul _ (measurable_Zsum P)]
  exact lintegral_mono (fun ω => Gsum_le P ω _ _ _ (fun k =>
    ENNReal.ofReal_le_ofReal (payInc_le P wbar ju jo w hw hju hjo ω k)))

lemma VR_le (P : Params) (wbar ju jo w : ℝ) :
    VR P wbar ju jo w ≤ ENNReal.ofReal (P.Ru + P.Ro) * ∫⁻ ω, Zsum P ω ∂(law P) := by
  unfold VR
  rw [← lintegral_const_mul _ (measurable_Zsum P)]
  refine lintegral_mono (fun ω => Gsum_le P ω _ _ _ (fun k => ENNReal.ofReal_le_ofReal ?_))
  unfold Rm; have := P.Ru_pos; have := P.Ro_nonneg
  split_ifs <;> linarith

lemma costF_le (P : Params) (τ : ℝ≥0∞) : costF P τ ≤ ENNReal.ofReal (P.c / P.r) := by
  unfold costF
  split_ifs
  · exact le_rfl
  · apply ENNReal.ofReal_le_ofReal
    have : 0 ≤ P.c / P.r := div_nonneg P.c_pos.le P.r_pos.le
    have := Real.exp_pos (-(P.r * τ.toReal))
    nlinarith

lemma VC_le (P : Params) (wbar ju jo w : ℝ) : VC P wbar ju jo w ≤ ENNReal.ofReal (P.c / P.r) := by
  unfold VC
  calc ∫⁻ ω, CostC P wbar ju jo w ω ∂(law P) ≤ ∫⁻ _ω, ENNReal.ofReal (P.c / P.r) ∂(law P) :=
        lintegral_mono (fun ω => costF_le P _)
    _ = _ := by simp

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/Prop1Gen.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

lemma measurable_st1 (P : Params) (wbar ju jo w : ℝ) :
    Measurable (fun y : ℝ × Bool => st1 P wbar ju jo w y) := by
  unfold st1
  exact (measurable_tStep P wbar ju jo).comp
    (measurable_const.prodMk ((measurable_dT P).prodMk measurable_snd))

lemma Zfin (P : Params) (C : ℝ) : ENNReal.ofReal C * ∫⁻ ω, Zsum P ω ∂(law P) ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_Zsum_ne_top P)

theorem prop1_agent (P : Params) (wbar ju jo : ℝ) (hwb : 0 < wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo)
    (hj : P.r * wbar = P.mu * (P.p * ju + (1 - P.p) * jo)) :
    ∀ w ∈ Icc 0 wbar, VP P wbar ju jo w = ENNReal.ofReal w := by
  have hrec : ∀ w ∈ Icc (0 : ℝ) wbar, ENNReal.ofReal w = ∫⁻ y,
      (if theta P wbar w < ENNReal.ofReal (dT P y) then 0
        else eDisc P y * ENNReal.ofReal (st1 P wbar ju jo w y).2.2 +
          eDisc P y * ENNReal.ofReal (st1 P wbar ju jo w y).1) ∂(stepLaw P) := by
    intro w hw
    rw [← conv_agent P wbar ju jo hwb hju hjo hj w hw.1 hw.2]
    congr 1; ext y; split_ifs <;> simp [mul_add]
  apply enn_contraction (Icc 0 wbar) (VP P wbar ju jo) ENNReal.ofReal _ (qdisc_lt_one' P)
    (ENNReal.ofReal (ju + jo) * ∫⁻ ω, Zsum P ω ∂(law P) + ENNReal.ofReal wbar)
    (ENNReal.add_ne_top.mpr ⟨Zfin P _, ENNReal.ofReal_ne_top⟩)
  · intro w hw
    exact (VP_le P wbar ju jo w hw.2 hju hjo).trans le_self_add
  · intro w hw
    exact (ENNReal.ofReal_le_ofReal hw.2).trans le_add_self
  · intro c hc w hw
    exact step_bound (Icc 0 wbar) (fun y => theta P wbar w < ENNReal.ofReal (dT P y)) _ _ _ _
      (fun y hy => st1_mem P wbar ju jo w hwb hju hjo hw.1 hw.2 y hy)
      (measurable_weight P wbar w) _ (weight_le P wbar w) _ _ _ _
      (VP_rec P wbar ju jo w) (hrec w hw) c hc
  · intro c hc w hw
    exact step_bound (Icc 0 wbar) (fun y => theta P wbar w < ENNReal.ofReal (dT P y)) _ _ _ _
      (fun y hy => st1_mem P wbar ju jo w hwb hju hjo hw.1 hw.2 y hy)
      (measurable_weight P wbar w) _ (weight_le P wbar w) _ _ _ _
      (hrec w hw) (VP_rec P wbar ju jo w) c hc

lemma measurable_stageCost (P : Params) (wbar w : ℝ) : Measurable (stageCost P wbar w) := by
  unfold stageCost
  refine Measurable.ite (measurable_stopSet P wbar w) measurable_const ?_
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.sub
    (Real.measurable_exp.comp ((measurable_dT P).const_mul P.r).neg)))

theorem prop1_principal (P : Params) (wbar ju jo : ℝ) (hwb : 0 < wbar) (hju : 0 ≤ ju)
    (hjo : 0 ≤ jo) (hj : P.r * wbar = P.mu * (P.p * ju + (1 - P.p) * jo))
    (F : ℝ → ℝ) (hF : IsSolG P wbar ju jo F) (hFw : F wbar = P.Vbar - wbar)
    (hH : ∀ x, 0 ≤ x → 0 ≤ F x + x) :
    ∀ w ∈ Icc 0 wbar, VR P wbar ju jo w =
      VC P wbar ju jo w + ENNReal.ofReal (F w + w) := by
  set Fm : ℝ → ℝ := fun x => F (max x 0) with hFm
  have hFmc : Continuous Fm := by
    apply hF.1.comp_continuous (continuous_id.max continuous_const)
    intro x; exact Set.mem_Ici.mpr (le_max_right x 0)
  have hFmS : ∀ x, 0 ≤ x → Fm x = F x := by
    intro x hx; simp [hFm, max_eq_left hx]
  set Y : ℝ → ℝ≥0∞ := fun v => VC P wbar ju jo v + ENNReal.ofReal (Fm v + v) with hY
  -- bound for H on [0, wbar]
  have hcont : ContinuousOn (fun x => Fm x + x) (Icc (0 : ℝ) wbar) :=
    (hFmc.add continuous_id).continuousOn
  obtain ⟨Hb, hHb⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hYrec : ∀ w ∈ Icc (0 : ℝ) wbar, Y w = ∫⁻ y,
      (if theta P wbar w < ENNReal.ofReal (dT P y) then 0
        else eDisc P y * ENNReal.ofReal (Rm P y.2) +
          eDisc P y * Y (st1 P wbar ju jo w y).1) ∂(stepLaw P) := by
    intro w hw
    have hconv := conv_principal P wbar ju jo F hF hFw hH hwb hju hjo hj w hw.1 hw.2
    have hA : Measurable (fun y => if theta P wbar w < ENNReal.ofReal (dT P y) then 0 else
        eDisc P y * (ENNReal.ofReal (Rm P y.2) +
          ENNReal.ofReal (Fm (st1 P wbar ju jo w y).1 + (st1 P wbar ju jo w y).1))) := by
      refine Measurable.ite (measurable_stopSet P wbar w) measurable_const ?_
      have h1 : Measurable (fun y : ℝ × Bool => ENNReal.ofReal (Rm P y.2)) :=
        ENNReal.measurable_ofReal.comp ((measurable_of_countable (Rm P)).comp measurable_snd)
      have h2 : Measurable (fun y : ℝ × Bool =>
          ENNReal.ofReal (Fm (st1 P wbar ju jo w y).1 + (st1 P wbar ju jo w y).1)) :=
        ENNReal.measurable_ofReal.comp
          ((hFmc.measurable.comp (measurable_st1 P wbar ju jo w).fst).add
            (measurable_st1 P wbar ju jo w).fst)
      exact (measurable_eDisc P).mul (h1.add h2)
    have hconv' : ∫⁻ y, (if theta P wbar w < ENNReal.ofReal (dT P y) then 0 else
        eDisc P y * (ENNReal.ofReal (Rm P y.2) +
          ENNReal.ofReal (Fm (st1 P wbar ju jo w y).1 + (st1 P wbar ju jo w y).1))) ∂(stepLaw P)
        = ENNReal.ofReal (F w + w) + ∫⁻ y, stageCost P wbar w y ∂(stepLaw P) := by
      rw [← hconv]
      congr 1; ext y
      split_ifs with h
      · rfl
      · rw [hFmS _ (st1_mem P wbar ju jo w hwb hju hjo hw.1 hw.2 y h).1]
    calc Y w = VC P wbar ju jo w + ENNReal.ofReal (F w + w) := by
          simp only [hY, hFmS w hw.1]
      _ = ENNReal.ofReal (F w + w) + (∫⁻ y, stageCost P wbar w y ∂(stepLaw P) +
            ∫⁻ y, (if theta P wbar w < ENNReal.ofReal (dT P y) then 0 else
              eDisc P y * VC P wbar ju jo (st1 P wbar ju jo w y).1) ∂(stepLaw P)) := by
          rw [add_comm, ← lintegral_add_left (measurable_stageCost P wbar w), VC_rec]
          congr 2; ext y
          unfold stageCost
          split_ifs <;> simp
      _ = _ := by
          rw [← add_assoc, ← hconv', ← lintegral_add_left hA]
          congr 1; ext y
          split_ifs
          · simp
          · simp only [hY]; ring
  have key : ∀ w ∈ Icc 0 wbar, VR P wbar ju jo w = Y w := by
    apply enn_contraction (Icc 0 wbar) (VR P wbar ju jo) Y _ (qdisc_lt_one' P)
      (ENNReal.ofReal (P.Ru + P.Ro) * ∫⁻ ω, Zsum P ω ∂(law P) +
        (ENNReal.ofReal (P.c / P.r) + ENNReal.ofReal Hb))
      (ENNReal.add_ne_top.mpr ⟨Zfin P _, ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.ofReal_ne_top⟩⟩)
    · intro w _
      exact (VR_le P wbar ju jo w).trans le_self_add
    · intro w hw
      refine le_trans ?_ le_add_self
      exact add_le_add (VC_le P wbar ju jo w) (ENNReal.ofReal_le_ofReal
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hHb w hw)))
    · intro c hc w hw
      exact step_bound (Icc 0 wbar) (fun y => theta P wbar w < ENNReal.ofReal (dT P y)) _ _ _ _
        (fun y hy => st1_mem P wbar ju jo w hwb hju hjo hw.1 hw.2 y hy)
        (measurable_weight P wbar w) _ (weight_le P wbar w) _ _ _ _
        (VR_rec P wbar ju jo w) (hYrec w hw) c hc
    · intro c hc w hw
      exact step_bound (Icc 0 wbar) (fun y => theta P wbar w < ENNReal.ofReal (dT P y)) _ _ _ _
        (fun y hy => st1_mem P wbar ju jo w hwb hju hjo hw.1 hw.2 y hy)
        (measurable_weight P wbar w) _ (weight_le P wbar w) _ _ _ _
        (hYrec w hw) (VR_rec P wbar ju jo w) c hc
  intro w hw
  rw [key w hw]
  simp only [hY, hFmS w hw.1]

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/ICmain.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Strategies whose effort schedules are measurable in time. -/
def WeakMeas (σ : Strategy) : Prop := ∀ h, Measurable (σ.effort h)

lemma weakMeas_contStrat (P : Params) (σ : Strategy) (hσ : WeakMeas σ) (y : ℝ × Bool) :
    WeakMeas (contStrat P σ y) := by
  intro h
  exact (hσ _).comp (measurable_const_add _)

lemma ae_stepLaw_pos (P : Params) : ∀ᵐ y ∂(stepLaw P), 0 < y.1 := by
  rw [ae_iff]
  have : {a : ℝ × Bool | ¬ 0 < a.1} = {y | y.1 ≤ 0} := by ext y; simp
  rw [this]; exact stepLaw_nonpos P

lemma measurable_T1 (P : Params) (σ : Strategy) (hσ : WeakMeas σ) :
    Measurable (fun y : ℝ × Bool => T1 P σ y) :=
  (measurable_nextArrival_zero P (σ.effort []) (hσ [])).comp measurable_fst

lemma measurable_stageShirk (P : Params) (wbar w : ℝ) (σ : Strategy) (hσ : WeakMeas σ) :
    Measurable (fun y => stageShirk P wbar w σ y) := by
  have hmono : Monotone (fun x : ℝ≥0∞ => ∫⁻ t in employed (min (hitZero P wbar w 0) x),
      (if σ.effort [] t then 0 else ENNReal.ofReal (Real.exp (-(P.r * t)) * P.c))) := by
    intro x x' hx
    apply lintegral_mono_set
    intro t ht
    exact ⟨ht.1, ht.2.trans (min_le_min le_rfl hx)⟩
  exact hmono.measurable.comp (measurable_T1 P σ hσ)

/-- One step of the first-arrival recursion, integrated. -/
lemma u_le_step (P : Params) (wbar ju jo w : ℝ) (hwb : 0 < wbar) (hw0 : 0 ≤ w)
    (hww : w ≤ wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo) (σ : Strategy) :
    u P (tenureContract P wbar ju jo w) σ ≤ ∫⁻ y, (stageShirk P wbar w σ y +
      (if T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤ then
        ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal))) *
          (ENNReal.ofReal (gain1 P wbar ju jo w σ y) +
            u P (tenureContract P wbar ju jo (W1g P wbar ju jo w σ y)) (contStrat P σ y))
       else 0)) ∂(stepLaw P) := by
  have hu : u P (tenureContract P wbar ju jo w) σ =
      ∫⁻ ω, Xa P (tenureContract P wbar ju jo w) σ ω ∂(law P) := rfl
  rw [hu]
  calc ∫⁻ ω, Xa P (tenureContract P wbar ju jo w) σ ω ∂(law P)
      = ∫⁻ ω, Xa P (tenureContract P wbar ju jo w) σ ω
          ∂(((stepLaw P).prod (law P)).map (fun q => consΩ q.1 q.2)) := by rw [law_map_cons]
    _ ≤ ∫⁻ q, Xa P (tenureContract P wbar ju jo w) σ (consΩ q.1 q.2)
          ∂((stepLaw P).prod (law P)) := lintegral_map_le _ _
    _ ≤ ∫⁻ y, ∫⁻ ω, Xa P (tenureContract P wbar ju jo w) σ (consΩ y ω) ∂(law P)
          ∂(stepLaw P) := lintegral_prod_le _
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_stepLaw_pos P] with y hy
      calc ∫⁻ ω, Xa P (tenureContract P wbar ju jo w) σ (consΩ y ω) ∂(law P)
          ≤ ∫⁻ ω, (stageShirk P wbar w σ y +
              (if T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤ then
                ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal))) *
                  (ENNReal.ofReal (gain1 P wbar ju jo w σ y) +
                    Xa P (tenureContract P wbar ju jo (W1g P wbar ju jo w σ y))
                      (contStrat P σ y) ω)
               else 0)) ∂(law P) := by
            apply lintegral_mono_ae
            filter_upwards [ae_good P] with ω hω
            exact Xa_cons_le P wbar ju jo w hwb hw0 hww hju hjo σ y hy ω hω
        _ = _ := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
            congr 1
            split_ifs with hc
            · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
              rfl
            · simp

/-- A uniform bound on the agent's utility under a tenure contract. -/
lemma u_le_B (P : Params) (wbar ju jo w : ℝ) (hwb : 0 < wbar) (hw0 : 0 ≤ w)
    (hww : w ≤ wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo) (σ : Strategy) :
    u P (tenureContract P wbar ju jo w) σ ≤
      ENNReal.ofReal (P.Ru + ju + jo) * ∫⁻ ω, Zsum P ω ∂(law P) + ENNReal.ofReal (P.c / P.r) := by
  have hu : u P (tenureContract P wbar ju jo w) σ =
      ∫⁻ ω, Xa P (tenureContract P wbar ju jo w) σ ω ∂(law P) := rfl
  rw [hu]
  calc ∫⁻ ω, Xa P (tenureContract P wbar ju jo w) σ ω ∂(law P)
      ≤ ∫⁻ ω, (ENNReal.ofReal (P.Ru + ju + jo) * Zsum P ω + ENNReal.ofReal (P.c / P.r))
          ∂(law P) := by
        apply lintegral_mono_ae
        filter_upwards [ae_good P] with ω hω
        exact Xa_le_bound P wbar ju jo w hwb hw0 hww hju hjo σ ω hω
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (measurable_Zsum P),
          lintegral_const, measure_univ, mul_one]

/-- The cash plus continuation promise at the first arrival is at most `W(t1-) + j`. -/
lemma jump_le (P : Params) (wbar ju jo w : ℝ) (hw0 : 0 ≤ w) (hww : w ≤ wbar)
    (hju : P.Ru ≤ ju) (hjo : 0 ≤ jo) (hwb' : 0 < wbar) (σ : Strategy) (y : ℝ × Bool)
    (hc' : T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤) :
    ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal))) *
        (ENNReal.ofReal (gain1 P wbar ju jo w σ y) + ENNReal.ofReal (W1g P wbar ju jo w σ y)) ≤
      ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal)) *
        (flow P wbar w 0 (T1 P σ y).toReal + (if y.2 then ju else jo))) := by
  have hR := P.Ru_pos
  have hT : 0 ≤ (T1 P σ y).toReal := ENNReal.toReal_nonneg
  have hfl : 0 ≤ flow P wbar w 0 (T1 P σ y).toReal :=
    flow_nonneg_of_le P wbar w _ hw0 hww hT (by rw [ENNReal.ofReal_toReal hc'.2]; exact hc'.1)
  have hj0 : 0 ≤ (if y.2 then ju else jo) := by split_ifs <;> linarith
  have hgain0 : 0 ≤ gain1 P wbar ju jo w σ y := by
    unfold gain1; split_ifs <;> first | exact hR.le | exact le_max_right _ _
  have hW0 : 0 ≤ W1g P wbar ju jo w σ y := by
    unfold W1g Wm1; split_ifs <;> first | exact hfl | exact le_min (by linarith) hwb'.le
  have hsum : gain1 P wbar ju jo w σ y + W1g P wbar ju jo w σ y ≤
      flow P wbar w 0 (T1 P σ y).toReal + (if y.2 then ju else jo) := by
    unfold gain1 W1g
    by_cases h1 : hidden1 P σ y = true
    · have hy2 : y.2 = true := by
        simp only [hidden1, Bool.and_eq_true] at h1; exact h1.1
      rw [if_pos h1, if_pos h1, if_pos hy2]
      unfold Wm1; linarith
    · rw [if_neg h1, if_neg h1, max_add_min_eq]
      unfold Wm1; exact le_rfl
  rw [← ENNReal.ofReal_add hgain0 hW0, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le)

/-- The first-stage bound for the agent (one-stage inequality averaged over the mark). -/
lemma stage_le_w (P : Params) (wbar ju jo w : ℝ) (hw0 : 0 ≤ w) (hww : w ≤ wbar)
    (hju : P.Ru ≤ ju) (hjo : 0 ≤ jo)
    (hpk : P.r * wbar = P.mu * (P.p * ju + (1 - P.p) * jo))
    (hc : P.c ≤ P.mu * (P.p * ju + (1 - P.p) * jo)) (σ : Strategy) (hσ : WeakMeas σ) :
    ∫⁻ y, (stageShirk P wbar w σ y +
      (if T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤ then
        ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal))) *
          (ENNReal.ofReal (gain1 P wbar ju jo w σ y) +
            ENNReal.ofReal (W1g P wbar ju jo w σ y))
       else 0)) ∂(stepLaw P) ≤ ENNReal.ofReal w := by
  have hR := P.Ru_pos
  have hp := P.p_pos
  have hp1 := P.p_lt_one
  have hwb' : 0 < wbar := by
    by_contra h; push Not at h; nlinarith [P.r_pos, P.c_pos]
  set J := P.p * ju + (1 - P.p) * jo with hJ
  have hJ0 : 0 ≤ J := by
    have : 0 ≤ ju := hR.le.trans hju
    have : 0 ≤ 1 - P.p := by linarith
    positivity
  -- measurable majorant
  set G : ℝ × Bool → ℝ≥0∞ := fun y => stageShirk P wbar w σ y +
      (if T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤ then
        ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal)) *
          (flow P wbar w 0 (T1 P σ y).toReal + (if y.2 then ju else jo)))
       else 0) with hG
  have hle : ∀ y, (stageShirk P wbar w σ y +
      (if T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤ then
        ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal))) *
          (ENNReal.ofReal (gain1 P wbar ju jo w σ y) +
            ENNReal.ofReal (W1g P wbar ju jo w σ y))
       else 0)) ≤ G y := by
    intro y
    rw [hG]
    beta_reduce
    refine add_le_add (le_refl (stageShirk P wbar w σ y)) ?_
    by_cases hc' : T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤
    · rw [if_pos hc', if_pos hc']
      exact jump_le P wbar ju jo w hw0 hww hju hjo hwb' σ y hc'
    · rw [if_neg hc', if_neg hc']
  have hT1m := measurable_T1 P σ hσ
  have hcset : MeasurableSet {y : ℝ × Bool | T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤} :=
    (measurableSet_le hT1m measurable_const).inter
      (hT1m (measurableSet_singleton ⊤).compl)
  have hflm : Measurable (fun t : ℝ => flow P wbar w 0 t) := by
    unfold flow; fun_prop
  have hjm : Measurable (fun y : ℝ × Bool => if y.2 then ju else jo) :=
    (measurable_of_countable (fun b : Bool => if b then ju else jo)).comp measurable_snd
  have hGm : Measurable G := by
    refine (measurable_stageShirk P wbar w σ hσ).add (Measurable.ite hcset ?_ measurable_const)
    refine ENNReal.measurable_ofReal.comp ?_
    have ht := ENNReal.measurable_toReal.comp hT1m
    exact (Real.measurable_exp.comp ((ht.const_mul P.r).neg)).mul ((hflm.comp ht).add hjm)
  refine (lintegral_mono hle).trans ?_
  have hprod : ∫⁻ y, G y ∂(stepLaw P) =
      ∫⁻ ε, ∫⁻ b, G (ε, b) ∂(markLaw P) ∂(expMeasure 1) := by
    unfold stepLaw; exact lintegral_prod _ hGm.aemeasurable
  rw [hprod]
  refine le_trans (le_of_eq ?_) (one_stage P (σ.effort []) (hσ []) wbar w J hw0 hww hJ0 hpk hc)
  congr 1; ext ε
  rw [lintegral_markLaw]
  have hT : ∀ b : Bool, T1 P σ (ε, b) = nextArrival P (σ.effort []) 0 ε := fun _ => rfl
  have hS : ∀ b : Bool, stageShirk P wbar w σ (ε, b) = stageShirk P wbar w σ (ε, true) :=
    fun _ => rfl
  simp only [hG, hT, hS]
  unfold oneStage
  have hpq : ENNReal.ofReal P.p + ENNReal.ofReal (1 - P.p) = 1 := by
    rw [← ENNReal.ofReal_add hp.le (by linarith)]; simp
  have hst : stageShirk P wbar w σ (ε, true) =
      ∫⁻ t in employed (min (hitZero P wbar w 0) (nextArrival P (σ.effort []) 0 ε)),
        (if σ.effort [] t then 0 else ENNReal.ofReal (Real.exp (-(P.r * t)) * P.c)) := rfl
  rw [← hst]
  set A := stageShirk P wbar w σ (ε, true)
  set T := nextArrival P (σ.effort []) 0 ε
  have key : ∀ X Y : ℝ≥0∞, ENNReal.ofReal P.p * (A + X) + ENNReal.ofReal (1 - P.p) * (A + Y) =
      A + (ENNReal.ofReal P.p * X + ENNReal.ofReal (1 - P.p) * Y) := by
    intro X Y
    rw [mul_add, mul_add, add_add_add_comm, ← add_mul, hpq, one_mul]
  by_cases hc' : T ≤ hitZero P wbar w 0 ∧ T ≠ ⊤
  · simp only [if_pos hc', if_true, Bool.false_eq_true, if_false]
    rw [key]
    congr 1
    have hfl : 0 ≤ flow P wbar w 0 T.toReal :=
      flow_nonneg_of_le P wbar w _ hw0 hww ENNReal.toReal_nonneg
        (by rw [ENNReal.ofReal_toReal hc'.2]; exact hc'.1)
    have he := (Real.exp_pos (-(P.r * T.toReal))).le
    have h1 : 0 ≤ Real.exp (-(P.r * T.toReal)) * (flow P wbar w 0 T.toReal + ju) :=
      mul_nonneg he (by linarith [hR.le.trans hju])
    have h2 : 0 ≤ Real.exp (-(P.r * T.toReal)) * (flow P wbar w 0 T.toReal + jo) :=
      mul_nonneg he (by linarith)
    rw [← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul (by linarith : (0:ℝ) ≤ 1 - P.p),
      ← ENNReal.ofReal_add (mul_nonneg hp.le h1) (mul_nonneg (by linarith) h2)]
    congr 1
    rw [hJ]; ring
  · simp only [if_neg hc', add_zero]
    rw [← add_mul, hpq, one_mul]

lemma W1g_mem (P : Params) (wbar ju jo w : ℝ) (hw0 : 0 ≤ w) (hww : w ≤ wbar)
    (hju : 0 ≤ ju) (hjo : 0 ≤ jo) (hwb' : 0 < wbar) (σ : Strategy) (y : ℝ × Bool)
    (hc' : T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤) :
    W1g P wbar ju jo w σ y ∈ Icc 0 wbar := by
  have hr := P.r_pos
  have hT : 0 ≤ (T1 P σ y).toReal := ENNReal.toReal_nonneg
  have hfl : 0 ≤ flow P wbar w 0 (T1 P σ y).toReal :=
    flow_nonneg_of_le P wbar w _ hw0 hww hT (by rw [ENNReal.ofReal_toReal hc'.2]; exact hc'.1)
  have hfl' : flow P wbar w 0 (T1 P σ y).toReal ≤ wbar := by
    unfold flow
    have : 0 ≤ (wbar - w) * Real.exp (P.r * ((T1 P σ y).toReal - 0)) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith
  unfold W1g Wm1
  split_ifs
  · exact ⟨hfl, hfl'⟩
  · exact ⟨le_min (by linarith) hwb'.le, min_le_right _ _⟩
  · exact ⟨le_min (by linarith) hwb'.le, min_le_right _ _⟩

lemma disc_le (P : Params) (wbar w : ℝ) (σ : Strategy) :
    ∫⁻ y, (if T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤ then
      ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal))) else 0) ∂(stepLaw P) ≤
      ENNReal.ofReal (P.mu / (P.mu + P.r)) := by
  rw [← lintegral_disc P]
  apply lintegral_mono
  intro y
  beta_reduce
  split_ifs with hc'
  · apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hge := nextArrival_ge P (σ.effort []) 0 y.1
    rw [zero_add] at hge
    have hd : dT P y ≤ (T1 P σ y).toReal := by
      have := ENNReal.toReal_mono hc'.2 hge
      rwa [ENNReal.toReal_ofReal (div_nonneg (le_max_right _ _) P.mu_pos.le)] at this
    have := mul_le_mul_of_nonneg_left hd P.r_pos.le
    linarith
  · exact zero_le

theorem tenure_IC_weak (P : Params) (wbar ju jo : ℝ) (hju : P.Ru ≤ ju) (hjo : 0 ≤ jo)
    (hpk : P.r * wbar = P.mu * (P.p * ju + (1 - P.p) * jo))
    (hc : P.c ≤ P.mu * (P.p * ju + (1 - P.p) * jo)) :
    ∀ w ∈ Icc 0 wbar, ∀ σ, WeakMeas σ →
      u P (tenureContract P wbar ju jo w) σ ≤ ENNReal.ofReal w := by
  have hR := P.Ru_pos
  have hju0 : 0 ≤ ju := hR.le.trans hju
  have hwb' : 0 < wbar := by
    by_contra h; push Not at h; nlinarith [P.r_pos, P.c_pos]
  set q := ENNReal.ofReal (P.mu / (P.mu + P.r)) with hq
  set D := ⨆ (w ∈ Icc 0 wbar) (σ : Strategy) (_ : WeakMeas σ),
    (u P (tenureContract P wbar ju jo w) σ - ENNReal.ofReal w) with hDdef
  have hB : D ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (P.Ru + ju + jo) *
      ∫⁻ ω, Zsum P ω ∂(law P) + ENNReal.ofReal (P.c / P.r)) ?_ ?_
    · exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (lintegral_Zsum_ne_top P), ENNReal.ofReal_ne_top⟩
    · refine iSup₂_le fun w hw => iSup₂_le fun σ _ => ?_
      exact tsub_le_self.trans (u_le_B P wbar ju jo w hwb' hw.1 hw.2 hju0 hjo σ)
  have hstep : ∀ w ∈ Icc 0 wbar, ∀ σ, WeakMeas σ →
      u P (tenureContract P wbar ju jo w) σ ≤ ENNReal.ofReal w + q * D := by
    intro w hw σ hσ
    have hT1m := measurable_T1 P σ hσ
    have hcset : MeasurableSet {y : ℝ × Bool | T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤} :=
      (measurableSet_le hT1m measurable_const).inter
        (hT1m (measurableSet_singleton ⊤).compl)
    have hem : Measurable (fun y => if T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤ then
        ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal))) else 0) := by
      refine Measurable.ite hcset ?_ measurable_const
      exact ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (((ENNReal.measurable_toReal.comp hT1m).const_mul P.r).neg))
    refine (u_le_step P wbar ju jo w hwb' hw.1 hw.2 hju0 hjo σ).trans ?_
    calc _ ≤ ∫⁻ y, ((stageShirk P wbar w σ y +
          (if T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤ then
            ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal))) *
              (ENNReal.ofReal (gain1 P wbar ju jo w σ y) +
                ENNReal.ofReal (W1g P wbar ju jo w σ y))
           else 0)) + D * (if T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤ then
            ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal))) else 0)) ∂(stepLaw P) := by
          apply lintegral_mono
          intro y
          beta_reduce
          split_ifs with hc'
          · have hW1 := W1g_mem P wbar ju jo w hw.1 hw.2 hju0 hjo hwb' σ y hc'
            have hu' : u P (tenureContract P wbar ju jo (W1g P wbar ju jo w σ y))
                (contStrat P σ y) ≤ ENNReal.ofReal (W1g P wbar ju jo w σ y) + D := by
              have : u P (tenureContract P wbar ju jo (W1g P wbar ju jo w σ y))
                  (contStrat P σ y) - ENNReal.ofReal (W1g P wbar ju jo w σ y) ≤ D :=
                le_iSup₂_of_le (W1g P wbar ju jo w σ y) hW1
                  (le_iSup₂_of_le (contStrat P σ y) (weakMeas_contStrat P σ hσ y) le_rfl)
              exact tsub_le_iff_left.mp this
            calc stageShirk P wbar w σ y +
                  ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal))) *
                    (ENNReal.ofReal (gain1 P wbar ju jo w σ y) +
                      u P (tenureContract P wbar ju jo (W1g P wbar ju jo w σ y)) (contStrat P σ y))
                ≤ stageShirk P wbar w σ y +
                  ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal))) *
                    (ENNReal.ofReal (gain1 P wbar ju jo w σ y) +
                      (ENNReal.ofReal (W1g P wbar ju jo w σ y) + D)) := by gcongr
              _ = _ := by ring
          · simp
      _ = ∫⁻ y, (stageShirk P wbar w σ y +
          (if T1 P σ y ≤ hitZero P wbar w 0 ∧ T1 P σ y ≠ ⊤ then
            ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal))) *
              (ENNReal.ofReal (gain1 P wbar ju jo w σ y) +
                ENNReal.ofReal (W1g P wbar ju jo w σ y))
           else 0)) ∂(stepLaw P) + D * ∫⁻ y, (if T1 P σ y ≤ hitZero P wbar w 0 ∧
            T1 P σ y ≠ ⊤ then ENNReal.ofReal (Real.exp (-(P.r * (T1 P σ y).toReal))) else 0)
            ∂(stepLaw P) := by
          rw [lintegral_add_right _ (hem.const_mul D), lintegral_const_mul _ hem]
      _ ≤ ENNReal.ofReal w + D * q := by
          gcongr
          · exact stage_le_w P wbar ju jo w hw.1 hw.2 hju hjo hpk hc σ hσ
          · exact disc_le P wbar w σ
      _ = ENNReal.ofReal w + q * D := by rw [mul_comm]
  have hD : D ≤ q * D :=
    iSup₂_le fun w hw => iSup₂_le fun σ hσ => tsub_le_iff_left.mpr (hstep w hw σ hσ)
  have hD0 : D = 0 := by
    by_contra h
    have h1 : q * D < 1 * D := ENNReal.mul_lt_mul_left h hB (qdisc_lt_one' P)
    rw [one_mul] at h1
    exact absurd hD (not_le.mpr h1)
  intro w hw σ hσ
  have := hstep w hw σ hσ
  rwa [hD0, mul_zero, add_zero] at this

lemma u_sbar_tenure (P : Params) (wbar ju jo w : ℝ) (hwb : 0 < wbar) (hju : 0 ≤ ju)
    (hjo : 0 ≤ jo) (hj : P.r * wbar = P.mu * (P.p * ju + (1 - P.p) * jo))
    (hw : w ∈ Icc 0 wbar) :
    u P (tenureContract P wbar ju jo w) sbar = ENNReal.ofReal w := by
  have hdisc : ∫⁻ ω, discPayment P (tenureContract P wbar ju jo w) sbar ω ∂(law P) =
      VP P wbar ju jo w := by
    unfold VP PayC
    apply lintegral_congr_ae
    filter_upwards [ae_good P] with ω hω
    exact discPayment_sbar P wbar ju jo w ω hω
  have hu : u P (tenureContract P wbar ju jo w) sbar = VP P wbar ju jo w := by
    unfold u
    simp only [divertedCash_sbar, shirk_sbar, zero_add, add_zero]
    exact hdisc
  rw [hu, prop1_agent P wbar ju jo hwb hju hjo hj w hw]

theorem tenureContract_IC_main (P : Params) (wbar ju jo w : ℝ) (hw0 : 0 ≤ w) (hww : w ≤ wbar)
    (hju : P.Ru ≤ ju) (hjo : 0 ≤ jo)
    (hpk : P.r * wbar = P.mu * (P.p * ju + (1 - P.p) * jo))
    (hc : P.c ≤ P.mu * (P.p * ju + (1 - P.p) * jo)) :
    IsIC P (tenureContract P wbar ju jo w) := by
  have hwb' : 0 < wbar := by
    by_contra h; push Not at h; nlinarith [P.r_pos, P.c_pos]
  intro σ hσ
  rw [u_sbar_tenure P wbar ju jo w hwb' (P.Ru_pos.le.trans hju) hjo hpk ⟨hw0, hww⟩]
  exact tenure_IC_weak P wbar ju jo hju hjo hpk hc w ⟨hw0, hww⟩ σ hσ.1

end DoubleMoralHazard.Baseline

open DoubleMoralHazard.Baseline in
theorem solution (P : Params) (wbar ju jo w : ℝ) (hw0 : 0 ≤ w) (hww : w ≤ wbar)
    (hju : P.Ru ≤ ju) (hjo : 0 ≤ jo)
    (hpk : P.r * wbar = P.mu * (P.p * ju + (1 - P.p) * jo))
    (hc : P.c ≤ P.mu * (P.p * ju + (1 - P.p) * jo)) :
    IsIC P (tenureContract P wbar ju jo w) :=
  tenureContract_IC_main P wbar ju jo w hw0 hww hju hjo hpk hc
