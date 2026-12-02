-- Prove2me | solution 1 for DoubleMoralHazard.Baseline.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:31:12.826834+00:00
-- url     : https://prove2.me/submissions/29d63dfd-331a-4482-91e7-81cb6f4d4df7

import Mathlib
import Definitions.hex_7d.hex_59.Def_DoubleMoralHazard_Baseline_Params
import Definitions.hex_69.hex_60.Def_DoubleMoralHazard_Baseline_Arrivals
import Definitions.hex_c8.hex_25.Def_DoubleMoralHazard_Baseline_Contracts
import Definitions.hex_ba.hex_85.Def_DoubleMoralHazard_Baseline_TenureContracts
import Definitions.hex_a8.hex_4e.Def_DoubleMoralHazard_Baseline_HJB
import Definitions.hex_ad.hex_bf.Def_DoubleMoralHazard_Baseline_StageDefs
import Theorems.hex_36.hex_34.Thm_DoubleMoralHazard_Baseline_lemma_4_case1
import Theorems.hex_8e.hex_8e.Thm_DoubleMoralHazard_Baseline_lemma_4_case2
import Theorems.hex_b2.hex_1b.Thm_DoubleMoralHazard_Baseline_lemma_4_case3
import Theorems.hex_3f.hex_1b.Thm_DoubleMoralHazard_Baseline_hjb_bound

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


-- ===== Solutions/DMH/P2Base.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set
open scoped ENNReal

/-! ### Continuation contracts and first-arrival recursions under `sbar` (statements) -/

/-- Shift the times of a public history by `t1`. -/
def shiftPub (t1 : ℝ) (h : PubHistory) : PubHistory := h.map (fun e => (t1 + e.1, e.2))

/-- The continuation of `γ` after a first observed event `e = (t1, m)`, in time measured from
`t1`, with payments rebased at the left limit of the pre-event payment path. -/
noncomputable def shiftC (γ : Contract) (e : ℝ × Bool) : Contract where
  pay h s := if s < 0 then 0 else
    γ.pay (e :: shiftPub e.1 h) (e.1 + s) - Function.leftLim (γ.pay []) e.1
  stop h := γ.stop (e :: shiftPub e.1 h) - ENNReal.ofReal e.1

noncomputable def ERev (P : Params) (γ : Contract) : ℝ≥0∞ := ∫⁻ ω, revenue P γ sbar ω ∂(law P)
noncomputable def ECost (P : Params) (γ : Contract) : ℝ≥0∞ :=
  ∫⁻ ω, effortCost P γ sbar ω ∂(law P)
noncomputable def EPay (P : Params) (γ : Contract) : ℝ≥0∞ :=
  ∫⁻ ω, discPayment P γ sbar ω ∂(law P)

/-- Regularity of a contract along the `sbar` path, on the (measurable, full-measure) set of good
sample points: monotone payment paths, and termination time and payment path agreeing with
measurable functions. Preserved exactly by `shiftC` at every first-event time inside the stage. -/
def TreeOK (P : Params) (γ : Contract) : Prop :=
  (∀ ω, IsGood P ω → Monotone (payPath P γ sbar ω)) ∧
  (∃ τ' : Omega → ℝ≥0∞, Measurable τ' ∧ ∀ ω, IsGood P ω → termTime P γ sbar ω = τ' ω) ∧
  (∃ L' : Omega × ℝ → ℝ, Measurable L' ∧
    ∀ ω, IsGood P ω → ∀ s, payPath P γ sbar ω s = L' (ω, s))

/-- The pre-event part of the payment path of `γ`, frozen at its left limit from the first event
time `t` on. -/
noncomputable def L0 (γ : Contract) (t : ℝ) : ℝ → ℝ := fun s =>
  if s < t then (if s < 0 then 0 else γ.pay [] s) else Function.leftLim (γ.pay []) t

open Classical in
/-- Discounted payments made during the first stage `[0, t) ∩ [0, γ.stop []]`, when the first
event occurs at time `t`. -/
noncomputable def stagePay (P : Params) (γ : Contract) (t : ℝ) : ℝ≥0∞ :=
  if h : Monotone (L0 γ t) then
    ∫⁻ s in {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s ≤ γ.stop [] ∧ s < t},
      ENNReal.ofReal (Real.exp (-(P.r * s))) ∂h.stieltjesFunction.measure
  else 0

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


-- ===== Solutions/DMH/P2Path.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set Filter Topology
open scoped ENNReal

lemma termTime_sbar_gen (P : Params) (γ : Contract) (ω : Omega) :
    termTime P γ sbar ω = ⨅ (k : ℕ) (_ : γ.stop (pub P ω k) < ENNReal.ofReal (sT P ω (k + 1))),
      max (ENNReal.ofReal (sT P ω k)) (γ.stop (pub P ω k)) := by
  unfold termTime
  simp only [run_sbar, publicPart_hist]

lemma pub_cons_gen (P : Params) (y : ℝ × Bool) (ω : Omega) (k : ℕ) :
    pub P (consΩ y ω) (k + 1) = (dT P y, y.2) :: shiftPub (dT P y) (pub P ω k) := by
  rw [pub_cons]; rfl

lemma enn_lt_add_iff (S a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : 0 < b) : S < a + b ↔ S - a < b := by
  rcases le_or_gt a S with h | h
  · conv_lhs => rw [← add_tsub_cancel_of_le h]
    exact ENNReal.add_lt_add_iff_left ha
  · rw [tsub_eq_zero_of_le h.le]
    exact ⟨fun _ => hb, fun _ => lt_of_lt_of_le h le_self_add⟩

lemma enn_max_add (S a c : ℝ≥0∞) : max (a + c) S = a + max c (S - a) := by
  rcases le_or_gt a S with h | h
  · conv_lhs => rw [← add_tsub_cancel_of_le h]
    exact max_add_add_left a c (S - a)
  · rw [tsub_eq_zero_of_le h.le, max_eq_left (show (0:ℝ≥0∞) ≤ c from bot_le), max_eq_left]
    exact h.le.trans le_self_add

lemma dT_pos (P : Params) (y : ℝ × Bool) (hy : 0 < y.1) : 0 < dT P y := by
  unfold dT; exact div_pos (lt_max_of_lt_left hy) P.mu_pos

theorem termTime_cons_gen (P : Params) (γ : Contract) (y : ℝ × Bool) (ω : Omega)
    (hω : IsGood P ω) :
    termTime P γ sbar (consΩ y ω) =
      if γ.stop [] < ENNReal.ofReal (dT P y) then γ.stop []
      else ENNReal.ofReal (dT P y) + termTime P (shiftC γ (dT P y, y.2)) sbar ω := by
  rw [termTime_sbar_gen, termTime_sbar_gen, iInf_nat_split]
  have hΔ := dT_nonneg P y
  have h0 : sT P (consΩ y ω) 1 = dT P y := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, sT_cons']; simp [sT]
  have hsucc : ∀ k, (⨅ (_ : γ.stop (pub P (consΩ y ω) (k + 1)) <
        ENNReal.ofReal (sT P (consΩ y ω) (k + 1 + 1))),
        max (ENNReal.ofReal (sT P (consΩ y ω) (k + 1))) (γ.stop (pub P (consΩ y ω) (k + 1))))
      = ENNReal.ofReal (dT P y) +
        ⨅ (_ : (shiftC γ (dT P y, y.2)).stop (pub P ω k) < ENNReal.ofReal (sT P ω (k + 1))),
          max (ENNReal.ofReal (sT P ω k)) ((shiftC γ (dT P y, y.2)).stop (pub P ω k)) := by
    intro k
    have hst : (shiftC γ (dT P y, y.2)).stop (pub P ω k) =
        γ.stop (pub P (consΩ y ω) (k + 1)) - ENNReal.ofReal (dT P y) := by
      rw [pub_cons_gen]; rfl
    have hpos : 0 < ENNReal.ofReal (sT P ω (k + 1)) := by
      rw [ENNReal.ofReal_pos]
      exact lt_of_lt_of_le (sT_one_pos P ω hω) (sT_mono P ω (by omega))
    rw [hst, sT_cons', sT_cons', ENNReal.ofReal_add hΔ (sT_nonneg P ω _),
      ENNReal.ofReal_add hΔ (sT_nonneg P ω _),
      enn_lt_add_iff _ _ _ ENNReal.ofReal_ne_top hpos]
    by_cases hc : γ.stop (pub P (consΩ y ω) (k + 1)) - ENNReal.ofReal (dT P y) <
        ENNReal.ofReal (sT P ω (k + 1))
    · simp only [hc, iInf_pos]
      exact enn_max_add _ _ _
    · simp [hc]
  simp only [hsucc]
  rw [← ENNReal.add_iInf, h0]
  have hp0 : pub P (consΩ y ω) 0 = [] := rfl
  simp only [hp0, sT, Finset.range_zero, Finset.sum_empty, ENNReal.ofReal_zero, zero_le,
    max_eq_right]
  split_ifs with hθ
  · simp only [hθ, iInf_pos]
    exact inf_eq_left.mpr (hθ.le.trans le_self_add)
  · simp [hθ]

theorem payPath_cons_gen (P : Params) (γ : Contract) (y : ℝ × Bool) (hy : 0 < y.1) (ω : Omega)
    (hω : IsGood P ω) (s : ℝ) :
    payPath P γ sbar (consΩ y ω) s =
      if s < dT P y then (if s < 0 then 0 else γ.pay [] s)
      else Function.leftLim (γ.pay []) (dT P y) +
        payPath P (shiftC γ (dT P y, y.2)) sbar ω (s - dT P y) := by
  have hΔ := dT_nonneg P y
  have ht := dT_pos P y hy
  unfold payPath
  by_cases hs : s < dT P y
  · rw [if_pos hs]
    split_ifs with h0
    · rfl
    · have hn : numArrivals P sbar (consΩ y ω) s = 0 := by
        apply ncard_empty_of_lt _ _ (ENNReal.ofReal (dT P y))
        · intro k hk
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
          simp only [run_sbar]
          rw [show 0 + j + 1 = j + 1 by ring, sT_cons']
          exact ENNReal.ofReal_le_ofReal (by linarith [sT_nonneg P ω j])
        · exact (ENNReal.ofReal_lt_ofReal_iff ht).mpr hs
      rw [hn]; rfl
  · push Not at hs
    have hs0 : ¬ s < 0 := by linarith
    rw [if_neg hs0, if_neg (not_lt.mpr hs)]
    have hn : numArrivals P sbar (consΩ y ω) s = numArrivals P sbar ω (s - dT P y) + 1 :=
      ncard_shift_le _ _ _ _ hΔ hs (fun k => by
          simp only [run_sbar]
          rw [sT_cons', ENNReal.ofReal_add hΔ (sT_nonneg _ _ _)]) rfl
        (finite_arrivals_le P sbar ω hω _)
    rw [hn, if_neg (by linarith : ¬ (s - dT P y < 0))]
    simp only [run_sbar, publicPart_hist]
    rw [pub_cons_gen]
    simp only [shiftC, if_neg (by linarith : ¬ (s - dT P y < 0))]
    rw [show dT P y + (s - dT P y) = s by ring]
    ring

lemma leftLim_eq_of_eqOn (f g : ℝ → ℝ) (t a : ℝ) (hat : a < t)
    (hfg : ∀ s, a < s → s < t → f s = g s) (hf : Monotone f) :
    Function.leftLim g t = Function.leftLim f t := by
  apply leftLim_eq_of_tendsto
  apply (hf.tendsto_leftLim t).congr'
  filter_upwards [Ioo_mem_nhdsLT hat] with s hs
  exact hfg s hs.1 hs.2

lemma c_eq_leftLim (P : Params) (γ : Contract) (y : ℝ × Bool) (hy : 0 < y.1) (ω : Omega)
    (hω : IsGood P ω) (hm : Monotone (payPath P γ sbar (consΩ y ω))) :
    Function.leftLim (γ.pay []) (dT P y) =
      Function.leftLim (payPath P γ sbar (consΩ y ω)) (dT P y) := by
  apply leftLim_eq_of_eqOn _ _ _ 0 (dT_pos P y hy) _ hm
  intro s h0 hst
  rw [payPath_cons_gen P γ y hy ω hω, if_pos hst, if_neg (not_lt.mpr h0.le)]

theorem mono_shift_of_mono (P : Params) (γ : Contract) (y : ℝ × Bool) (hy : 0 < y.1) (ω : Omega)
    (hω : IsGood P ω) (hm : Monotone (payPath P γ sbar (consΩ y ω))) :
    Monotone (payPath P (shiftC γ (dT P y, y.2)) sbar ω) ∧ Monotone (L0 γ (dT P y)) := by
  set f := payPath P γ sbar (consΩ y ω) with hfdef
  set t := dT P y with htdef
  have ht : 0 < t := dT_pos P y hy
  set g := payPath P (shiftC γ (t, y.2)) sbar ω with hgdef
  have hf : ∀ s, f s = if s < t then (if s < 0 then 0 else γ.pay [] s)
      else Function.leftLim (γ.pay []) t + g (s - t) := payPath_cons_gen P γ y hy ω hω
  have hc : Function.leftLim (γ.pay []) t = Function.leftLim f t :=
    c_eq_leftLim P γ y hy ω hω hm
  have hg0 : ∀ s, s < 0 → g s = 0 := fun s hs => by
    simp only [hgdef, payPath, if_pos hs]
  have hgf : ∀ s, 0 ≤ s → g s = f (t + s) - Function.leftLim f t := fun s hs => by
    rw [hf (t + s), if_neg (by linarith), ← hc, show t + s - t = s by ring]
    ring
  constructor
  · intro a b hab
    rcases lt_or_ge a 0 with ha | ha
    · rw [hg0 a ha]
      rcases lt_or_ge b 0 with hb | hb
      · rw [hg0 b hb]
      · rw [hgf b hb]
        have := hm.leftLim_le (show t ≤ t + b by linarith)
        linarith
    · rw [hgf a ha, hgf b (ha.trans hab)]
      have := hm (show t + a ≤ t + b by linarith)
      linarith
  · have hL : ∀ s, s < t → L0 γ t s = f s := fun s hs => by
      rw [hf s, if_pos hs]; simp only [L0, if_pos hs]
    have hR : ∀ s, t ≤ s → L0 γ t s = Function.leftLim f t := fun s hs => by
      simp only [L0, if_neg (not_lt.mpr hs)]; exact hc
    intro a b hab
    rcases lt_or_ge a t with ha | ha
    · rw [hL a ha]
      rcases lt_or_ge b t with hb | hb
      · rw [hL b hb]; exact hm hab
      · rw [hR b hb]; exact hm.le_leftLim ha
    · rw [hR a ha, hR b (ha.trans hab)]

lemma stieltjes_split (f l g : ℝ → ℝ) (hf : Monotone f) (hl : Monotone l) (hg : Monotone g)
    (t c : ℝ) (hlc : ∀ s, t ≤ s → l s = c) (hg0 : ∀ s < 0, g s = 0)
    (hfl : ∀ s, f s = if s < t then l s else c + g (s - t)) :
    hf.stieltjesFunction.measure = hl.stieltjesFunction.measure +
      hg.stieltjesFunction.measure.map (fun s => s + t) := by
  have hG0 : ∀ s < 0, hg.stieltjesFunction s = 0 := by
    intro s hs
    rw [Monotone.stieltjesFunction_eq, rightLim_zero_of g 0 s hg0 hs]
  have hF : ∀ x, hf.stieltjesFunction x = hl.stieltjesFunction x + hg.stieltjesFunction (x - t) := by
    intro x
    rw [Monotone.stieltjesFunction_eq, Monotone.stieltjesFunction_eq]
    rcases lt_or_ge x t with hx | hx
    · rw [hG0 _ (by linarith), add_zero]
      apply rightLim_eq_of_tendsto
      apply (hl.tendsto_rightLim x).congr'
      filter_upwards [Ioo_mem_nhdsGT hx] with z hz
      rw [hfl z, if_pos hz.2]
    · have hlx : Function.rightLim l x = c := by
        apply rightLim_eq_of_tendsto
        apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (hlc z (hx.trans (le_of_lt (mem_Ioi.mp hz)))).symm
      rw [hlx, Monotone.stieltjesFunction_eq]
      apply rightLim_eq_of_tendsto
      have hsh : Tendsto (fun z => z - t) (𝓝[>] x) (𝓝[>] (x - t)) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact ((continuous_sub_right t).tendsto x).mono_left nhdsWithin_le_nhds
        · exact eventually_nhdsWithin_of_forall fun z hz =>
            (sub_lt_sub_right (mem_Ioi.mp hz) t : x - t < z - t)
      have h2 := ((hg.tendsto_rightLim (x - t)).comp hsh).const_add c
      apply h2.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Function.comp_apply]
      rw [hfl z, if_neg (by push Not; exact hx.trans (le_of_lt (mem_Ioi.mp hz)))]
  refine Measure.ext_of_Ioc _ _ (fun a b hab => ?_)
  rw [StieltjesFunction.measure_Ioc, Measure.add_apply,
    Measure.map_apply (measurable_add_const t) measurableSet_Ioc]
  have hpre : (fun s => s + t) ⁻¹' Ioc a b = Ioc (a - t) (b - t) := by
    ext s; simp only [mem_preimage, mem_Ioc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hpre, StieltjesFunction.measure_Ioc, StieltjesFunction.measure_Ioc, hF a, hF b]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hl.stieltjesFunction.mono hab.le))
    (sub_nonneg.mpr (hg.stieltjesFunction.mono (by linarith)))]
  congr 1; ring

lemma measurable_expneg' (r : ℝ) :
    Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-(r * t)))) :=
  ENNReal.measurable_ofReal.comp (by fun_prop)

theorem disc_cons_gen (P : Params) (γ : Contract) (y : ℝ × Bool) (hy : 0 < y.1) (ω : Omega)
    (hω : IsGood P ω) (hm : Monotone (payPath P γ sbar (consΩ y ω))) :
    discPayment P γ sbar (consΩ y ω) = stagePay P γ (dT P y) +
      (if ENNReal.ofReal (dT P y) ≤ γ.stop [] then
        ENNReal.ofReal (Real.exp (-(P.r * dT P y))) *
          discPayment P (shiftC γ (dT P y, y.2)) sbar ω
       else 0) := by
  have ht : 0 < dT P y := dT_pos P y hy
  obtain ⟨hg, hl⟩ := mono_shift_of_mono P γ y hy ω hω hm
  have hc := c_eq_leftLim P γ y hy ω hω hm
  set t := dT P y with htdef
  set f := payPath P γ sbar (consΩ y ω) with hfdef
  set g := payPath P (shiftC γ (t, y.2)) sbar ω with hgdef
  set c := Function.leftLim (γ.pay []) t with hcdef
  have hfl : ∀ s, f s = if s < t then L0 γ t s else c + g (s - t) := by
    intro s
    show payPath P γ sbar (consΩ y ω) s = if s < dT P y then L0 γ (dT P y) s
      else Function.leftLim (γ.pay []) (dT P y) +
        payPath P (shiftC γ (dT P y, y.2)) sbar ω (s - dT P y)
    rw [payPath_cons_gen P γ y hy ω hω s]
    by_cases h : s < dT P y
    · rw [if_pos h, if_pos h]; simp only [L0, if_pos h]
    · rw [if_neg h, if_neg h]
  have hlc : ∀ s, t ≤ s → L0 γ t s = c := fun s hs => by
    simp only [L0, if_neg (not_lt.mpr hs)]; rfl
  have hg0 : ∀ s < 0, g s = 0 := fun s hs => by
    simp only [hgdef, payPath, if_pos hs]
  have hsplit := stieltjes_split f (L0 γ t) g hm hl hg t c hlc hg0 hfl
  have hlIci : hl.stieltjesFunction.measure (Ici t) = 0 := by
    have htop : Tendsto hl.stieltjesFunction atTop (𝓝 c) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop t] with x hx
      rw [Monotone.stieltjesFunction_eq]
      symm
      apply rightLim_eq_of_tendsto
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hlc z (hx.trans (le_of_lt (mem_Ioi.mp hz)))).symm
    rw [hl.stieltjesFunction.measure_Ici htop t]
    have h1 : Function.leftLim (hl.stieltjesFunction : ℝ → ℝ) t = Function.leftLim (L0 γ t) t :=
      leftLim_rightLim (hl.tendsto_leftLim t)
    have h2 : Function.leftLim (L0 γ t) t = Function.leftLim f t :=
      leftLim_eq_of_eqOn f (L0 γ t) t 0 ht (fun s _ hst => by rw [hfl s, if_pos hst]) hm
    rw [h1, h2, ← hc, sub_self, ENNReal.ofReal_zero]
  have hgIio := stieltjes_Iio_zero g hg hg0
  unfold discPayment
  rw [dif_pos hm, dif_pos hg]
  unfold stagePay
  rw [dif_pos hl]
  rw [hsplit, Measure.restrict_add, lintegral_add_measure,
    setLIntegral_map (measurableSet_employed _) (measurable_expneg' P.r) (measurable_add_const t)]
  rw [termTime_cons_gen P γ y ω hω]
  rw [← htdef]
  have hstage_meas : MeasurableSet {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s ≤ γ.stop [] ∧ s < t} :=
    (measurableSet_le measurable_const measurable_id).inter
      ((measurableSet_le ENNReal.measurable_ofReal measurable_const).inter measurableSet_Iio)
  split_ifs with h1 h2 h2
  · exact absurd (h2.trans_lt h1) (lt_irrefl _)
  · -- terminated before the first event
    have hzero : ∫⁻ x in (fun s => s + t) ⁻¹' employed (γ.stop []),
        ENNReal.ofReal (Real.exp (-(P.r * (x + t)))) ∂hg.stieltjesFunction.measure = 0 := by
      apply setLIntegral_measure_zero
      refine measure_mono_null (fun x hx => ?_) hgIio
      simp only [mem_preimage, employed, mem_ofPred_eq] at hx
      have h3 := hx.2.trans_lt h1
      have h4 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx.1).mp h3
      show x < 0
      linarith
    rw [hzero, add_zero, add_zero]
    have hset : employed (γ.stop []) = {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s ≤ γ.stop [] ∧ s < t} := by
      ext s
      simp only [employed, mem_ofPred_eq]
      constructor
      · rintro ⟨h0, hs⟩
        exact ⟨h0, hs, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).mp (hs.trans_lt h1)⟩
      · rintro ⟨h0, hs, _⟩; exact ⟨h0, hs⟩
    rw [hset]
  · -- continuation
    set τ' := termTime P (shiftC γ (t, y.2)) sbar ω
    have hA : ∫⁻ s in employed (ENNReal.ofReal t + τ'),
        ENNReal.ofReal (Real.exp (-(P.r * s))) ∂hl.stieltjesFunction.measure =
        ∫⁻ s in {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s ≤ γ.stop [] ∧ s < t},
        ENNReal.ofReal (Real.exp (-(P.r * s))) ∂hl.stieltjesFunction.measure := by
      rw [← lintegral_inter_add_sdiff _ (employed (ENNReal.ofReal t + τ')) measurableSet_Iio]
      have hdiff : ∫⁻ s in employed (ENNReal.ofReal t + τ') \ Iio t,
          ENNReal.ofReal (Real.exp (-(P.r * s))) ∂hl.stieltjesFunction.measure = 0 := by
        apply setLIntegral_measure_zero
        refine measure_mono_null (fun x hx => ?_) hlIci
        simp only [mem_diff, mem_Iio, not_lt] at hx
        exact hx.2
      rw [hdiff, add_zero]
      have hset : employed (ENNReal.ofReal t + τ') ∩ Iio t =
          {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s ≤ γ.stop [] ∧ s < t} := by
        ext s
        simp only [employed, mem_inter_iff, mem_ofPred_eq, mem_Iio]
        constructor
        · rintro ⟨⟨h0, _⟩, hst⟩
          exact ⟨h0, ((ENNReal.ofReal_le_ofReal hst.le).trans h2), hst⟩
        · rintro ⟨h0, _, hst⟩
          exact ⟨⟨h0, (ENNReal.ofReal_le_ofReal hst.le).trans le_self_add⟩, hst⟩
      rw [hset]
    rw [hA]
    congr 1
    have hae : (fun s => s + t) ⁻¹' employed (ENNReal.ofReal t + τ') =ᵐ[hg.stieltjesFunction.measure]
        employed τ' := by
      have hnn : ∀ᵐ x ∂hg.stieltjesFunction.measure, 0 ≤ x := by
        rw [ae_iff]
        have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext a; simp
        rw [this]; exact hgIio
      rw [Filter.eventuallyEq_set]
      filter_upwards [hnn] with x hx
      simp only [mem_preimage, employed, mem_ofPred_eq]
      rw [ENNReal.ofReal_add hx ht.le, add_comm (ENNReal.ofReal x),
        ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top]
      constructor
      · rintro ⟨_, h⟩; exact ⟨hx, h⟩
      · rintro ⟨_, h⟩; exact ⟨by linarith, h⟩
    rw [setLIntegral_congr hae, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro x
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  · exact absurd (not_lt.mp h1) h2

theorem revenue_cons_gen (P : Params) (γ : Contract) (y : ℝ × Bool) (hy : 0 < y.1) (ω : Omega)
    (hω : IsGood P ω) :
    revenue P γ sbar (consΩ y ω) =
      if ENNReal.ofReal (dT P y) ≤ γ.stop [] then
        ENNReal.ofReal (Real.exp (-(P.r * dT P y))) *
          (ENNReal.ofReal (Rm P y.2) + revenue P (shiftC γ (dT P y, y.2)) sbar ω)
      else 0 := by
  rw [revenue_sbar, revenue_sbar, termTime_cons_gen P γ y ω hω]
  split_ifs with h1 h2 h2
  · exact absurd (h2.trans_lt h1) (lt_irrefl _)
  · exact Gsum_cons_stop P y ω _ _ h1
  · rw [Gsum_cons_cont]; rfl
  · exact absurd (not_lt.mp h1) h2

theorem cost_cons_gen (P : Params) (γ : Contract) (y : ℝ × Bool) (ω : Omega)
    (hω : IsGood P ω) :
    effortCost P γ sbar (consΩ y ω) =
      if γ.stop [] < ENNReal.ofReal (dT P y) then costF P (γ.stop [])
      else costF P (ENNReal.ofReal (dT P y)) + ENNReal.ofReal (Real.exp (-(P.r * dT P y))) *
        effortCost P (shiftC γ (dT P y, y.2)) sbar ω := by
  rw [effortCost_eq, effortCost_eq, termTime_cons_gen P γ y ω hω]
  split_ifs with h1
  · rfl
  · rw [costF_cons P _ (dT_nonneg P y)]
    congr 1
    unfold costF
    simp [ENNReal.toReal_ofReal (dT_nonneg P y)]

lemma stieltjes_restrict_eq (l1 l2 : ℝ → ℝ) (h1 : Monotone l1) (h2 : Monotone l2) (t : ℝ)
    (heq : ∀ s, s < t → l1 s = l2 s) :
    h1.stieltjesFunction.measure.restrict (Iio t) =
      h2.stieltjesFunction.measure.restrict (Iio t) := by
  have hF : ∀ x, x < t → h1.stieltjesFunction x = h2.stieltjesFunction x := by
    intro x hx
    rw [Monotone.stieltjesFunction_eq, Monotone.stieltjesFunction_eq]
    apply rightLim_eq_of_tendsto
    apply (h2.tendsto_rightLim x).congr'
    filter_upwards [Ioo_mem_nhdsGT hx] with z hz
    exact (heq z hz.2).symm
  have hL : Function.leftLim (h1.stieltjesFunction : ℝ → ℝ) t =
      Function.leftLim (h2.stieltjesFunction : ℝ → ℝ) t := by
    have e1 : Function.leftLim (h1.stieltjesFunction : ℝ → ℝ) t = Function.leftLim l1 t :=
      leftLim_rightLim (h1.tendsto_leftLim t)
    have e2 : Function.leftLim (h2.stieltjesFunction : ℝ → ℝ) t = Function.leftLim l2 t :=
      leftLim_rightLim (h2.tendsto_leftLim t)
    rw [e1, e2]
    exact (leftLim_eq_of_eqOn l1 l2 t (t - 1) (by linarith)
      (fun s _ hs => heq s hs) h1).symm
  refine Measure.ext_of_Ioc _ _ (fun a b hab => ?_)
  rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc]
  rcases lt_or_ge b t with hb | hb
  · have : Ioc a b ∩ Iio t = Ioc a b := inter_eq_left.mpr (fun x hx => lt_of_le_of_lt hx.2 hb)
    rw [this, StieltjesFunction.measure_Ioc, StieltjesFunction.measure_Ioc,
      hF a (hab.trans hb), hF b hb]
  · rcases lt_or_ge a t with ha | ha
    · have : Ioc a b ∩ Iio t = Ioo a t := by
        ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.le.trans hb⟩, h3⟩
      rw [this, StieltjesFunction.measure_Ioo, StieltjesFunction.measure_Ioo, hL, hF a ha]
    · have : Ioc a b ∩ Iio t = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, _⟩, h3⟩; linarith
      rw [this, measure_empty, measure_empty]

theorem stagePay_mono (P : Params) (γ : Contract) (t t' : ℝ) (htt : t ≤ t')
    (h : Monotone (L0 γ t')) : stagePay P γ t ≤ stagePay P γ t' := by
  unfold stagePay
  rw [dif_pos h]
  split_ifs with h1
  · have hres := stieltjes_restrict_eq (L0 γ t) (L0 γ t') h1 h t (fun s hs => by
      simp only [L0, if_pos hs, if_pos (lt_of_lt_of_le hs htt)])
    have hsub : {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s ≤ γ.stop [] ∧ s < t} ⊆ Iio t :=
      fun s hs => hs.2.2
    calc ∫⁻ s in {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s ≤ γ.stop [] ∧ s < t},
          ENNReal.ofReal (Real.exp (-(P.r * s))) ∂h1.stieltjesFunction.measure
        = ∫⁻ s in {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s ≤ γ.stop [] ∧ s < t},
          ENNReal.ofReal (Real.exp (-(P.r * s))) ∂h.stieltjesFunction.measure := by
          rw [← Measure.restrict_restrict_of_subset hsub, hres,
            Measure.restrict_restrict_of_subset hsub]
      _ ≤ _ := by
          apply lintegral_mono_set
          intro s hs
          exact ⟨hs.1, hs.2.1, lt_of_lt_of_le hs.2.2 htt⟩
  · exact bot_le

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/P2Meas.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

section StieltjesMeas
variable {α : Type*} [MeasurableSpace α]

lemma measurable_rightLim_family (L : α → ℝ → ℝ) (hL : Measurable (fun q : α × ℝ => L q.1 q.2))
    (hmono : ∀ a, Monotone (L a)) (x : ℝ) :
    Measurable (fun a => (hmono a).stieltjesFunction x) := by
  have hseq : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝[>] x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using this.const_add x
    · exact Eventually.of_forall (fun n => by
        show x < x + 1 / ((n : ℝ) + 1)
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
  refine measurable_of_tendsto_metrizable (f := fun n a => L a (x + 1 / ((n : ℝ) + 1)))
    (fun n => hL.comp (measurable_id.prodMk measurable_const)) ?_
  rw [tendsto_pi_nhds]
  intro a
  rw [Monotone.stieltjesFunction_eq]
  exact ((hmono a).tendsto_rightLim x).comp hseq

lemma measurable_restrict_stieltjes (L : α → ℝ → ℝ)
    (hL : Measurable (fun q : α × ℝ => L q.1 q.2)) (hmono : ∀ a, Monotone (L a)) (N : ℕ) :
    Measurable (fun a => ((hmono a).stieltjesFunction.measure).restrict (Ioc (-(N : ℝ)) N)) := by
  haveI : ∀ a, IsFiniteMeasure (((hmono a).stieltjesFunction.measure).restrict
      (Ioc (-(N : ℝ)) N)) := fun a => by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_lt_top
  have hF := measurable_rightLim_family L hL hmono
  refine Measurable.measure_of_isPiSystem (S := {S | ∃ l u : ℝ, l < u ∧ Ioc l u = S})
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc ℝ))
    (isPiSystem_Ioc (fun x : ℝ => x) (fun x : ℝ => x)) ?_ ?_
  · rintro s ⟨l, u, _, rfl⟩
    simp_rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc,
      StieltjesFunction.measure_Ioc]
    exact ((hF _).sub (hF _)).ennreal_ofReal
  · simp_rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
      StieltjesFunction.measure_Ioc]
    exact ((hF _).sub (hF _)).ennreal_ofReal

/-- Measurability of `a ↦ ∫⁻ b, f a b ∂ν a` for a measurable family of finite measures (not
necessarily uniformly bounded). -/
lemma measurable_lintegral_finite_family (ν : α → Measure ℝ) (hν : Measurable ν)
    (hfin : ∀ a, ν a univ ≠ ⊤) (f : α → ℝ → ℝ≥0∞) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun a => ∫⁻ b, f a b ∂(ν a)) := by
  set c : α → ℝ≥0∞ := fun a => ν a univ + 1 with hc
  have hcm : Measurable c := ((Measure.measurable_coe MeasurableSet.univ).comp hν).add_const 1
  have hc0 : ∀ a, c a ≠ 0 := fun a => by simp [hc]
  have hct : ∀ a, c a ≠ ⊤ := fun a => by simp [hc, hfin a]
  have hκm : Measurable (fun a => (c a)⁻¹ • ν a) := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    simp only [Measure.smul_apply, smul_eq_mul]
    exact hcm.inv.mul ((Measure.measurable_coe hs).comp hν)
  let κ : Kernel α ℝ := ⟨fun a => (c a)⁻¹ • ν a, hκm⟩
  haveI : IsFiniteKernel κ := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun a => ?_⟩⟩
    show ((c a)⁻¹ • ν a) univ ≤ 1
    rw [Measure.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
    rw [ENNReal.div_le_iff (hc0 a) (hct a), one_mul]
    exact le_self_add
  have heq : ∀ a, ∫⁻ b, f a b ∂(ν a) = c a * ∫⁻ b, f a b ∂(κ a) := by
    intro a
    show _ = c a * ∫⁻ b, f a b ∂((c a)⁻¹ • ν a)
    rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (hc0 a) (hct a),
      one_mul]
  simp_rw [heq]
  exact hcm.mul (Measurable.lintegral_kernel_prod_right (κ := κ) hf)

theorem measurable_stieltjes_disc (L : α → ℝ → ℝ) (hL : Measurable (fun q : α × ℝ => L q.1 q.2))
    (hmono : ∀ a, Monotone (L a)) (τ : α → ℝ≥0∞) (hτ : Measurable τ) (r : ℝ) :
    Measurable (fun a => ∫⁻ s in employed (τ a), ENNReal.ofReal (Real.exp (-(r * s)))
      ∂(hmono a).stieltjesFunction.measure) := by
  set g : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-(r * s))) with hg
  have hgm : Measurable g :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_id.const_mul r).neg)
  set h : α → ℝ → ℝ≥0∞ := fun a s => (employed (τ a)).indicator g s with hh
  have hhm : Measurable (Function.uncurry h) := by
    have hset : MeasurableSet {q : α × ℝ | 0 ≤ q.2 ∧ ENNReal.ofReal q.2 ≤ τ q.1} :=
      (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le (ENNReal.measurable_ofReal.comp measurable_snd) (hτ.comp measurable_fst))
    have : Function.uncurry h =
        {q : α × ℝ | 0 ≤ q.2 ∧ ENNReal.ofReal q.2 ≤ τ q.1}.indicator (fun q => g q.2) := by
      ext ⟨a, s⟩
      simp only [Function.uncurry_apply_pair, hh, Set.indicator, employed, Set.mem_ofPred_eq]
      by_cases hc : (0 ≤ s ∧ ENNReal.ofReal s ≤ τ a) <;> simp [hc]
    rw [this]
    exact (hgm.comp measurable_snd).indicator hset
  have hW : ∀ N : ℕ, MeasurableSet (Ioc (-(N : ℝ)) N) := fun N => measurableSet_Ioc
  have key : ∀ a, ∫⁻ s in employed (τ a), g s ∂(hmono a).stieltjesFunction.measure =
      ⨆ N : ℕ, ∫⁻ s, h a s ∂(((hmono a).stieltjesFunction.measure).restrict
        (Ioc (-(N : ℝ)) N)) := by
    intro a
    rw [← lintegral_indicator (measurableSet_employed _)]
    simp_rw [← lintegral_indicator (hW _)]
    rw [← lintegral_iSup]
    · congr 1; ext s
      simp only [hh]
      apply le_antisymm
      · obtain ⟨N, hN⟩ := exists_nat_gt |s|
        refine le_iSup_of_le N (le_of_eq ?_)
        rw [Set.indicator_of_mem (show s ∈ Ioc (-(N : ℝ)) N from
          ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩)]
      · exact iSup_le fun N => Set.indicator_le_self _ _ _
    · intro N
      exact (hhm.comp (measurable_const.prodMk measurable_id)).indicator (hW N)
    · intro N M hNM s
      apply Set.indicator_le_indicator_of_subset
      · apply Ioc_subset_Ioc
        · have : (N : ℝ) ≤ M := by exact_mod_cast hNM
          linarith
        · exact_mod_cast hNM
      · intro _; exact bot_le
  simp_rw [key]
  refine Measurable.iSup fun N => ?_
  refine measurable_lintegral_finite_family _ (measurable_restrict_stieltjes L hL hmono N)
    (fun a => ?_) h hhm
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, StieltjesFunction.measure_Ioc]
  exact ENNReal.ofReal_ne_top

end StieltjesMeas

theorem measurableSet_good (P : Params) : MeasurableSet {ω : Omega | IsGood P ω} := by
  have h1 : MeasurableSet {ω : Omega | ∀ k, 0 < (ω k).1} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k =>
      measurableSet_lt measurable_const (measurable_pi_apply k).fst
  have h2 : {ω : Omega | Tendsto (sT P ω) atTop atTop} =
      ⋂ b : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {ω : Omega | (b : ℝ) ≤ sT P ω n} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, tendsto_atTop_atTop]
    constructor
    · intro h b; exact h b
    · intro h b
      obtain ⟨N, hN⟩ := h ⌈b⌉₊
      exact ⟨N, fun n hn => (Nat.le_ceil b).trans (hN n hn)⟩
  have h3 : MeasurableSet {ω : Omega | Tendsto (sT P ω) atTop atTop} := by
    rw [h2]
    exact MeasurableSet.iInter fun b => MeasurableSet.iUnion fun N => MeasurableSet.iInter
      fun n => MeasurableSet.iInter fun _ => measurableSet_le measurable_const (measurable_sT P n)
  exact h1.inter h3

lemma stieltjes_congr {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g) (h : f = g) :
    hf.stieltjesFunction = hg.stieltjesFunction := by
  subst h; rfl

open Classical in
lemma disc_helper {α : Type*} [MeasurableSpace α] (P : Params) (G : α → Contract)
    (ωof : α → Omega) (hωof : Measurable ωof) (τ' : α → ℝ≥0∞) (hτ : Measurable τ')
    (L' : α × ℝ → ℝ) (hL : Measurable L')
    (hgood : ∀ a, IsGood P (ωof a) → Monotone (payPath P (G a) sbar (ωof a)) ∧
      termTime P (G a) sbar (ωof a) = τ' a ∧ ∀ s, payPath P (G a) sbar (ωof a) s = L' (a, s)) :
    ∃ D : α → ℝ≥0∞, Measurable D ∧
      ∀ a, IsGood P (ωof a) → discPayment P (G a) sbar (ωof a) = D a := by
  set L'' : α → ℝ → ℝ := fun a s => if IsGood P (ωof a) then L' (a, s) else 0 with hL''
  have hL''m : Measurable (fun q : α × ℝ => L'' q.1 q.2) := by
    simp only [hL'']
    exact Measurable.ite ((measurableSet_good P).preimage (hωof.comp measurable_fst)) hL
      measurable_const
  have hfun : ∀ a, IsGood P (ωof a) → payPath P (G a) sbar (ωof a) = L'' a := by
    intro a hg
    ext s
    simp only [hL'', if_pos hg]
    exact (hgood a hg).2.2 s
  have hmono : ∀ a, Monotone (L'' a) := by
    intro a
    by_cases hg : IsGood P (ωof a)
    · rw [← hfun a hg]; exact (hgood a hg).1
    · intro x y _
      simp only [hL'', if_neg hg, le_refl]
  refine ⟨fun a => ∫⁻ s in employed (τ' a), ENNReal.ofReal (Real.exp (-(P.r * s)))
      ∂(hmono a).stieltjesFunction.measure,
    measurable_stieltjes_disc L'' hL''m hmono τ' hτ P.r, fun a hg => ?_⟩
  obtain ⟨hm, hτe, -⟩ := hgood a hg
  unfold discPayment
  rw [dif_pos hm, hτe, stieltjes_congr hm (hmono a) (hfun a hg)]

theorem disc_ae_eq_of_treeOK (P : Params) (γ : Contract) (hγ : TreeOK P γ) :
    ∃ D : Omega → ℝ≥0∞, Measurable D ∧ ∀ ω, IsGood P ω → discPayment P γ sbar ω = D ω := by
  obtain ⟨hmono, ⟨τ', hτ, hτeq⟩, ⟨L', hL, hLeq⟩⟩ := hγ
  exact disc_helper P (fun _ => γ) id measurable_id τ' hτ L' hL
    (fun ω hg => ⟨hmono ω hg, hτeq ω hg, hLeq ω hg⟩)

theorem disc_measurable_family {β : Type*} [MeasurableSpace β] (P : Params) (G : β → Contract)
    (τ' : β × Omega → ℝ≥0∞) (hτ : Measurable τ') (L' : β × Omega × ℝ → ℝ) (hL : Measurable L')
    (hgood : ∀ b ω, IsGood P ω → Monotone (payPath P (G b) sbar ω) ∧
      termTime P (G b) sbar ω = τ' (b, ω) ∧ ∀ s, payPath P (G b) sbar ω s = L' (b, ω, s)) :
    ∃ D : β × Omega → ℝ≥0∞, Measurable D ∧
      ∀ b ω, IsGood P ω → discPayment P (G b) sbar ω = D (b, ω) := by
  obtain ⟨D, hD, hDeq⟩ := disc_helper P (fun q : β × Omega => G q.1) Prod.snd measurable_snd τ' hτ
    (fun q : (β × Omega) × ℝ => L' (q.1.1, q.1.2, q.2))
    (hL.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
    (fun q hg => hgood q.1 q.2 hg)
  exact ⟨D, hD, fun b ω hg => hDeq (b, ω) hg⟩

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/P2Stage.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

lemma ac_comp_lip {f g : ℝ → ℝ} {s : Set ℝ} {K : ℝ≥0} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hfs : ∀ x ∈ uIcc a b, f x ∈ s)
    (hg : LipschitzOnWith K g s) : AbsolutelyContinuousOnInterval (fun x => g (f x)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := hf (ε / (K + 1)) (by positivity)
  refine ⟨δ, hδ, fun E hE hEs => ?_⟩
  have hsum := hδf E hE hEs
  calc ∑ i ∈ Finset.range E.1, dist (g (f (E.2 i).1)) (g (f (E.2 i).2))
      ≤ ∑ i ∈ Finset.range E.1, (K : ℝ) * dist (f (E.2 i).1) (f (E.2 i).2) := by
        apply Finset.sum_le_sum
        intro i hi
        exact (lipschitzOnWith_iff_dist_le_mul.mp hg) _ (hfs _ (hE.1 i hi).1) _
          (hfs _ (hE.1 i hi).2)
    _ = K * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) := by
        rw [Finset.mul_sum]
    _ ≤ K * (ε / (K + 1)) := by gcongr
    _ < (K + 1) * (ε / (K + 1)) := by gcongr; linarith
    _ = ε := by field_simp

/-- Properties of `H = F + id` for a concave `F` with `F' ≥ -1`. -/
lemma H_slope (F : ℝ → ℝ) (hconc : ConcaveOn ℝ (Ici 0) F) (hdiff : DifferentiableOn ℝ F (Ici 0))
    (hder : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w) (x y : ℝ) (hx : 0 ≤ x)
    (hxy : x ≤ y) :
    0 ≤ (F y + y) - (F x + x) ∧
      (F y + y) - (F x + x) ≤ (derivWithin F (Ici 0) 0 + 1) * (y - x) := by
  rcases eq_or_lt_of_le hxy with h | h
  · subst h; simp
  have hxm : x ∈ Ici (0:ℝ) := hx
  have hym : y ∈ Ici (0:ℝ) := hx.trans hxy
  have h1 := hconc.slope_le_derivWithin hxm hym h (hdiff x hxm)
  have h2 := hconc.derivWithin_le_slope hxm hym h (hdiff y hym)
  have h3 := hconc.antitoneOn_derivWithin hdiff (Set.self_mem_Ici) hxm hx
  have h4 := hder y (hx.trans hxy)
  rw [slope_def_field] at h1 h2
  have hpos : 0 < y - x := by linarith
  rw [div_le_iff₀ hpos] at h1
  rw [le_div_iff₀ hpos] at h2
  constructor
  · nlinarith
  · nlinarith

lemma measurableSet_stageSet (θ : ℝ≥0∞) : MeasurableSet (stageSet θ) :=
  (measurableSet_le measurable_const measurable_id).inter
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

/-- The density `k(v) = 1_S(v) e^{-a v} µ J̄(v)`. -/
noncomputable def kfun (P : Params) (θ : ℝ≥0∞) (Ju Jo : ℝ → ℝ) (v : ℝ) : ℝ :=
  (stageSet θ).indicator
    (fun v => Real.exp (-((P.r + P.mu) * v)) * (P.mu * (P.p * Ju v + (1 - P.p) * Jo v))) v

lemma kfun_nonneg (P : Params) (θ : ℝ≥0∞) (Ju Jo : ℝ → ℝ) (hJu0 : ∀ t, 0 ≤ Ju t)
    (hJo0 : ∀ t, 0 ≤ Jo t) (v : ℝ) : 0 ≤ kfun P θ Ju Jo v := by
  unfold kfun
  apply Set.indicator_nonneg
  intro x _
  have := P.p_lt_one
  have := P.p_pos
  have := P.mu_pos
  have h1 := hJu0 x
  have h2 := hJo0 x
  have : 0 ≤ 1 - P.p := by linarith
  positivity

lemma kfun_integrable (P : Params) (θ : ℝ≥0∞) (Ju Jo : ℝ → ℝ)
    (hint : IntegrableOn (fun v => Real.exp (-((P.r + P.mu) * v)) *
      (P.p * Ju v + (1 - P.p) * Jo v)) (stageSet θ)) :
    Integrable (kfun P θ Ju Jo) := by
  unfold kfun
  rw [integrable_indicator_iff (measurableSet_stageSet θ)]
  have := hint.const_mul P.mu
  refine this.congr ?_
  filter_upwards with v
  ring

lemma kfun_eq_zero_of_neg (P : Params) (θ : ℝ≥0∞) (Ju Jo : ℝ → ℝ) (v : ℝ) (hv : v < 0) :
    kfun P θ Ju Jo v = 0 := by
  unfold kfun
  apply Set.indicator_of_notMem
  intro h; exact absurd h.1 (not_le.mpr hv)

lemma Wnp_eq (P : Params) (θ : ℝ≥0∞) (Ju Jo : ℝ → ℝ)
    (hk : Integrable (kfun P θ Ju Jo)) (t : ℝ) (ht : 0 ≤ t) :
    Wnp P θ Ju Jo t = Real.exp ((P.r + P.mu) * t) *
      ((∫ v, kfun P θ Ju Jo v) - ∫ v in (0:ℝ)..t, kfun P θ Ju Jo v) := by
  unfold Wnp
  set a := P.r + P.mu
  have h1 : ∀ v, Real.exp (-(a * (v - t))) * (P.mu * (P.p * Ju v + (1 - P.p) * Jo v)) =
      Real.exp (a * t) * (Real.exp (-(a * v)) * (P.mu * (P.p * Ju v + (1 - P.p) * Jo v))) := by
    intro v
    rw [show Real.exp (-(a * (v - t))) = Real.exp (a * t) * Real.exp (-(a * v)) by
      rw [← Real.exp_add]; ring_nf]
    ring
  simp only [h1]
  rw [integral_const_mul]
  congr 1
  have h2 : ∫ v in stageSet θ ∩ Ici t,
      Real.exp (-(a * v)) * (P.mu * (P.p * Ju v + (1 - P.p) * Jo v)) =
      ∫ v in Ici t, kfun P θ Ju Jo v := by
    unfold kfun
    rw [setIntegral_indicator (measurableSet_stageSet θ), Set.inter_comm]
  rw [h2, integral_Ici_eq_integral_Ioi]
  have h3 := integral_add_compl (measurableSet_Ioi (a := t)) hk
  rw [compl_Ioi] at h3
  have h4 : ∫ v in Iic t, kfun P θ Ju Jo v = ∫ v in (0:ℝ)..t, kfun P θ Ju Jo v := by
    rw [intervalIntegral.integral_of_le ht, ← Iic_union_Ioc_eq_Iic ht,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hk.integrableOn
        hk.integrableOn]
    have h5 : ∫ v in Iic (0:ℝ), kfun P θ Ju Jo v = 0 := by
      rw [integral_Iic_eq_integral_Iio]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro v hv
      exact kfun_eq_zero_of_neg P θ Ju Jo v hv
    rw [h5, zero_add]
  rw [← h4]
  linarith

lemma Wnp_nonneg (P : Params) (θ : ℝ≥0∞) (Ju Jo : ℝ → ℝ) (hJu0 : ∀ t, 0 ≤ Ju t)
    (hJo0 : ∀ t, 0 ≤ Jo t) (t : ℝ) : 0 ≤ Wnp P θ Ju Jo t := by
  unfold Wnp
  apply setIntegral_nonneg_of_ae
  filter_upwards with v
  have := P.p_lt_one
  have := P.p_pos
  have := P.mu_pos
  have h1 := hJu0 v
  have h2 := hJo0 v
  have : 0 ≤ 1 - P.p := by linarith
  positivity

lemma H_lip (F : ℝ → ℝ) (hconc : ConcaveOn ℝ (Ici 0) F) (hdiff : DifferentiableOn ℝ F (Ici 0))
    (hder : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w) :
    LipschitzOnWith (derivWithin F (Ici 0) 0 + 1).toNNReal (fun z => F z + z) (Ici 0) := by
  have hK : 0 ≤ derivWithin F (Ici 0) 0 + 1 := by linarith [hder 0 le_rfl]
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  rw [Real.coe_toNNReal _ hK, Real.dist_eq, Real.dist_eq]
  rcases le_total x y with h | h
  · obtain ⟨h1, h2⟩ := H_slope F hconc hdiff hder x y hx h
    rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h2
  · obtain ⟨h1, h2⟩ := H_slope F hconc hdiff hder y x hy h
    rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
    exact h2

lemma key_alg (P : Params) (F : ℝ → ℝ) (w ju jo : ℝ)
    (hPhi : Phi P F w (ju - w) (jo - w) ≤ 0) :
    P.mu * (P.p * (P.Ru + (F ju + ju)) + (1 - P.p) * (P.Ro + (F jo + jo))) - P.c ≤
      (P.r + P.mu) * (F w + w) - (derivWithin F (Ici 0) w + 1) *
        ((P.r + P.mu) * w - P.mu * (P.p * ju + (1 - P.p) * jo)) := by
  unfold Phi at hPhi
  rw [show w + (ju - w) = ju by ring, show w + (jo - w) = jo by ring] at hPhi
  linarith

noncomputable def Wf (a C : ℝ) (K : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp (a * t) * (C - K t)

lemma hasDerivAt_G (F : ℝ → ℝ) (hdiff : DifferentiableOn ℝ F (Ici 0)) (a C : ℝ) (K : ℝ → ℝ)
    (hWnn : ∀ y, 0 ≤ y → 0 ≤ Wf a C K y) (x κ : ℝ) (hx : 0 < x) (hK : HasDerivAt K κ x) :
    HasDerivAt (fun y => Real.exp (-(a * y)) * (F (Wf a C K y) + Wf a C K y))
      (Real.exp (-(a * x)) * (-a * (F (Wf a C K x) + Wf a C K x) +
        (derivWithin F (Ici 0) (Wf a C K x) + 1) * (a * Wf a C K x - Real.exp (a * x) * κ))) x := by
  have he : HasDerivAt (fun y => Real.exp (a * y)) (Real.exp (a * x) * (a * 1)) x :=
    ((hasDerivAt_id x).const_mul a).exp
  have hCK : HasDerivAt (fun y => C - K y) (0 - κ) x := (hasDerivAt_const x C).sub hK
  have hW : HasDerivAt (Wf a C K) (Real.exp (a * x) * (a * 1) * (C - K x) +
      Real.exp (a * x) * (0 - κ)) x := he.mul hCK
  have hF : HasDerivWithinAt F (derivWithin F (Ici 0) (Wf a C K x)) (Ici 0) (Wf a C K x) :=
    (hdiff _ (hWnn x hx.le)).hasDerivWithinAt
  have hev : ∀ᶠ y in 𝓝 x, Wf a C K y ∈ Ici (0:ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hWnn y (le_of_lt hy)
  have hFW := hF.comp_hasDerivAt x hW hev
  have hH := hFW.add hW
  have hen : HasDerivAt (fun y => Real.exp (-(a * y))) (Real.exp (-(a * x)) * (-(a * 1))) x :=
    ((hasDerivAt_id x).const_mul a).neg.exp
  have hG := hen.mul hH
  refine HasDerivAt.congr_deriv hG ?_
  simp only [Pi.add_apply, Function.comp_apply]
  unfold Wf
  ring

lemma G_ac (F : ℝ → ℝ) (hconc : ConcaveOn ℝ (Ici 0) F) (hdiff : DifferentiableOn ℝ F (Ici 0))
    (hder : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w) (a C : ℝ) (k : ℝ → ℝ)
    (hk : Integrable k) (b : ℝ) (hb : 0 ≤ b)
    (hWnn : ∀ y, 0 ≤ y → 0 ≤ Wf a C (fun y => ∫ v in (0:ℝ)..y, k v) y) :
    AbsolutelyContinuousOnInterval (fun y => Real.exp (-(a * y)) *
      (F (Wf a C (fun y => ∫ v in (0:ℝ)..y, k v) y) +
        Wf a C (fun y => ∫ v in (0:ℝ)..y, k v) y)) 0 b := by
  have hKac : AbsolutelyContinuousOnInterval (fun y => ∫ v in (0:ℝ)..y, k v) 0 b :=
    (hk.intervalIntegrable).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => C) 0 b :=
    (LipschitzWith.const C).lipschitzOnWith.absolutelyContinuousOnInterval
  have hCK := hconst.fun_sub hKac
  have hexp : AbsolutelyContinuousOnInterval (fun y => Real.exp (a * y)) 0 b :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hexpn : AbsolutelyContinuousOnInterval (fun y => Real.exp (-(a * y))) 0 b :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hWac : AbsolutelyContinuousOnInterval (Wf a C (fun y => ∫ v in (0:ℝ)..y, k v)) 0 b :=
    hexp.fun_mul hCK
  have hHW := ac_comp_lip hWac (s := Ici 0) (fun y hy => by
      rw [uIcc_of_le hb] at hy
      exact hWnn y hy.1) (H_lip F hconc hdiff hder)
  exact hexpn.fun_mul hHW

lemma Wnp_eq_Wf (P : Params) (θ : ℝ≥0∞) (Ju Jo : ℝ → ℝ)
    (hk : Integrable (kfun P θ Ju Jo)) (t : ℝ) (ht : 0 ≤ t) :
    Wnp P θ Ju Jo t = Wf (P.r + P.mu) (∫ v, kfun P θ Ju Jo v)
      (fun y => ∫ v in (0:ℝ)..y, kfun P θ Ju Jo v) t := by
  rw [Wnp_eq P θ Ju Jo hk t ht]; rfl

/-- Stage verification inequality: if the post-event values satisfy the local incentive
constraints relative to `W'`, then the principal's stage surplus, valued with `H = F + id`
at the post-event values, is at most `H(W'(0))`. -/
theorem stage_verif (P : Params) (F : ℝ → ℝ)
    (hPhi : ∀ w Hu Ho : ℝ, 0 ≤ w → P.Ru ≤ Hu → P.beta ≤ P.p * Hu + (1 - P.p) * Ho →
      0 ≤ w + Ho → Phi P F w Hu Ho ≤ 0)
    (hconc : ConcaveOn ℝ (Ici 0) F) (hdiff : DifferentiableOn ℝ F (Ici 0))
    (hder : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w) (hF0 : F 0 = 0)
    (M : ℝ) (hM : ∀ x : ℝ, 0 ≤ x → F x + x ≤ M)
    (θ : ℝ≥0∞) (Ju Jo : ℝ → ℝ) (hJu : Measurable Ju) (hJo : Measurable Jo)
    (hJu0 : ∀ t, 0 ≤ Ju t) (hJo0 : ∀ t, 0 ≤ Jo t)
    (hint : IntegrableOn (fun v => Real.exp (-((P.r + P.mu) * v)) *
      (P.p * Ju v + (1 - P.p) * Jo v)) (stageSet θ))
    (hIC : ∀ᵐ t ∂volume, t ∈ stageSet θ →
      P.Ru + Wnp P θ Ju Jo t ≤ Ju t ∧
      P.beta + Wnp P θ Ju Jo t ≤ P.p * Ju t + (1 - P.p) * Jo t) :
    ∫ t in stageSet θ, Real.exp (-((P.r + P.mu) * t)) *
      (P.mu * (P.p * (P.Ru + (F (Ju t) + Ju t)) + (1 - P.p) * (P.Ro + (F (Jo t) + Jo t)))
        - P.c) ≤ F (Wnp P θ Ju Jo 0) + Wnp P θ Ju Jo 0 := by
  have hr := P.r_pos
  have hmu := P.mu_pos
  have hp := P.p_pos
  have hp1 := P.p_lt_one
  have hR := P.Ru_pos
  have hRo := P.Ro_nonneg
  have hc := P.c_pos
  have ha0 : 0 < P.r + P.mu := by linarith
  have hk : Integrable (kfun P θ Ju Jo) := kfun_integrable P θ Ju Jo hint
  have hWnn : ∀ y, 0 ≤ y → 0 ≤ Wf (P.r + P.mu) (∫ v, kfun P θ Ju Jo v)
      (fun y => ∫ v in (0:ℝ)..y, kfun P θ Ju Jo v) y := by
    intro y hy
    rw [← Wnp_eq_Wf P θ Ju Jo hk y hy]
    exact Wnp_nonneg P θ Ju Jo hJu0 hJo0 y
  have hH0 : ∀ x, 0 ≤ x → 0 ≤ F x + x := by
    intro x hx
    have := (H_slope F hconc hdiff hder 0 x le_rfl hx).1
    rw [hF0] at this; linarith
  have hM0 : 0 ≤ M := by have := hM 0 le_rfl; rw [hF0] at this; linarith
  -- measurability of the integrand
  have hFc : Continuous (fun y => F (max y 0)) :=
    hdiff.continuousOn.comp_continuous (continuous_id.max continuous_const)
      (fun y => le_max_right y 0)
  have hFJu : Measurable (fun t => F (Ju t)) := by
    have : (fun t => F (Ju t)) = fun t => F (max (Ju t) 0) := by
      funext t; rw [max_eq_left (hJu0 t)]
    rw [this]; exact hFc.measurable.comp hJu
  have hFJo : Measurable (fun t => F (Jo t)) := by
    have : (fun t => F (Jo t)) = fun t => F (max (Jo t) 0) := by
      funext t; rw [max_eq_left (hJo0 t)]
    rw [this]; exact hFc.measurable.comp hJo
  set f : ℝ → ℝ := fun t => Real.exp (-((P.r + P.mu) * t)) *
      (P.mu * (P.p * (P.Ru + (F (Ju t) + Ju t)) + (1 - P.p) * (P.Ro + (F (Jo t) + Jo t)))
        - P.c) with hfdef
  have hfm : Measurable f := by
    simp only [hfdef]
    refine (Real.continuous_exp.measurable.comp ((measurable_id.const_mul _).neg)).mul ?_
    exact (((((hFJu.add hJu).const_add _).const_mul _).add
      (((hFJo.add hJo).const_add _).const_mul _)).const_mul _).sub_const _
  set B := P.mu * (P.Ru + P.Ro + 2 * M) + P.c with hB
  have hbound : ∀ t, ‖f t‖ ≤ Real.exp (-((P.r + P.mu) * t)) * B := by
    intro t
    have h1 := hH0 (Ju t) (hJu0 t)
    have h2 := hH0 (Jo t) (hJo0 t)
    have h1' := hM (Ju t) (hJu0 t)
    have h2' := hM (Jo t) (hJo0 t)
    have q1 : 0 ≤ P.p * (P.Ru + (F (Ju t) + Ju t)) := by positivity
    have q2 : 0 ≤ (1 - P.p) * (P.Ro + (F (Jo t) + Jo t)) :=
      mul_nonneg (by linarith) (by linarith)
    have q3 : P.p * (P.Ru + (F (Ju t) + Ju t)) ≤ P.Ru + M := by
      have := mul_le_of_le_one_left (by linarith : (0:ℝ) ≤ P.Ru + (F (Ju t) + Ju t)) hp1.le
      linarith
    have q4 : (1 - P.p) * (P.Ro + (F (Jo t) + Jo t)) ≤ P.Ro + M := by
      have := mul_le_of_le_one_left (by linarith : (0:ℝ) ≤ P.Ro + (F (Jo t) + Jo t))
        (by linarith : 1 - P.p ≤ 1)
      linarith
    have hin : |P.mu * (P.p * (P.Ru + (F (Ju t) + Ju t)) + (1 - P.p) * (P.Ro + (F (Jo t) + Jo t)))
        - P.c| ≤ B := by
      rw [abs_le]
      constructor
      · have : 0 ≤ P.mu * (P.p * (P.Ru + (F (Ju t) + Ju t)) +
            (1 - P.p) * (P.Ro + (F (Jo t) + Jo t))) := by positivity
        nlinarith
      · have : P.mu * (P.p * (P.Ru + (F (Ju t) + Ju t)) +
            (1 - P.p) * (P.Ro + (F (Jo t) + Jo t))) ≤ P.mu * (P.Ru + P.Ro + 2 * M) := by
          apply mul_le_mul_of_nonneg_left _ hmu.le; linarith
        linarith
    simp only [hfdef]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hin (Real.exp_pos _).le
  have hdom : IntegrableOn (fun x => Real.exp (-((P.r + P.mu) * x)) * B) (Ioi 0) := by
    have := (exp_neg_integrableOn_Ioi 0 ha0).mul_const B
    exact IntegrableOn.congr_fun this (fun x _ => by simp only [neg_mul]) measurableSet_Ioi
  have hfint : IntegrableOn f (Ioi 0) :=
    Integrable.mono' hdom hfm.aestronglyMeasurable (ae_of_all _ hbound)
  -- the main bound on bounded windows
  have hmain : ∀ b, 0 ≤ b → Ioo 0 b ⊆ stageSet θ →
      ∫ x in (0:ℝ)..b, f x ≤ F (Wnp P θ Ju Jo 0) + Wnp P θ Ju Jo 0 := by
    intro b hb hbS
    have hGac := G_ac F hconc hdiff hder (P.r + P.mu) (∫ v, kfun P θ Ju Jo v)
      (kfun P θ Ju Jo) hk b hb hWnn
    have hFTC := hGac.integral_deriv_eq_sub
    have hderiv_ae := LocallyIntegrable.ae_hasDerivAt_integral hk.locallyIntegrable
    have hfii : IntervalIntegrable f volume 0 b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
        (hfint.mono_set Ioc_subset_Ioi_self)
    have hle : ∫ x in (0:ℝ)..b, f x ≤ ∫ x in (0:ℝ)..b, -(deriv (fun y => Real.exp (-((P.r + P.mu) * y)) *
        (F (Wf (P.r + P.mu) (∫ v, kfun P θ Ju Jo v) (fun y => ∫ v in (0:ℝ)..y, kfun P θ Ju Jo v) y) +
          Wf (P.r + P.mu) (∫ v, kfun P θ Ju Jo v)
            (fun y => ∫ v in (0:ℝ)..y, kfun P θ Ju Jo v) y)) x) := by
      apply intervalIntegral.integral_mono_ae_restrict hb hfii hGac.intervalIntegrable_deriv.neg
      rw [EventuallyLE, ← Measure.restrict_congr_set Ioo_ae_eq_Icc,
        ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hderiv_ae, hIC] with x hx1 hx2 hx3
      have hxS : x ∈ stageSet θ := hbS hx3
      obtain ⟨hic1, hic2⟩ := hx2 hxS
      have hd := hasDerivAt_G F hdiff (P.r + P.mu) (∫ v, kfun P θ Ju Jo v)
        (fun y => ∫ v in (0:ℝ)..y, kfun P θ Ju Jo v) hWnn x (kfun P θ Ju Jo x) hx3.1 (hx1 0)
      rw [Pi.neg_apply, hd.deriv]
      have hkx : kfun P θ Ju Jo x = Real.exp (-((P.r + P.mu) * x)) *
          (P.mu * (P.p * Ju x + (1 - P.p) * Jo x)) := Set.indicator_of_mem hxS _
      rw [← Wnp_eq_Wf P θ Ju Jo hk x hx3.1.le, hkx]
      set W := Wnp P θ Ju Jo x
      have hW0 : 0 ≤ W := Wnp_nonneg P θ Ju Jo hJu0 hJo0 x
      have hPh := hPhi W (Ju x - W) (Jo x - W) hW0 (by linarith) (by linarith)
        (by linarith [hJo0 x])
      have halg := key_alg P F W (Ju x) (Jo x) hPh
      have hee : Real.exp ((P.r + P.mu) * x) * (Real.exp (-((P.r + P.mu) * x)) *
          (P.mu * (P.p * Ju x + (1 - P.p) * Jo x))) = P.mu * (P.p * Ju x + (1 - P.p) * Jo x) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      rw [hee]
      simp only [hfdef]
      have hpos := (Real.exp_pos (-((P.r + P.mu) * x))).le
      have := mul_le_mul_of_nonneg_left halg hpos
      linarith
    rw [intervalIntegral.integral_neg, hFTC] at hle
    have hGb : 0 ≤ Real.exp (-((P.r + P.mu) * b)) *
        (F (Wf (P.r + P.mu) (∫ v, kfun P θ Ju Jo v) (fun y => ∫ v in (0:ℝ)..y, kfun P θ Ju Jo v) b) +
          Wf (P.r + P.mu) (∫ v, kfun P θ Ju Jo v)
            (fun y => ∫ v in (0:ℝ)..y, kfun P θ Ju Jo v) b) :=
      mul_nonneg (Real.exp_pos _).le (hH0 _ (hWnn b hb))
    have hG0 := Wnp_eq_Wf P θ Ju Jo hk 0 le_rfl
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at hle ⊢
    rw [hG0]
    linarith
  by_cases hθ : θ = ⊤
  · have hS : stageSet θ = Ici 0 := by
      ext t; simp [stageSet, hθ]
    rw [hS, integral_Ici_eq_integral_Ioi]
    have hT := intervalIntegral_tendsto_integral_Ioi 0 hfint tendsto_id
    refine le_of_tendsto hT ?_
    filter_upwards [eventually_ge_atTop 0] with b hb
    exact hmain b hb (by rw [hS]; exact fun t ht => le_of_lt ht.1)
  · have hS : stageSet θ = Ico 0 θ.toReal := by
      ext t
      simp only [stageSet, mem_ofPred_eq, mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, (ENNReal.ofReal_lt_iff_lt_toReal h1 hθ).mp h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, (ENNReal.ofReal_lt_iff_lt_toReal h1 hθ).mpr h2⟩
    rw [hS, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ENNReal.toReal_nonneg]
    exact hmain _ ENNReal.toReal_nonneg (by rw [hS]; exact Ioo_subset_Ico_self)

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


-- ===== Solutions/DMH/P2Rec.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

/-! ### `sbar` is measurable; payment paths of limited-liability contracts are monotone -/

lemma rec_sbar_measurable (P : Params) : IsMeasurableStrategy P sbar := by
  refine ⟨fun h => measurable_const, ?_, fun k => ⟨?_, ?_⟩⟩
  · have : (fun q : Omega × ℝ => effortAt P sbar q.1 q.2) = fun _ => true := by
      funext q; rfl
    rw [this]; exact measurable_const
  · simp only [run_sbar]
    exact ENNReal.measurable_ofReal.comp (measurable_sT P k)
  · have : (fun ω => observedFlag P sbar ω k) = fun _ => true := by
      funext ω; simp [observedFlag, arrival_sbar]
    rw [this]; exact measurable_const

lemma rec_sT_zero (P : Params) (ω : Omega) : sT P ω 0 = 0 := by simp [sT]

lemma rec_pub_zero (P : Params) (ω : Omega) : pub P ω 0 = [] := by simp [pub]

lemma rec_sT_lt_succ (P : Params) (ω : Omega) (hω : IsGood P ω) (j : ℕ) :
    sT P ω j < sT P ω (j + 1) := by
  rw [sT_succ]
  have : 0 < max (ω j).1 0 / P.mu := div_pos (lt_max_of_lt_left (hω.1 j)) P.mu_pos
  linarith

lemma rec_LL_chain (P : Params) (γ : Contract) (hLL : IsLimitedLiability γ) (ω : Omega)
    (hω : IsGood P ω) (i : ℕ) (s : ℝ) (hs : s < sT P ω (i + 1)) :
    ∀ d : ℕ, ∀ t : ℝ, s ≤ t → sT P ω (i + d) ≤ t →
      γ.pay (pub P ω i) s ≤ γ.pay (pub P ω (i + d)) t := by
  intro d
  induction d with
  | zero => intro t hst _; exact hLL.1 _ hst
  | succ d ih =>
    intro t hst ht
    have hsj : sT P ω (i + d) < sT P ω (i + d + 1) := rec_sT_lt_succ P ω hω (i + d)
    have hs' : s < sT P ω (i + d + 1) := lt_of_lt_of_le hs (sT_mono P ω (by omega))
    have hu : max s (sT P ω (i + d)) < sT P ω (i + d + 1) := max_lt hs' hsj
    have h1 := ih (max s (sT P ω (i + d))) (le_max_left _ _) (le_max_right _ _)
    have h2 : γ.pay (pub P ω (i + d)) (max s (sT P ω (i + d))) ≤
        Function.leftLim (γ.pay (pub P ω (i + d))) (sT P ω (i + d + 1)) :=
      Monotone.le_leftLim (hLL.1 _) hu
    have h3 := hLL.2.2 (pub P ω (i + d)) (sT P ω (i + d + 1), (ω (i + d)).2) (by
      intro x hx
      simp only [pub, List.mem_map, List.mem_range] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      exact sT_mono P ω (by omega))
    rw [← pub_succ] at h3
    have h4 : γ.pay (pub P ω (i + d + 1)) (sT P ω (i + d + 1)) ≤
        γ.pay (pub P ω (i + d + 1)) t := hLL.1 _ (by
      rw [show i + (d + 1) = i + d + 1 by omega] at ht; exact ht)
    rw [show i + (d + 1) = i + d + 1 by omega]
    exact h1.trans (h2.trans (h3.trans h4))

lemma rec_mono_payPath_of_LL (P : Params) (γ : Contract) (hLL : IsLimitedLiability γ) (ω : Omega)
    (hω : IsGood P ω) : Monotone (payPath P γ sbar ω) := by
  set F := firstAfter (fun k => sT P ω (k + 1)) (sT_succ_tendsto P ω hω) with hF
  have hpp : ∀ t, 0 ≤ t → payPath P γ sbar ω t = γ.pay (pub P ω (F t)) t := by
    intro t ht
    unfold payPath
    rw [if_neg (not_lt.mpr ht), numArrivals_sbar P ω hω t ht, run_sbar, publicPart_hist]
  intro s t hst
  by_cases ht : t < 0
  · have hs : s < 0 := lt_of_le_of_lt hst ht
    unfold payPath; rw [if_pos hs, if_pos ht]
  have ht0 : 0 ≤ t := not_lt.mp ht
  have hjt : sT P ω (F t) ≤ t := by
    rcases Nat.eq_zero_or_pos (F t) with h | h
    · rw [h, rec_sT_zero]; exact ht0
    · have := (lt_firstAfter_iff _ (sT_succ_strictMono P ω hω) (sT_succ_tendsto P ω hω) t
        (F t - 1)).mp (show F t - 1 < F t by omega)
      rwa [show F t - 1 + 1 = F t by omega] at this
  rw [hpp t ht0]
  by_cases hs : s < 0
  · have e1 : payPath P γ sbar ω s = γ.pay (pub P ω 0) s := by
      unfold payPath; rw [if_pos hs, rec_pub_zero, hLL.2.1 s hs]
    rw [e1]
    have hs1 : s < sT P ω (0 + 1) := lt_of_lt_of_le hs (sT_nonneg P ω _)
    have := rec_LL_chain P γ hLL ω hω 0 s hs1 (F t) t hst (by rw [zero_add]; exact hjt)
    rwa [zero_add] at this
  · have hs0 : 0 ≤ s := not_lt.mp hs
    rw [hpp s hs0]
    have hle : F s ≤ F t := firstAfter_mono _ (sT_succ_strictMono P ω hω) _ hst
    have hs1 : s < sT P ω (F s + 1) := firstAfter_spec _ (sT_succ_tendsto P ω hω) s
    have := rec_LL_chain P γ hLL ω hω (F s) s hs1 (F t - F s) t hst
      (by rw [show F s + (F t - F s) = F t by omega]; exact hjt)
    rwa [show F s + (F t - F s) = F t by omega] at this

theorem treeOK_of_mem (P : Params) (γ : Contract) (hγ : γ ∈ Gamma P) : TreeOK P γ := by
  obtain ⟨hτ, hL⟩ := hγ.2 sbar (rec_sbar_measurable P)
  exact ⟨fun ω hω => rec_mono_payPath_of_LL P γ hγ.1 ω hω, ⟨_, hτ, fun ω _ => rfl⟩,
    ⟨fun q => payPath P γ sbar q.1 q.2, hL, fun ω _ s => rfl⟩⟩

/-! ### Continuations at a first event inside the stage -/

lemma rec_dT_mul (P : Params) (t : ℝ) (ht : 0 < t) (m : Bool) : dT P (P.mu * t, m) = t := by
  show max (P.mu * t) 0 / P.mu = t
  rw [max_eq_left (mul_pos P.mu_pos ht).le, mul_div_cancel_left₀ _ P.mu_pos.ne']

lemma rec_shift_facts (P : Params) (γ : Contract) (hγ : TreeOK P γ) (τ' : Omega → ℝ≥0∞)
    (hτ' : ∀ ω, IsGood P ω → termTime P γ sbar ω = τ' ω) (L' : Omega × ℝ → ℝ)
    (hL' : ∀ ω, IsGood P ω → ∀ s, payPath P γ sbar ω s = L' (ω, s))
    (t : ℝ) (ht : 0 < t) (htθ : ENNReal.ofReal t ≤ γ.stop []) (m : Bool) (ω : Omega)
    (hω : IsGood P ω) :
    Monotone (payPath P (shiftC γ (t, m)) sbar ω) ∧
    termTime P (shiftC γ (t, m)) sbar ω = τ' (consΩ (P.mu * t, m) ω) - ENNReal.ofReal t ∧
    ∀ s, payPath P (shiftC γ (t, m)) sbar ω s =
      if s < 0 then 0 else L' (consΩ (P.mu * t, m) ω, t + s) - Function.leftLim (γ.pay []) t := by
  have hy : 0 < (P.mu * t, m).1 := mul_pos P.mu_pos ht
  have hd : dT P (P.mu * t, m) = t := rec_dT_mul P t ht m
  have hg : IsGood P (consΩ (P.mu * t, m) ω) := isGood_cons P _ ω hy hω
  have hm := hγ.1 _ hg
  have h1 := (mono_shift_of_mono P γ _ hy ω hω hm).1
  rw [hd] at h1
  refine ⟨h1, ?_, ?_⟩
  · have h2 := termTime_cons_gen P γ (P.mu * t, m) ω hω
    rw [hd, if_neg (not_lt.mpr htθ), hτ' _ hg] at h2
    rw [h2, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  · intro s
    by_cases hs : s < 0
    · rw [if_pos hs]; unfold payPath; rw [if_pos hs]
    · rw [if_neg hs]
      have h3 := payPath_cons_gen P γ (P.mu * t, m) hy ω hω (t + s)
      rw [hd, if_neg (by linarith), hL' _ hg, add_sub_cancel_left] at h3
      rw [h3]
      ring

theorem treeOK_shift (P : Params) (γ : Contract) (hγ : TreeOK P γ) (t : ℝ) (ht : 0 < t)
    (htθ : ENNReal.ofReal t ≤ γ.stop []) (m : Bool) : TreeOK P (shiftC γ (t, m)) := by
  obtain ⟨-, ⟨τ', hτm, hτ'⟩, ⟨L', hLm, hL'⟩⟩ := id hγ
  have hf := fun ω hω => rec_shift_facts P γ hγ τ' hτ' L' hL' t ht htθ m ω hω
  have hc : Measurable (fun ω : Omega => consΩ (P.mu * t, m) ω) :=
    measurable_consΩ.comp (measurable_const.prodMk measurable_id)
  refine ⟨fun ω hω => (hf ω hω).1,
    ⟨fun ω => τ' (consΩ (P.mu * t, m) ω) - ENNReal.ofReal t, (hτm.comp hc).sub measurable_const,
      fun ω hω => (hf ω hω).2.1⟩,
    ⟨fun q => if q.2 < 0 then 0 else
      L' (consΩ (P.mu * t, m) q.1, t + q.2) - Function.leftLim (γ.pay []) t, ?_,
      fun ω hω s => (hf ω hω).2.2 s⟩⟩
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const
    ((hLm.comp ((hc.comp measurable_fst).prodMk (measurable_const.add measurable_snd))).sub
      measurable_const)


/-! ### Measurable versions of the continuation values -/

lemma rec_exists_good (P : Params) : ∃ ω, IsGood P ω := (ae_good P).exists

lemma rec_pay_nil_monoOn (P : Params) (γ : Contract) (hγ : TreeOK P γ) :
    MonotoneOn (γ.pay []) (Ici 0) := by
  obtain ⟨ω0, hω0⟩ := rec_exists_good P
  intro a ha b hb hab
  have ha' : (0 : ℝ) ≤ a := ha
  have hb' : (0 : ℝ) ≤ b := hb
  have hb1 : (0 : ℝ) < b + 1 := by linarith
  have hy : 0 < (P.mu * (b + 1), true).1 := mul_pos P.mu_pos hb1
  have hg := isGood_cons P _ ω0 hy hω0
  have hm := hγ.1 _ hg hab
  have hd : dT P (P.mu * (b + 1), true) = b + 1 := rec_dT_mul P (b + 1) hb1 true
  rw [payPath_cons_gen P γ _ hy ω0 hω0, payPath_cons_gen P γ _ hy ω0 hω0, hd,
    if_pos (show a < b + 1 by linarith), if_pos (show b < b + 1 by linarith),
    if_neg (not_lt.mpr ha'), if_neg (not_lt.mpr hb')] at hm
  exact hm

lemma rec_measurable_Gsum2 {β : Type*} [MeasurableSpace β] (P : Params) (τ : β × Omega → ℝ≥0∞)
    (hτ : Measurable τ) :
    Measurable (fun q : β × Omega => Gsum P q.2 (τ q) (fun k => ENNReal.ofReal (Rm P (q.2 k).2))) := by
  unfold Gsum
  refine Measurable.ennreal_tsum (fun k => ?_)
  refine Measurable.ite (measurableSet_le (ENNReal.measurable_ofReal.comp
    ((measurable_sT P (k + 1)).comp measurable_snd)) hτ) ?_ measurable_const
  exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((measurable_sT P (k + 1)).comp measurable_snd).const_mul P.r).neg)).mul
    (ENNReal.measurable_ofReal.comp ((measurable_of_countable (fun b : Bool => Rm P b)).comp
      (((measurable_pi_apply k).comp measurable_snd).snd)))

lemma rec_shift_mods (P : Params) (γ : Contract) (hγ : TreeOK P γ) (m : Bool) :
    ∃ R C D : ℝ → ℝ≥0∞, Measurable R ∧ Measurable C ∧ Measurable D ∧
      ∀ t, 0 < t → ENNReal.ofReal t ≤ γ.stop [] →
        ERev P (shiftC γ (t, m)) = R t ∧ ECost P (shiftC γ (t, m)) = C t ∧
        EPay P (shiftC γ (t, m)) = D t := by
  by_cases hex : ∃ t0, 0 < t0 ∧ ENNReal.ofReal t0 ≤ γ.stop []
  swap
  · exact ⟨0, 0, 0, measurable_const, measurable_const, measurable_const,
      fun t ht htθ => absurd ⟨t, ht, htθ⟩ hex⟩
  obtain ⟨t0, ht0, ht0θ⟩ := hex
  obtain ⟨-, ⟨τ', hτm, hτ'⟩, ⟨L', hLm, hL'⟩⟩ := id hγ
  set S := {t : ℝ | 0 < t ∧ ENNReal.ofReal t ≤ γ.stop []} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le ENNReal.measurable_ofReal measurable_const)
  classical
  set φ : ℝ → ℝ := fun t => if t ∈ S then t else t0 with hφ
  have hφm : Measurable φ := Measurable.ite hSm measurable_id measurable_const
  have hφS : ∀ t, 0 < φ t ∧ ENNReal.ofReal (φ t) ≤ γ.stop [] := by
    intro t
    by_cases h : t ∈ S
    · simp only [hφ, if_pos h]; exact h
    · simp only [hφ, if_neg h]; exact ⟨ht0, ht0θ⟩
  have hφeq : ∀ t ∈ S, φ t = t := fun t h => by simp only [hφ, if_pos h]
  set g : ℝ → ℝ := fun s => γ.pay [] (max s 0) with hgdef
  have hmon := rec_pay_nil_monoOn P γ hγ
  have hgm : Monotone g := fun a b hab =>
    hmon (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hcf : Measurable (Function.leftLim g) := hgm.leftLim.measurable
  have hcfeq : ∀ t, 0 < t → Function.leftLim (γ.pay []) t = Function.leftLim g t := by
    intro t ht
    exact leftLim_eq_of_eqOn g (γ.pay []) t 0 ht
      (fun s hs _ => by simp only [hgdef, max_eq_left hs.le]) hgm
  have hωc : Measurable (fun q : ℝ × Omega => consΩ (P.mu * φ q.1, m) q.2) :=
    measurable_consΩ.comp (((measurable_const.mul (hφm.comp measurable_fst)).prodMk
      measurable_const).prodMk measurable_snd)
  set τF : ℝ × Omega → ℝ≥0∞ := fun q =>
    τ' (consΩ (P.mu * φ q.1, m) q.2) - ENNReal.ofReal (φ q.1) with hτF
  have hτFm : Measurable τF :=
    (hτm.comp hωc).sub (ENNReal.measurable_ofReal.comp (hφm.comp measurable_fst))
  set LF : ℝ × Omega × ℝ → ℝ := fun q => if q.2.2 < 0 then 0 else
    L' (consΩ (P.mu * φ q.1, m) q.2.1, φ q.1 + q.2.2) - Function.leftLim g (φ q.1) with hLF
  have hLFm : Measurable LF := by
    refine Measurable.ite (measurableSet_lt measurable_snd.snd measurable_const) measurable_const
      ((hLm.comp ((hωc.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
        ((hφm.comp measurable_fst).add measurable_snd.snd))).sub (hcf.comp (hφm.comp measurable_fst)))
  have hfacts : ∀ t ω, IsGood P ω → Monotone (payPath P (shiftC γ (φ t, m)) sbar ω) ∧
      termTime P (shiftC γ (φ t, m)) sbar ω = τF (t, ω) ∧
      ∀ s, payPath P (shiftC γ (φ t, m)) sbar ω s = LF (t, ω, s) := by
    intro t ω hω
    obtain ⟨h1, h2, h3⟩ := rec_shift_facts P γ hγ τ' hτ' L' hL' (φ t) (hφS t).1 (hφS t).2 m ω hω
    refine ⟨h1, h2, fun s => ?_⟩
    rw [h3 s, hcfeq _ (hφS t).1]
  have hRm := rec_measurable_Gsum2 P τF hτFm
  have hCm : Measurable (fun q : ℝ × Omega => costF P (τF q)) := (measurable_costF P).comp hτFm
  obtain ⟨D, hDm, hDeq⟩ := disc_measurable_family P (fun t => shiftC γ (φ t, m)) τF hτFm LF
    hLFm hfacts
  refine ⟨fun t => ∫⁻ ω, Gsum P ω (τF (t, ω)) (fun k => ENNReal.ofReal (Rm P (ω k).2)) ∂(law P),
    fun t => ∫⁻ ω, costF P (τF (t, ω)) ∂(law P), fun t => ∫⁻ ω, D (t, ω) ∂(law P),
    hRm.lintegral_prod_right', hCm.lintegral_prod_right', hDm.lintegral_prod_right', ?_⟩
  intro t ht htθ
  have hφt : φ t = t := hφeq t ⟨ht, htθ⟩
  refine ⟨?_, ?_, ?_⟩
  · apply lintegral_congr_ae
    filter_upwards [ae_good P] with ω hω
    have := (hfacts t ω hω).2.1
    rw [hφt] at this
    rw [revenue_sbar, this]
  · apply lintegral_congr_ae
    filter_upwards [ae_good P] with ω hω
    have := (hfacts t ω hω).2.1
    rw [hφt] at this
    rw [effortCost_eq, this]
  · apply lintegral_congr_ae
    filter_upwards [ae_good P] with ω hω
    have := hDeq t ω hω
    rw [hφt] at this
    exact this

lemma rec_ae_stage_pos (θ : ℝ≥0∞) :
    ∀ᵐ t ∂(volume.restrict (stageSet θ)), 0 < t ∧ ENNReal.ofReal t ≤ θ := by
  have h0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by
    have : (volume : Measure ℝ) {0} = 0 := measure_singleton 0
    rw [ae_iff]; simp [this]
  have h1 := ae_restrict_of_ae (s := stageSet θ) h0
  have h2 : ∀ᵐ t ∂(volume.restrict (stageSet θ)), t ∈ stageSet θ :=
    ae_restrict_mem (measurableSet_stageSet θ)
  filter_upwards [h1, h2] with t ht1 ht2
  exact ⟨lt_of_le_of_ne ht2.1 (Ne.symm ht1), ht2.2.le⟩

theorem aemeas_shift (P : Params) (γ : Contract) (hγ : TreeOK P γ) (m : Bool) :
    AEMeasurable (fun t => ERev P (shiftC γ (t, m))) (volume.restrict (stageSet (γ.stop []))) ∧
    AEMeasurable (fun t => ECost P (shiftC γ (t, m))) (volume.restrict (stageSet (γ.stop []))) ∧
    AEMeasurable (fun t => EPay P (shiftC γ (t, m))) (volume.restrict (stageSet (γ.stop []))) := by
  obtain ⟨R, C, D, hR, hC, hD, heq⟩ := rec_shift_mods P γ hγ m
  have hae := rec_ae_stage_pos (γ.stop [])
  refine ⟨hR.aemeasurable.congr ?_, hC.aemeasurable.congr ?_, hD.aemeasurable.congr ?_⟩
  · filter_upwards [hae] with t ht using (heq t ht.1 ht.2).1.symm
  · filter_upwards [hae] with t ht using (heq t ht.1 ht.2).2.1.symm
  · filter_upwards [hae] with t ht using (heq t ht.1 ht.2).2.2.symm

/-! ### Bound on expected revenue -/

theorem ERev_le (P : Params) (γ : Contract) :
    ERev P γ ≤ ENNReal.ofReal ((P.Ru + P.Ro) * (P.mu / P.r)) := by
  have hmu := P.mu_pos
  have hr := P.r_pos
  have hRR : 0 ≤ P.Ru + P.Ro := by have := P.Ru_pos; have := P.Ro_nonneg; linarith
  have hq := qdisc_lt_one P
  have hq0 : 0 < 1 - P.mu / (P.mu + P.r) := by linarith
  unfold ERev
  calc ∫⁻ ω, revenue P γ sbar ω ∂(law P)
      ≤ ∫⁻ ω, ENNReal.ofReal (P.Ru + P.Ro) * Zsum P ω ∂(law P) := by
        refine lintegral_mono (fun ω => ?_)
        rw [revenue_sbar]
        refine Gsum_le P ω _ _ _ (fun k => ENNReal.ofReal_le_ofReal ?_)
        unfold Rm; have := P.Ru_pos; have := P.Ro_nonneg
        split_ifs <;> linarith
    _ = ENNReal.ofReal (P.Ru + P.Ro) * (ENNReal.ofReal (P.mu / (P.mu + P.r)) *
          (1 - ENNReal.ofReal (P.mu / (P.mu + P.r)))⁻¹) := by
        rw [lintegral_const_mul _ (measurable_Zsum P), lintegral_Zsum]
    _ = _ := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
          ← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hRR]
        congr 1
        have h1 : 1 - P.mu / (P.mu + P.r) = P.r / (P.mu + P.r) := by field_simp; ring
        rw [h1]
        field_simp


/-! ### First-step decomposition and change of variables -/

lemma rec_ae_step_pos (P : Params) : ∀ᵐ y ∂(stepLaw P), 0 < y.1 := by
  rw [ae_iff]; simpa only [not_lt] using stepLaw_nonpos P

lemma rec_first_step (P : Params) (f g : Omega → ℝ≥0∞) (hg : Measurable g)
    (hfg : ∀ ω, IsGood P ω → f ω = g ω) :
    ∫⁻ ω, f ω ∂(law P) = ∫⁻ y, ∫⁻ ω, f (consΩ y ω) ∂(law P) ∂(stepLaw P) := by
  have h1 : ∫⁻ ω, f ω ∂(law P) = ∫⁻ ω, g ω ∂(law P) :=
    lintegral_congr_ae (by filter_upwards [ae_good P] with ω hω using hfg ω hω)
  rw [h1, lintegral_law_cons P hg]
  apply lintegral_congr_ae
  filter_upwards [rec_ae_step_pos P] with y hy
  apply lintegral_congr_ae
  filter_upwards [ae_good P] with ω hω
  exact (hfg _ (isGood_cons P y ω hy hω)).symm

lemma rec_step_time (P : Params) (F : ℝ × Bool → ℝ≥0∞) (Ψ Ψ' : ℝ → Bool → ℝ≥0∞)
    (hΨ' : ∀ m, Measurable (fun t => Ψ' t m)) (heq : ∀ t, 0 < t → ∀ m, Ψ t m = Ψ' t m)
    (hF : ∀ y : ℝ × Bool, 0 < y.1 → F y = Ψ (dT P y) y.2) :
    ∫⁻ y, F y ∂(stepLaw P) = ∫⁻ t in Ioi 0, ENNReal.ofReal (P.mu * Real.exp (-(P.mu * t))) *
      (ENNReal.ofReal P.p * Ψ t true + ENNReal.ofReal (1 - P.p) * Ψ t false) := by
  have hmu := P.mu_pos
  have hjm : Measurable (fun q : ℝ × Bool => Ψ' q.1 q.2) :=
    measurable_from_prod_countable_left hΨ'
  have h1 : ∫⁻ y, F y ∂(stepLaw P) = ∫⁻ y, Ψ' (dT P y) y.2 ∂(stepLaw P) := by
    apply lintegral_congr_ae
    filter_upwards [rec_ae_step_pos P] with y hy
    rw [hF y hy, heq _ (dT_pos P y hy)]
  have hm2 : Measurable (fun y : ℝ × Bool => Ψ' (dT P y) y.2) :=
    hjm.comp ((measurable_dT P).prodMk measurable_snd)
  rw [h1, lintegral_stepLaw P _ hm2]
  set H : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-(P.mu * t))) *
    (ENNReal.ofReal P.p * Ψ' t true + ENNReal.ofReal (1 - P.p) * Ψ' t false) with hH
  have hHm : Measurable H :=
    (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable fun t : ℝ =>
      Real.exp (-(P.mu * t)))).mul ((measurable_const.mul (hΨ' true)).add
        (measurable_const.mul (hΨ' false)))
  have h2 : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x)) *
      (ENNReal.ofReal P.p * Ψ' (dT P (x, true)) true +
        ENNReal.ofReal (1 - P.p) * Ψ' (dT P (x, false)) false) = H (P.mu⁻¹ * x) := by
    intro x hx
    simp only [hH]
    rw [dT_pos_eq P x true hx, dT_pos_eq P x false hx, div_eq_inv_mul,
      mul_inv_cancel_left₀ hmu.ne']
  dsimp only
  rw [setLIntegral_congr_fun measurableSet_Ioi h2]
  have h3 : ∫⁻ x in Ioi 0, H (P.mu⁻¹ * x) = ENNReal.ofReal P.mu * ∫⁻ t in Ioi 0, H t := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    have h4 : (Ioi (0 : ℝ)).indicator (fun x => H (P.mu⁻¹ * x)) =
        fun x => (Ioi (0 : ℝ)).indicator H (P.mu⁻¹ * x) := by
      funext x
      by_cases hx : 0 < x
      · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx),
          indicator_of_mem (show P.mu⁻¹ * x ∈ Ioi (0 : ℝ) from mul_pos (inv_pos.mpr hmu) hx)]
      · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
          indicator_of_notMem (show P.mu⁻¹ * x ∉ Ioi (0 : ℝ) from fun h => absurd (mem_Ioi.mp h)
            (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hmu).le (not_lt.mp hx))))]
    have hmap := lintegral_map (μ := volume) (hHm.indicator (measurableSet_Ioi (a := (0 : ℝ))))
      (measurable_const_mul P.mu⁻¹)
    rw [Real.map_volume_mul_left (inv_ne_zero hmu.ne'), lintegral_smul_measure, inv_inv,
      abs_of_pos hmu] at hmap
    rw [h4]
    exact hmap.symm
  rw [h3, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [hH, heq t ht]
  rw [ENNReal.ofReal_mul hmu.le]
  ring

lemma rec_Ioi_guard (θ : ℝ≥0∞) (T : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi 0, (if ENNReal.ofReal t ≤ θ then T t else 0) = ∫⁻ t in stageSet θ, T t := by
  have hA : MeasurableSet {t : ℝ | ENNReal.ofReal t ≤ θ} :=
    measurableSet_le ENNReal.measurable_ofReal measurable_const
  have h1 : (fun t => if ENNReal.ofReal t ≤ θ then T t else 0) =
      {t : ℝ | ENNReal.ofReal t ≤ θ}.indicator T := by
    funext t
    by_cases h : ENNReal.ofReal t ≤ θ
    · rw [if_pos h, indicator_of_mem (show t ∈ {t : ℝ | ENNReal.ofReal t ≤ θ} from h)]
    · rw [if_neg h, indicator_of_notMem (show t ∉ {t : ℝ | ENNReal.ofReal t ≤ θ} from h)]
  rw [h1, lintegral_indicator hA, Measure.restrict_restrict hA]
  apply setLIntegral_congr
  rw [ae_eq_set]
  constructor
  · apply measure_mono_null _ (measure_singleton θ.toReal)
    rintro t ⟨⟨h1, h2⟩, h3⟩
    have h1' : ENNReal.ofReal t ≤ θ := h1
    have h2' : (0 : ℝ) < t := h2
    have h3' : ¬ (0 ≤ t ∧ ENNReal.ofReal t < θ) := h3
    have heq : ENNReal.ofReal t = θ := le_antisymm h1' (not_lt.mp (fun h => h3' ⟨h2'.le, h⟩))
    show t = θ.toReal
    rw [← heq, ENNReal.toReal_ofReal h2'.le]
  · apply measure_mono_null _ (measure_singleton (0 : ℝ))
    rintro t ⟨⟨h1, h2⟩, h3⟩
    have h1' : (0 : ℝ) ≤ t := h1
    have h2' : ENNReal.ofReal t < θ := h2
    have h3' : ¬ (ENNReal.ofReal t ≤ θ ∧ 0 < t) := h3
    show t = 0
    exact le_antisymm (not_lt.mp (fun h => h3' ⟨h2'.le, h⟩)) h1'

lemma rec_costF_ofReal (P : Params) (d : ℝ) (hd : 0 ≤ d) :
    costF P (ENNReal.ofReal d) = ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * d)))) := by
  unfold costF; rw [if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hd]

lemma rec_cost_stage (P : Params) (θ : ℝ≥0∞) :
    ∫⁻ y, (if θ < ENNReal.ofReal (dT P y) then costF P θ else costF P (ENNReal.ofReal (dT P y)))
      ∂(stepLaw P) =
      ∫⁻ t in stageSet θ, ENNReal.ofReal (Real.exp (-((P.r + P.mu) * t))) * ENNReal.ofReal P.c := by
  have hmu := P.mu_pos
  have hr := P.r_pos
  have hc := P.c_pos
  have hrm : 0 < P.r + P.mu := by linarith
  have hpt : ∀ t, ENNReal.ofReal (Real.exp (-((P.r + P.mu) * t))) * ENNReal.ofReal P.c =
      ENNReal.ofReal (Real.exp (-((P.r + P.mu) * t)) * P.c) :=
    fun t => (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  simp_rw [hpt]
  have hcont : Continuous (fun t : ℝ => Real.exp (-((P.r + P.mu) * t)) * P.c) := by fun_prop
  rcases eq_or_ne θ ⊤ with hθ | hθ
  · subst hθ
    have h1 : ∀ y : ℝ × Bool, (if (⊤ : ℝ≥0∞) < ENNReal.ofReal (dT P y) then costF P ⊤
        else costF P (ENNReal.ofReal (dT P y))) =
        ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * dT P y)))) := fun y => by
      rw [if_neg (not_top_lt), rec_costF_ofReal P _ (dT_nonneg P y)]
    simp_rw [h1]
    rw [stagecost_inf]
    have hS : stageSet ⊤ = Ici 0 := by ext t; simp [stageSet]
    rw [hS, ← setLIntegral_congr Ioi_ae_eq_Ici]
    have hI : IntegrableOn (fun t : ℝ => Real.exp (-((P.r + P.mu) * t)) * P.c) (Ioi 0) := by
      have h0 : IntegrableOn (fun t : ℝ => Real.exp (-(P.r + P.mu) * t) * P.c) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (a := -(P.r + P.mu)) (by linarith) 0).mul_const P.c
      refine h0.congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp only [neg_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun t => by positivity))]
    congr 1
    rw [integral_mul_const]
    have h3 := integral_exp_mul_Ioi (a := -(P.r + P.mu)) (by linarith) 0
    have h4 : ∫ t in Ioi (0:ℝ), Real.exp (-((P.r + P.mu) * t)) =
        ∫ t in Ioi (0:ℝ), Real.exp (-(P.r + P.mu) * t) := by
      congr 1; ext t; simp only [neg_mul]
    rw [h4, h3, mul_zero, Real.exp_zero]
    field_simp
    ring
  · set T := θ.toReal with hTdef
    have hT : 0 ≤ T := ENNReal.toReal_nonneg
    have hθT : θ = ENNReal.ofReal T := (ENNReal.ofReal_toReal hθ).symm
    have h1 : ∀ y : ℝ × Bool, (if θ < ENNReal.ofReal (dT P y) then costF P θ
        else costF P (ENNReal.ofReal (dT P y))) =
        (if ENNReal.ofReal T < ENNReal.ofReal (dT P y) then costF P (ENNReal.ofReal T)
        else ENNReal.ofReal (P.c / P.r * (1 - Real.exp (-(P.r * dT P y))))) := fun y => by
      rw [← hθT, rec_costF_ofReal P _ (dT_nonneg P y)]
    simp_rw [h1]
    rw [stagecost_fin P T hT]
    have hS : stageSet θ = Ico 0 T := by
      ext t
      simp only [stageSet, mem_ofPred_eq, mem_Ico]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨h0, ?_⟩
        rw [hθT] at h1
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).mp h1
      · rintro ⟨h0, h1⟩
        refine ⟨h0, ?_⟩
        rw [hθT]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0).mpr h1
    rw [hS, ← ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc.mono_set Ico_subset_Icc_self) (ae_of_all _ (fun t => by positivity))]
    congr 1
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_mul_const, integral_exp_neg_const_mul _ _ hrm,
      add_comm P.mu P.r]
    ring


/-! ### The first-event recursions -/

lemma rec_exp_split (P : Params) (t : ℝ) :
    ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) =
      ENNReal.ofReal (P.mu * Real.exp (-(P.mu * t))) * ENNReal.ofReal (Real.exp (-(P.r * t))) := by
  rw [← ENNReal.ofReal_mul (by have := P.mu_pos; positivity), mul_assoc, ← Real.exp_add]
  congr 3; ring

lemma rec_Rm_true (P : Params) : Rm P true = P.Ru := rfl
lemma rec_Rm_false (P : Params) : Rm P false = P.Ro := rfl

theorem ERev_rec (P : Params) (γ : Contract) (hγ : TreeOK P γ) :
    ERev P γ = ∫⁻ t in stageSet (γ.stop []),
      ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) *
        (ENNReal.ofReal P.p * (ENNReal.ofReal P.Ru + ERev P (shiftC γ (t, true))) +
          ENNReal.ofReal (1 - P.p) * (ENNReal.ofReal P.Ro + ERev P (shiftC γ (t, false)))) := by
  obtain ⟨-, ⟨τ', hτm, hτ'⟩, -⟩ := id hγ
  choose R C D hR hC hD heq using fun m => rec_shift_mods P γ hγ m
  have hg : Measurable (fun ω => Gsum P ω (τ' ω) (fun k => ENNReal.ofReal (Rm P (ω k).2))) :=
    measurable_Gsum P τ' hτm _ (fun k => ENNReal.measurable_ofReal.comp
      ((measurable_of_countable (fun b : Bool => Rm P b)).comp (measurable_pi_apply k).snd))
  have hE : ERev P γ = ∫⁻ ω, revenue P γ sbar ω ∂(law P) := rfl
  rw [hE, rec_first_step P _ _ hg (fun ω hω => by rw [revenue_sbar, hτ' ω hω])]
  set Ψ : ℝ → Bool → ℝ≥0∞ := fun t m => if ENNReal.ofReal t ≤ γ.stop [] then
    ENNReal.ofReal (Real.exp (-(P.r * t))) * (ENNReal.ofReal (Rm P m) + ERev P (shiftC γ (t, m)))
    else 0 with hΨ
  set Ψ' : ℝ → Bool → ℝ≥0∞ := fun t m => if ENNReal.ofReal t ≤ γ.stop [] then
    ENNReal.ofReal (Real.exp (-(P.r * t))) * (ENNReal.ofReal (Rm P m) + R m t) else 0 with hΨ'
  have hΨ'm : ∀ m, Measurable (fun t => Ψ' t m) := fun m =>
    Measurable.ite (measurableSet_le ENNReal.measurable_ofReal measurable_const)
      ((measurable_expneg' P.r).mul (measurable_const.add (hR m))) measurable_const
  have hΨeq : ∀ t, 0 < t → ∀ m, Ψ t m = Ψ' t m := by
    intro t ht m
    simp only [hΨ, hΨ']
    split_ifs with h
    · rw [(heq m t ht h).1]
    · rfl
  have hin : ∀ y : ℝ × Bool, 0 < y.1 →
      ∫⁻ ω, revenue P γ sbar (consΩ y ω) ∂(law P) = Ψ (dT P y) y.2 := by
    intro y hy
    refine (lintegral_congr_ae ((ae_good P).mono fun ω hω => revenue_cons_gen P γ y hy ω hω)).trans ?_
    simp only [hΨ]
    split_ifs with h
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
        lintegral_const, measure_univ, mul_one]
      rfl
    · simp
  rw [rec_step_time P _ Ψ Ψ' hΨ'm hΨeq hin, ← rec_Ioi_guard]
  refine lintegral_congr (fun t => ?_)
  simp only [hΨ]
  split_ifs with h
  · rw [rec_exp_split, rec_Rm_true, rec_Rm_false]; ring
  · simp

theorem ECost_rec (P : Params) (γ : Contract) (hγ : TreeOK P γ) :
    ECost P γ = ∫⁻ t in stageSet (γ.stop []),
      ENNReal.ofReal (Real.exp (-((P.r + P.mu) * t))) *
        (ENNReal.ofReal P.c + ENNReal.ofReal P.mu *
          (ENNReal.ofReal P.p * ECost P (shiftC γ (t, true)) +
            ENNReal.ofReal (1 - P.p) * ECost P (shiftC γ (t, false)))) := by
  obtain ⟨-, ⟨τ', hτm, hτ'⟩, -⟩ := id hγ
  choose R C D hR hC hD heq using fun m => rec_shift_mods P γ hγ m
  have hE : ECost P γ = ∫⁻ ω, effortCost P γ sbar ω ∂(law P) := rfl
  rw [hE, rec_first_step P _ (fun ω => costF P (τ' ω)) ((measurable_costF P).comp hτm)
    (fun ω hω => by rw [effortCost_eq, hτ' ω hω])]
  set Ψ : ℝ → Bool → ℝ≥0∞ := fun t m => if ENNReal.ofReal t ≤ γ.stop [] then
    ENNReal.ofReal (Real.exp (-(P.r * t))) * ECost P (shiftC γ (t, m)) else 0 with hΨ
  set Ψ' : ℝ → Bool → ℝ≥0∞ := fun t m => if ENNReal.ofReal t ≤ γ.stop [] then
    ENNReal.ofReal (Real.exp (-(P.r * t))) * C m t else 0 with hΨ'
  have hΨ'm : ∀ m, Measurable (fun t => Ψ' t m) := fun m =>
    Measurable.ite (measurableSet_le ENNReal.measurable_ofReal measurable_const)
      ((measurable_expneg' P.r).mul (hC m)) measurable_const
  have hΨeq : ∀ t, 0 < t → ∀ m, Ψ t m = Ψ' t m := by
    intro t ht m
    simp only [hΨ, hΨ']
    split_ifs with h
    · rw [(heq m t ht h).2.1]
    · rfl
  have hAm : Measurable (fun y : ℝ × Bool => if γ.stop [] < ENNReal.ofReal (dT P y) then
      costF P (γ.stop []) else costF P (ENNReal.ofReal (dT P y))) :=
    Measurable.ite (measurableSet_lt measurable_const
      (ENNReal.measurable_ofReal.comp (measurable_dT P))) measurable_const
      ((measurable_costF P).comp (ENNReal.measurable_ofReal.comp (measurable_dT P)))
  have h1 : ∫⁻ y, ∫⁻ ω, effortCost P γ sbar (consΩ y ω) ∂(law P) ∂(stepLaw P) =
      ∫⁻ y, (if γ.stop [] < ENNReal.ofReal (dT P y) then costF P (γ.stop [])
        else costF P (ENNReal.ofReal (dT P y))) ∂(stepLaw P) +
      ∫⁻ y, Ψ (dT P y) y.2 ∂(stepLaw P) := by
    rw [← lintegral_add_left hAm]
    apply lintegral_congr_ae
    filter_upwards [rec_ae_step_pos P] with y hy
    refine (lintegral_congr_ae ((ae_good P).mono fun ω hω => cost_cons_gen P γ y ω hω)).trans ?_
    simp only [hΨ]
    by_cases h : γ.stop [] < ENNReal.ofReal (dT P y)
    · simp only [if_pos h, if_neg (not_le.mpr h)]
      rw [lintegral_const, measure_univ, mul_one, add_zero]
    · simp only [if_neg h, if_pos (not_lt.mp h)]
      rw [lintegral_add_left measurable_const,
        lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
  have hst := rec_step_time P (fun y => Ψ (dT P y) y.2) Ψ Ψ' hΨ'm hΨeq (fun y _ => rfl)
  beta_reduce at hst
  rw [h1, rec_cost_stage, hst]
  have h2 : ∫⁻ t in stageSet (γ.stop []), ENNReal.ofReal (Real.exp (-((P.r + P.mu) * t))) *
        (ENNReal.ofReal P.c + ENNReal.ofReal P.mu *
          (ENNReal.ofReal P.p * ECost P (shiftC γ (t, true)) +
            ENNReal.ofReal (1 - P.p) * ECost P (shiftC γ (t, false)))) =
      (∫⁻ t in stageSet (γ.stop []), ENNReal.ofReal (Real.exp (-((P.r + P.mu) * t))) *
        ENNReal.ofReal P.c) +
      ∫⁻ t in stageSet (γ.stop []), ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) *
          (ENNReal.ofReal P.p * ECost P (shiftC γ (t, true)) +
            ENNReal.ofReal (1 - P.p) * ECost P (shiftC γ (t, false))) := by
    have hm0 : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-((P.r + P.mu) * t))) *
        ENNReal.ofReal P.c) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable
        fun t : ℝ => Real.exp (-((P.r + P.mu) * t)))).mul_const _
    rw [← lintegral_add_left hm0]
    refine lintegral_congr (fun t => ?_)
    rw [ENNReal.ofReal_mul P.mu_pos.le]
    ring
  rw [h2]
  congr 1
  rw [← rec_Ioi_guard]
  refine lintegral_congr (fun t => ?_)
  simp only [hΨ]
  split_ifs with h
  · rw [rec_exp_split]; ring
  · simp

theorem EPay_rec_ge (P : Params) (γ : Contract) (hγ : TreeOK P γ) :
    ∫⁻ t in stageSet (γ.stop []),
      ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) *
        (ENNReal.ofReal P.p * EPay P (shiftC γ (t, true)) +
          ENNReal.ofReal (1 - P.p) * EPay P (shiftC γ (t, false))) ≤ EPay P γ := by
  obtain ⟨hmono, -, -⟩ := id hγ
  choose R C D hR hC hD heq using fun m => rec_shift_mods P γ hγ m
  obtain ⟨D0, hD0m, hD0⟩ := disc_ae_eq_of_treeOK P γ hγ
  have hE : EPay P γ = ∫⁻ ω, discPayment P γ sbar ω ∂(law P) := rfl
  rw [hE, rec_first_step P _ D0 hD0m hD0]
  set Ψ : ℝ → Bool → ℝ≥0∞ := fun t m => if ENNReal.ofReal t ≤ γ.stop [] then
    ENNReal.ofReal (Real.exp (-(P.r * t))) * EPay P (shiftC γ (t, m)) else 0 with hΨ
  set Ψ' : ℝ → Bool → ℝ≥0∞ := fun t m => if ENNReal.ofReal t ≤ γ.stop [] then
    ENNReal.ofReal (Real.exp (-(P.r * t))) * D m t else 0 with hΨ'
  have hΨ'm : ∀ m, Measurable (fun t => Ψ' t m) := fun m =>
    Measurable.ite (measurableSet_le ENNReal.measurable_ofReal measurable_const)
      ((measurable_expneg' P.r).mul (hD m)) measurable_const
  have hΨeq : ∀ t, 0 < t → ∀ m, Ψ t m = Ψ' t m := by
    intro t ht m
    simp only [hΨ, hΨ']
    split_ifs with h
    · rw [(heq m t ht h).2.2]
    · rfl
  have hst := rec_step_time P (fun y => Ψ (dT P y) y.2) Ψ Ψ' hΨ'm hΨeq (fun y _ => rfl)
  beta_reduce at hst
  have h1 : ∫⁻ t in stageSet (γ.stop []),
      ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) *
        (ENNReal.ofReal P.p * EPay P (shiftC γ (t, true)) +
          ENNReal.ofReal (1 - P.p) * EPay P (shiftC γ (t, false))) =
      ∫⁻ y, Ψ (dT P y) y.2 ∂(stepLaw P) := by
    rw [hst, ← rec_Ioi_guard]
    refine lintegral_congr (fun t => ?_)
    simp only [hΨ]
    split_ifs with h
    · rw [rec_exp_split]; ring
    · simp
  rw [h1]
  apply lintegral_mono_ae
  filter_upwards [rec_ae_step_pos P] with y hy
  have hle : ∀ᵐ ω ∂(law P), (if ENNReal.ofReal (dT P y) ≤ γ.stop [] then
      ENNReal.ofReal (Real.exp (-(P.r * dT P y))) *
        discPayment P (shiftC γ (dT P y, y.2)) sbar ω else 0) ≤
      discPayment P γ sbar (consΩ y ω) := by
    filter_upwards [ae_good P] with ω hω
    rw [disc_cons_gen P γ y hy ω hω (hmono _ (isGood_cons P y ω hy hω))]
    exact le_add_self
  refine le_trans ?_ (lintegral_mono_ae hle)
  simp only [hΨ]
  split_ifs with h
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  · simp

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/P2Defs2.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set
open scoped ENNReal

/-- Post-event promised utility (expected discounted payments of the continuation contract). -/
noncomputable def Jv (P : Params) (γ : Contract) (m : Bool) (t : ℝ) : ℝ :=
  (EPay P (shiftC γ (t, m))).toReal

/-- Local incentive constraints in the first stage, relative to the no-payment promise. -/
def LocIC0 (P : Params) (γ : Contract) : Prop :=
  ∀ᵐ t ∂volume, t ∈ stageSet (γ.stop []) →
    P.Ru + Wnp P (γ.stop []) (Jv P γ true) (Jv P γ false) t ≤ Jv P γ true t ∧
    P.beta + Wnp P (γ.stop []) (Jv P γ true) (Jv P γ false) t ≤
      P.p * Jv P γ true t + (1 - P.p) * Jv P γ false t

/-- The first `n` events (relative inter-arrival times and marks) of `ω` under `sbar`. -/
noncomputable def evList (P : Params) (ω : Omega) (n : ℕ) : List (ℝ × Bool) :=
  (List.range n).map (fun k => (dT P (ω k), (ω k).2))

/-- Iterated continuation contract. -/
noncomputable def shiftL (γ : Contract) (l : List (ℝ × Bool)) : Contract := l.foldl shiftC γ

/-- The `n`-th stage is reached under `sbar`: each of the first `n` events occurs strictly before
the no-event termination time of the then-current continuation contract. -/
def alive (P : Params) : ℕ → Contract → Omega → Prop
  | 0, _, _ => True
  | n + 1, γ, ω => ENNReal.ofReal (dT P (ω 0)) < γ.stop [] ∧
      alive P n (shiftC γ (dT P (ω 0), (ω 0).2)) (fun k => ω (k + 1))

/-- Local incentive constraints at every reached stage, almost surely along `sbar`. -/
def LocICall (P : Params) (γ : Contract) : Prop :=
  ∀ n : ℕ, ∀ᵐ ω ∂(law P), alive P n γ ω → LocIC0 P (shiftL γ (evList P ω n))

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/P2Verif.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal Pointwise

/-! ### Verification under local incentive constraints -/

lemma evList_cons (P : Params) (y : ℝ × Bool) (ω : Omega) (n : ℕ) :
    evList P (consΩ y ω) (n + 1) = (dT P y, y.2) :: evList P ω n := by
  simp only [evList, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

lemma shiftL_cons (γ : Contract) (e : ℝ × Bool) (l : List (ℝ × Bool)) :
    shiftL γ (e :: l) = shiftL (shiftC γ e) l := rfl

lemma ECost_le (P : Params) (γ : Contract) : ECost P γ ≤ ENNReal.ofReal (P.c / P.r) := by
  unfold ECost
  calc ∫⁻ ω, effortCost P γ sbar ω ∂(law P) ≤ ∫⁻ _ω, ENNReal.ofReal (P.c / P.r) ∂(law P) :=
        lintegral_mono fun ω => by rw [effortCost_eq]; exact costF_le P _
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- Transfer of almost-sure statements from the first clock/mark to Lebesgue-a.e. times, for
both marks. -/
lemma ae_time_of_ae_step (P : Params) (Q : ℝ → Bool → Prop)
    (h : ∀ᵐ y ∂(stepLaw P), Q (dT P y) y.2) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ m : Bool, Q t m := by
  have hmu := P.mu_pos
  have h1 : ∀ᵐ ε ∂(expMeasure 1), ∀ᵐ b ∂(markLaw P), Q (dT P (ε, b)) b := by
    unfold stepLaw at h; exact Measure.ae_ae_of_ae_prod h
  have hmark : ∀ (R : Bool → Prop), (∀ᵐ b ∂(markLaw P), R b) → ∀ m, R m := by
    intro R hR m
    by_contra hm
    rw [ae_iff] at hR
    have hsub : ({m} : Set Bool) ⊆ {b | ¬ R b} := by
      intro b hb; rw [Set.mem_singleton_iff.mp hb]; exact hm
    have h0 := measure_mono_null hsub hR
    have hpos : markLaw P {m} ≠ 0 := by
      rw [← lintegral_indicator_one (measurableSet_singleton m), lintegral_markLaw]
      have hp := P.p_pos
      have hp1 := P.p_lt_one
      cases m
      · simp [Set.indicator, hp1]
      · simp [Set.indicator, hp]
    exact hpos h0
  have h2 : ∀ᵐ ε ∂(expMeasure 1), ∀ m, Q (max ε 0 / P.mu) m := by
    filter_upwards [h1] with ε hε
    exact hmark (fun m => Q (max ε 0 / P.mu) m) hε
  set E := {ε : ℝ | ¬ ∀ m, Q (max ε 0 / P.mu) m} with hEdef
  have hE : expMeasure 1 E = 0 := by rw [ae_iff] at h2; exact h2
  set TE := toMeasurable (expMeasure 1) E with hTEdef
  have hTE : expMeasure 1 TE = 0 := by rw [hTEdef, measure_toMeasurable]; exact hE
  have hTEm : MeasurableSet TE := measurableSet_toMeasurable _ _
  have hind : Measurable (TE.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hTEm
  have hint : ∫⁻ x in Ioi 0, ENNReal.ofReal (Real.exp (-x)) * TE.indicator 1 x = 0 := by
    rw [← lintegral_expOne _ hind, lintegral_indicator_one hTEm]; exact hTE
  have hvol : volume (TE ∩ Ioi 0) = 0 := by
    have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x)) * TE.indicator 1 x) :=
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp measurable_neg)).mul hind
    rw [lintegral_eq_zero_iff hmeas] at hint
    have h3 : TE.indicator (1 : ℝ → ℝ≥0∞) =ᵐ[volume.restrict (Ioi 0)] 0 := by
      filter_upwards [hint] with x hx
      simp only [Pi.zero_apply, mul_eq_zero, ENNReal.ofReal_eq_zero] at hx
      rcases hx with hx | hx
      · exact absurd hx (not_le.mpr (Real.exp_pos _))
      · simpa using hx
    have h4 : ∫⁻ x in Ioi 0, TE.indicator 1 x = 0 := by
      rw [lintegral_congr_ae h3]; simp
    rw [lintegral_indicator_one hTEm, Measure.restrict_apply hTEm] at h4
    exact h4
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi]
  have hsub : {t : ℝ | ¬ ∀ m, Q t m} ∩ Ioi 0 ⊆ P.mu⁻¹ • (TE ∩ Ioi 0) := by
    rintro t ⟨ht, ht0⟩
    rw [Set.mem_smul_set]
    have ht0' : (0 : ℝ) < t := ht0
    refine ⟨P.mu * t, ⟨subset_toMeasurable _ _ ?_, ?_⟩, ?_⟩
    · show ¬ ∀ m, Q (max (P.mu * t) 0 / P.mu) m
      rwa [max_eq_left (by positivity), mul_div_cancel_left₀ _ hmu.ne']
    · show (0 : ℝ) < P.mu * t
      positivity
    · rw [smul_eq_mul]; field_simp
  apply measure_mono_null hsub
  rw [Measure.addHaar_smul, hvol, mul_zero]

lemma ae_step_of_ae_law (P : Params) (R : (ℝ × Bool) → Omega → Prop)
    (h : ∀ᵐ ω ∂(law P), R (ω 0) (fun k => ω (k + 1))) :
    ∀ᵐ y ∂(stepLaw P), ∀ᵐ ω ∂(law P), R y ω := by
  have hm : AEMeasurable (fun q : (ℝ × Bool) × Omega => consΩ q.1 q.2)
      ((stepLaw P).prod (law P)) := (measurable_consΩ).aemeasurable
  rw [← law_map_cons P] at h
  have h2 := ae_of_ae_map hm h
  exact Measure.ae_ae_of_ae_prod h2

lemma locICall_shift (P : Params) (γ : Contract) (h : LocICall P γ) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ m : Bool,
      ENNReal.ofReal t < γ.stop [] → LocICall P (shiftC γ (t, m)) := by
  have hall : ∀ᵐ ω ∂(law P), ∀ n, alive P (n + 1) γ ω →
      LocIC0 P (shiftL γ (evList P ω (n + 1))) := by
    rw [ae_all_iff]; intro n; exact h (n + 1)
  have h2 := ae_step_of_ae_law P (fun y ω => ∀ n, ENNReal.ofReal (dT P y) < γ.stop [] →
      alive P n (shiftC γ (dT P y, y.2)) ω →
      LocIC0 P (shiftL (shiftC γ (dT P y, y.2)) (evList P ω n))) (by
      filter_upwards [hall] with ω hω n hlt hal
      have hc : ω = consΩ (ω 0) (fun k => ω (k + 1)) := by
        funext k; cases k <;> rfl
      have := hω n
      rw [hc, evList_cons, shiftL_cons] at this
      exact this ⟨hlt, hal⟩)
  have h3 : ∀ᵐ y ∂(stepLaw P), ENNReal.ofReal (dT P y) < γ.stop [] →
      LocICall P (shiftC γ (dT P y, y.2)) := by
    filter_upwards [h2] with y hy hlt n
    filter_upwards [hy] with ω hω hal using hω n hlt hal
  exact ae_time_of_ae_step P (fun t m => ENNReal.ofReal t < γ.stop [] →
    LocICall P (shiftC γ (t, m))) h3

end DoubleMoralHazard.Baseline

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal

def Cls (P : Params) (γ : Contract) : Prop := TreeOK P γ ∧ EPay P γ ≠ ⊤ ∧ LocICall P γ

lemma stageSet_subset (θ : ℝ≥0∞) : stageSet θ ⊆ Ici 0 := fun _ ht => ht.1

lemma restrict_stage_le (θ : ℝ≥0∞) :
    volume.restrict (stageSet θ) ≤ volume.restrict (Ioi (0 : ℝ)) := by
  apply Measure.restrict_mono_ae
  rw [ae_le_set]
  refine measure_mono_null ?_ (measure_singleton (0:ℝ))
  rintro t ⟨ht, ht'⟩
  simp only [Set.mem_Ioi, not_lt] at ht'
  exact le_antisymm ht' ht.1

lemma ae_stage_of_ae_Ioi (θ : ℝ≥0∞) {p : ℝ → Prop}
    (h : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), p t) :
    ∀ᵐ t ∂(volume.restrict (stageSet θ)), p t :=
  ae_mono (restrict_stage_le θ) h

lemma ae_stage_pos (θ : ℝ≥0∞) : ∀ᵐ t ∂(volume.restrict (stageSet θ)), 0 < t := by
  have h := ae_stage_of_ae_Ioi θ (p := fun t => 0 < t) (ae_restrict_mem measurableSet_Ioi)
  exact h

lemma cls_shift (P : Params) (γ : Contract) (hγ : Cls P γ) :
    ∀ᵐ t ∂(volume.restrict (stageSet (γ.stop []))), ∀ m : Bool, Cls P (shiftC γ (t, m)) := by
  obtain ⟨hT, hfin, hL⟩ := hγ
  have h0 := ae_stage_pos (γ.stop [])
  have hS : ∀ᵐ t ∂(volume.restrict (stageSet (γ.stop []))), t ∈ stageSet (γ.stop []) :=
    ae_restrict_mem (measurableSet_stageSet _)
  have h2 := ae_stage_of_ae_Ioi (γ.stop []) (locICall_shift P γ hL)
  have hmeas : AEMeasurable (fun t => ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) *
      (ENNReal.ofReal P.p * EPay P (shiftC γ (t, true)) +
        ENNReal.ofReal (1 - P.p) * EPay P (shiftC γ (t, false))))
      (volume.restrict (stageSet (γ.stop []))) := by
    have hu := (aemeas_shift P γ hT true).2.2
    have ho := (aemeas_shift P γ hT false).2.2
    refine (ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
      ((measurable_id.const_mul _).neg)).const_mul _)).aemeasurable.mul ?_
    exact (hu.const_mul _).add (ho.const_mul _)
  have h3 := ae_lt_top' hmeas (ne_top_of_le_ne_top hfin (EPay_rec_ge P γ hT))
  have hp := P.p_pos
  have hp1 := P.p_lt_one
  filter_upwards [h0, hS, h2, h3] with t ht0 htS ht2 ht3 m
  refine ⟨treeOK_shift P γ hT t ht0 htS.2.le m, ?_, ht2 m htS.2⟩
  have hc : ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact mul_pos P.mu_pos (Real.exp_pos _)
  have h4 := ENNReal.lt_top_of_mul_ne_top_right ht3.ne hc
  rw [ENNReal.add_lt_top] at h4
  cases m
  · exact (ENNReal.lt_top_of_mul_ne_top_right h4.2.ne
      (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith)).ne
  · exact (ENNReal.lt_top_of_mul_ne_top_right h4.1.ne
      (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith)).ne

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/P2Main.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal

lemma integrableOn_exp_stage (P : Params) (θ : ℝ≥0∞) :
    IntegrableOn (fun t : ℝ => Real.exp (-((P.r + P.mu) * t))) (stageSet θ) := by
  have h := integrableOn_exp_mul_Ioi (a := -(P.r + P.mu)) (by linarith [P.r_pos, P.mu_pos]) 0
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-((P.r + P.mu) * t))) (Ioi 0) := by
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [neg_mul]
  exact Integrable.mono_measure h2 (restrict_stage_le θ)

lemma lint_stage_le (P : Params) (θ : ℝ≥0∞) :
    ∫⁻ t in stageSet θ, ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) ≤
      ENNReal.ofReal (P.mu / (P.mu + P.r)) := by
  have ha : -(P.r + P.mu) < 0 := by linarith [P.r_pos, P.mu_pos]
  have hI : IntegrableOn (fun t : ℝ => P.mu * Real.exp (-((P.r + P.mu) * t))) (Ioi 0) := by
    have h0 : IntegrableOn (fun t : ℝ => P.mu * Real.exp (-(P.r + P.mu) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi ha 0).const_mul _
    refine h0.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [neg_mul]
  calc ∫⁻ t in stageSet θ, ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t)))
      ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) :=
        lintegral_mono' (restrict_stage_le θ) le_rfl
    _ = ENNReal.ofReal (∫ t in Ioi 0, P.mu * Real.exp (-((P.r + P.mu) * t))) := by
        rw [ofReal_integral_eq_lintegral_ofReal hI]
        exact ae_of_all _ (fun t => mul_nonneg P.mu_pos.le (Real.exp_pos _).le)
    _ = ENNReal.ofReal (P.mu / (P.mu + P.r)) := by
        congr 1
        rw [integral_const_mul]
        have h3 := integral_exp_mul_Ioi ha 0
        have h4 : ∫ t in Ioi (0:ℝ), Real.exp (-((P.r + P.mu) * t)) =
            ∫ t in Ioi (0:ℝ), Real.exp (-(P.r + P.mu) * t) := by
          congr 1; ext t; simp only [neg_mul]
        rw [h4, h3, mul_zero, Real.exp_zero]
        field_simp
        ring

lemma measurable_comp_nonneg (F : ℝ → ℝ) (hdiff : DifferentiableOn ℝ F (Ici 0)) (J : ℝ → ℝ)
    (hJ : Measurable J) (hJ0 : ∀ t, 0 ≤ J t) : Measurable (fun t => F (J t)) := by
  have hc : Continuous (fun x : ℝ => F (max x 0)) :=
    hdiff.continuousOn.comp_continuous (continuous_id.max continuous_const)
      (fun x => le_max_right x 0)
  have : (fun t => F (J t)) = (fun x : ℝ => F (max x 0)) ∘ J := by
    ext t; simp [max_eq_left (hJ0 t)]
  rw [this]; exact hc.measurable.comp hJ

/-- The stage verification inequality in `ℝ≥0∞` form. -/
lemma stage_enn (P : Params) (F : ℝ → ℝ)
    (hPhi : ∀ w Hu Ho : ℝ, 0 ≤ w → P.Ru ≤ Hu → P.beta ≤ P.p * Hu + (1 - P.p) * Ho →
      0 ≤ w + Ho → Phi P F w Hu Ho ≤ 0)
    (hconc : ConcaveOn ℝ (Ici 0) F) (hdiff : DifferentiableOn ℝ F (Ici 0))
    (hder : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w) (hF0 : F 0 = 0)
    (M : ℝ) (hM : ∀ x : ℝ, 0 ≤ x → F x + x ≤ M) (hH0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ F x + x)
    (θ : ℝ≥0∞) (Ju Jo : ℝ → ℝ) (hJu : Measurable Ju) (hJo : Measurable Jo)
    (hJu0 : ∀ t, 0 ≤ Ju t) (hJo0 : ∀ t, 0 ≤ Jo t)
    (hint : IntegrableOn (fun v => Real.exp (-((P.r + P.mu) * v)) *
      (P.p * Ju v + (1 - P.p) * Jo v)) (stageSet θ))
    (hIC : ∀ᵐ t ∂volume, t ∈ stageSet θ →
      P.Ru + Wnp P θ Ju Jo t ≤ Ju t ∧
      P.beta + Wnp P θ Ju Jo t ≤ P.p * Ju t + (1 - P.p) * Jo t) :
    ∫⁻ t in stageSet θ, ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) *
        (ENNReal.ofReal P.p * (ENNReal.ofReal P.Ru + ENNReal.ofReal (F (Ju t) + Ju t)) +
          ENNReal.ofReal (1 - P.p) * (ENNReal.ofReal P.Ro + ENNReal.ofReal (F (Jo t) + Jo t)))
      ≤ (∫⁻ t in stageSet θ, ENNReal.ofReal (Real.exp (-((P.r + P.mu) * t))) * ENNReal.ofReal P.c)
        + ENNReal.ofReal (F (Wnp P θ Ju Jo 0) + Wnp P θ Ju Jo 0) := by
  have hp := P.p_pos
  have hp1 := P.p_lt_one
  have hmu := P.mu_pos
  have hRu := P.Ru_pos
  have hRo := P.Ro_nonneg
  set A : ℝ → ℝ := fun t => (P.mu * Real.exp (-((P.r + P.mu) * t))) *
    (P.p * (P.Ru + (F (Ju t) + Ju t)) + (1 - P.p) * (P.Ro + (F (Jo t) + Jo t))) with hAdef
  set C : ℝ → ℝ := fun t => Real.exp (-((P.r + P.mu) * t)) * P.c with hCdef
  have hHu : ∀ t, 0 ≤ F (Ju t) + Ju t := fun t => hH0 _ (hJu0 t)
  have hHo : ∀ t, 0 ≤ F (Jo t) + Jo t := fun t => hH0 _ (hJo0 t)
  have hA0 : ∀ t, 0 ≤ A t := fun t => by
    have := hHu t; have := hHo t
    apply mul_nonneg (mul_nonneg hmu.le (Real.exp_pos _).le)
    apply add_nonneg <;> apply mul_nonneg <;> linarith
  have hAm : Measurable A := by
    have h1 := measurable_comp_nonneg F hdiff Ju hJu hJu0
    have h2 := measurable_comp_nonneg F hdiff Jo hJo hJo0
    have he : Measurable (fun t : ℝ => Real.exp (-((P.r + P.mu) * t))) :=
      Real.measurable_exp.comp (measurable_id.const_mul _).neg
    exact (he.const_mul _).mul (((measurable_const.add (h1.add hJu)).const_mul _).add
      ((measurable_const.add (h2.add hJo)).const_mul _))
  have hE := integrableOn_exp_stage P θ
  have hAi : IntegrableOn A (stageSet θ) := by
    refine Integrable.mono' (hE.const_mul (P.mu * (P.p * (P.Ru + M) + (1 - P.p) * (P.Ro + M))))
      hAm.aestronglyMeasurable (ae_of_all _ (fun t => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hA0 t), hAdef]
    have h1 := hM _ (hJu0 t); have h2 := hM _ (hJo0 t)
    have he := (Real.exp_pos (-((P.r + P.mu) * t))).le
    have : P.p * (P.Ru + (F (Ju t) + Ju t)) + (1 - P.p) * (P.Ro + (F (Jo t) + Jo t)) ≤
        P.p * (P.Ru + M) + (1 - P.p) * (P.Ro + M) := by nlinarith
    calc P.mu * Real.exp (-((P.r + P.mu) * t)) *
          (P.p * (P.Ru + (F (Ju t) + Ju t)) + (1 - P.p) * (P.Ro + (F (Jo t) + Jo t)))
        ≤ P.mu * Real.exp (-((P.r + P.mu) * t)) * (P.p * (P.Ru + M) + (1 - P.p) * (P.Ro + M)) :=
          mul_le_mul_of_nonneg_left this (mul_nonneg hmu.le he)
      _ = _ := by ring
  have hCi : IntegrableOn C (stageSet θ) := hE.mul_const _
  have hsv := stage_verif P F hPhi hconc hdiff hder hF0 M hM θ Ju Jo hJu hJo hJu0 hJo0 hint hIC
  have hsv' : (∫ t in stageSet θ, A t) - ∫ t in stageSet θ, C t ≤
      F (Wnp P θ Ju Jo 0) + Wnp P θ Ju Jo 0 := by
    rw [← integral_sub hAi hCi]
    refine le_trans (le_of_eq ?_) hsv
    congr 1; ext t; simp only [hAdef, hCdef]; ring
  have hL : ∀ t, ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) *
        (ENNReal.ofReal P.p * (ENNReal.ofReal P.Ru + ENNReal.ofReal (F (Ju t) + Ju t)) +
          ENNReal.ofReal (1 - P.p) * (ENNReal.ofReal P.Ro + ENNReal.ofReal (F (Jo t) + Jo t)))
        = ENNReal.ofReal (A t) := by
    intro t
    simp only [hAdef]
    rw [ENNReal.ofReal_mul (mul_nonneg hmu.le (Real.exp_pos _).le),
      ENNReal.ofReal_add (mul_nonneg hp.le (by linarith [hHu t]))
        (mul_nonneg (by linarith) (by linarith [hHo t])),
      ENNReal.ofReal_mul hp.le, ENNReal.ofReal_mul (by linarith : (0:ℝ) ≤ 1 - P.p),
      ENNReal.ofReal_add hRu.le (hHu t), ENNReal.ofReal_add hRo (hHo t)]
  have hC' : ∀ t, ENNReal.ofReal (Real.exp (-((P.r + P.mu) * t))) * ENNReal.ofReal P.c =
      ENNReal.ofReal (C t) := fun t => by
    simp only [hCdef]; rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [hL, hC']
  calc ∫⁻ t in stageSet θ, ENNReal.ofReal (A t) = ENNReal.ofReal (∫ t in stageSet θ, A t) :=
        (ofReal_integral_eq_lintegral_ofReal hAi (ae_of_all _ hA0)).symm
    _ ≤ ENNReal.ofReal ((∫ t in stageSet θ, C t) + (F (Wnp P θ Ju Jo 0) + Wnp P θ Ju Jo 0)) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ENNReal.ofReal (∫ t in stageSet θ, C t) +
          ENNReal.ofReal (F (Wnp P θ Ju Jo 0) + Wnp P θ Ju Jo 0) := ENNReal.ofReal_add_le
    _ = _ := by
        congr 1
        exact ofReal_integral_eq_lintegral_ofReal hCi
          (ae_of_all _ (fun t => mul_nonneg (Real.exp_pos _).le P.c_pos.le))

/-- A measurable nonnegative modification of an a.e.-measurable nonnegative function. -/
lemma exists_mod (μ : Measure ℝ) (f : ℝ → ℝ) (hf : AEMeasurable f μ) (hf0 : ∀ t, 0 ≤ f t) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t, 0 ≤ g t) ∧ g =ᵐ[μ] f := by
  refine ⟨fun t => max (hf.mk f t) 0, hf.measurable_mk.max measurable_const,
    fun t => le_max_right _ _, ?_⟩
  filter_upwards [hf.ae_eq_mk] with t ht
  rw [← ht, max_eq_left (hf0 t)]

lemma Wnp_congr (P : Params) (θ : ℝ≥0∞) (Ju Jo Ju2 Jo2 : ℝ → ℝ)
    (hu : Ju =ᵐ[volume.restrict (stageSet θ)] Ju2) (ho : Jo =ᵐ[volume.restrict (stageSet θ)] Jo2)
    (t : ℝ) : Wnp P θ Ju Jo t = Wnp P θ Ju2 Jo2 t := by
  unfold Wnp
  apply integral_congr_ae
  have hu' := ae_restrict_of_ae_restrict_of_subset (inter_subset_left (t := Ici t)) hu
  have ho' := ae_restrict_of_ae_restrict_of_subset (inter_subset_left (t := Ici t)) ho
  filter_upwards [hu', ho'] with v h1 h2
  rw [h1, h2]

lemma ae_stage_iff (θ : ℝ≥0∞) {p : ℝ → Prop} :
    (∀ᵐ t ∂(volume.restrict (stageSet θ)), p t) ↔ ∀ᵐ t ∂volume, t ∈ stageSet θ → p t :=
  ae_restrict_iff' (measurableSet_stageSet θ)

lemma integrable_of_lintegral_ofReal (μ : Measure ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hf0 : ∀ t, 0 ≤ f t) (h : ∫⁻ t, ENNReal.ofReal (f t) ∂μ ≠ ⊤) : Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simp_rw [Real.enorm_eq_ofReal (hf0 _)]
  exact h.lt_top

lemma stage_pay_facts (P : Params) (γ : Contract) (hT : TreeOK P γ) (hfinγ : EPay P γ ≠ ⊤)
    (Ju Jo : ℝ → ℝ) (hJu : Measurable Ju) (hJo : Measurable Jo)
    (hJu0 : ∀ t, 0 ≤ Ju t) (hJo0 : ∀ t, 0 ≤ Jo t)
    (hu : Ju =ᵐ[volume.restrict (stageSet (γ.stop []))] Jv P γ true)
    (ho : Jo =ᵐ[volume.restrict (stageSet (γ.stop []))] Jv P γ false)
    (hfin : ∀ᵐ t ∂(volume.restrict (stageSet (γ.stop []))), ∀ m : Bool,
      EPay P (shiftC γ (t, m)) ≠ ⊤) :
    IntegrableOn (fun v => Real.exp (-((P.r + P.mu) * v)) * (P.p * Ju v + (1 - P.p) * Jo v))
      (stageSet (γ.stop [])) ∧
    Wnp P (γ.stop []) Ju Jo 0 ≤ (EPay P γ).toReal := by
  set S := stageSet (γ.stop []) with hS
  have hp := P.p_pos
  have hp1 := P.p_lt_one
  have hmu := P.mu_pos
  set g : ℝ → ℝ := fun v => P.mu * Real.exp (-((P.r + P.mu) * v)) *
    (P.p * Ju v + (1 - P.p) * Jo v) with hgdef
  have hg0 : ∀ v, 0 ≤ g v := fun v => by
    have := hJu0 v; have := hJo0 v
    apply mul_nonneg (mul_nonneg hmu.le (Real.exp_pos _).le)
    apply add_nonneg <;> apply mul_nonneg <;> linarith
  have hgm : Measurable g := by
    have he : Measurable (fun t : ℝ => Real.exp (-((P.r + P.mu) * t))) :=
      Real.measurable_exp.comp (measurable_id.const_mul _).neg
    exact (he.const_mul _).mul ((hJu.const_mul _).add (hJo.const_mul _))
  have hlin : ∫⁻ v in S, ENNReal.ofReal (g v) ≤ EPay P γ := by
    refine le_trans (le_of_eq ?_) (EPay_rec_ge P γ hT)
    apply lintegral_congr_ae
    filter_upwards [hu, ho, hfin] with t h1 h2 h3
    simp only [hgdef]
    rw [h1, h2]
    unfold Jv
    rw [ENNReal.ofReal_mul (mul_nonneg hmu.le (Real.exp_pos _).le),
      ENNReal.ofReal_add (mul_nonneg hp.le ENNReal.toReal_nonneg)
        (mul_nonneg (by linarith) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul hp.le, ENNReal.ofReal_mul (by linarith : (0:ℝ) ≤ 1 - P.p),
      ENNReal.ofReal_toReal (h3 true), ENNReal.ofReal_toReal (h3 false)]
  have hgi : IntegrableOn g S :=
    integrable_of_lintegral_ofReal _ g hgm hg0 (ne_top_of_le_ne_top hfinγ hlin)
  constructor
  · have h2 : IntegrableOn (fun v => P.mu⁻¹ * g v) S := hgi.const_mul P.mu⁻¹
    refine h2.congr_fun (fun v _ => ?_) (measurableSet_stageSet _)
    simp only [hgdef]
    field_simp
  · have hW : Wnp P (γ.stop []) Ju Jo 0 = ∫ v in S, g v := by
      unfold Wnp
      have hSI : S ∩ Ici 0 = S := inter_eq_left.mpr (fun t ht => ht.1)
      rw [← hS, hSI]
      congr 1; ext v; simp only [hgdef, sub_zero]; ring
    rw [hW, ← ENNReal.ofReal_le_iff_le_toReal hfinγ,
      ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)]
    exact hlin

section Verif
variable (P : Params) (F : ℝ → ℝ)
    (hPhi : ∀ w Hu Ho : ℝ, 0 ≤ w → P.Ru ≤ Hu → P.beta ≤ P.p * Hu + (1 - P.p) * Ho →
      0 ≤ w + Ho → Phi P F w Hu Ho ≤ 0)
    (hconc : ConcaveOn ℝ (Ici 0) F) (hdiff : DifferentiableOn ℝ F (Ici 0))
    (hder : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w) (hF0 : F 0 = 0)
    (M : ℝ) (hM : ∀ x : ℝ, 0 ≤ x → F x + x ≤ M) (hH0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ F x + x)
    (hHmono : MonotoneOn (fun x => F x + x) (Ici 0))

/-- Principal's value bound used in the contraction. -/
noncomputable def Hb (γ : Contract) : ℝ≥0∞ :=
  ECost P γ + ENNReal.ofReal (F (EPay P γ).toReal + (EPay P γ).toReal)

include hPhi hconc hdiff hder hF0 hM hH0 hHmono in
lemma verif_step (D : ℝ≥0∞)
    (hD : ∀ γ', Cls P γ' → ERev P γ' ≤ Hb P F γ' + D) (γ : Contract) (hγ : Cls P γ) :
    ERev P γ ≤ Hb P F γ + ENNReal.ofReal (P.mu / (P.mu + P.r)) * D := by
  have hp := P.p_pos
  have hp1 := P.p_lt_one
  have hmu := P.mu_pos
  obtain ⟨hT, hfinγ, hL⟩ := hγ
  set θ := γ.stop [] with hθ
  set S := stageSet θ with hS
  have hcls := cls_shift P γ ⟨hT, hfinγ, hL⟩
  have hmeasJ : ∀ m, AEMeasurable (Jv P γ m) (volume.restrict S) := fun m =>
    ((aemeas_shift P γ hT m).2.2).ennreal_toReal
  obtain ⟨Ju, hJu, hJu0, hu⟩ := exists_mod _ _ (hmeasJ true) (fun t => ENNReal.toReal_nonneg)
  obtain ⟨Jo, hJo, hJo0, ho⟩ := exists_mod _ _ (hmeasJ false) (fun t => ENNReal.toReal_nonneg)
  have hfin : ∀ᵐ t ∂(volume.restrict S), ∀ m : Bool, EPay P (shiftC γ (t, m)) ≠ ⊤ := by
    filter_upwards [hcls] with t ht m using (ht m).2.1
  obtain ⟨hint, hW0⟩ := stage_pay_facts P γ hT hfinγ Ju Jo hJu hJo hJu0 hJo0 hu ho hfin
  -- local IC for the modifications
  have hIC : ∀ᵐ t ∂volume, t ∈ S →
      P.Ru + Wnp P θ Ju Jo t ≤ Ju t ∧
      P.beta + Wnp P θ Ju Jo t ≤ P.p * Ju t + (1 - P.p) * Jo t := by
    have h1 : LocIC0 P γ := by
      obtain ⟨ω, hω⟩ := (hL 0).exists
      simpa [evList, shiftL] using hω trivial
    have hu' := (ae_stage_iff θ).mp hu
    have ho' := (ae_stage_iff θ).mp ho
    filter_upwards [h1, hu', ho'] with t ht h2 h3 htS
    rw [Wnp_congr P θ Ju Jo (Jv P γ true) (Jv P γ false) hu ho t, h2 htS, h3 htS]
    exact ht htS
  have hstage := stage_enn P F hPhi hconc hdiff hder hF0 M hM hH0 θ Ju Jo hJu hJo hJu0 hJo0
    hint hIC
  -- the three pieces
  set e : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) with he
  set G1 : ℝ → ℝ≥0∞ := fun t => e t *
      (ENNReal.ofReal P.p * (ENNReal.ofReal P.Ru + ENNReal.ofReal (F (Ju t) + Ju t)) +
        ENNReal.ofReal (1 - P.p) * (ENNReal.ofReal P.Ro + ENNReal.ofReal (F (Jo t) + Jo t)))
    with hG1
  set G3 : ℝ → ℝ≥0∞ := fun t => e t * (ENNReal.ofReal P.p * ECost P (shiftC γ (t, true)) +
      ENNReal.ofReal (1 - P.p) * ECost P (shiftC γ (t, false))) with hG3
  have hem : Measurable e := ENNReal.measurable_ofReal.comp
    ((Real.measurable_exp.comp ((measurable_id.const_mul _).neg)).const_mul _)
  have hG1m : Measurable G1 := by
    have h1 := measurable_comp_nonneg F hdiff Ju hJu hJu0
    have h2 := measurable_comp_nonneg F hdiff Jo hJo hJo0
    refine hem.mul ((measurable_const.mul (measurable_const.add
      (ENNReal.measurable_ofReal.comp (h1.add hJu)))).add (measurable_const.mul
      (measurable_const.add (ENNReal.measurable_ofReal.comp (h2.add hJo)))))
  have hp1e : ENNReal.ofReal P.p + ENNReal.ofReal (1 - P.p) = 1 := by
    rw [← ENNReal.ofReal_add hp.le (by linarith)]; simp
  have hpt : ∀ᵐ t ∂(volume.restrict S),
      e t * (ENNReal.ofReal P.p * (ENNReal.ofReal P.Ru + ERev P (shiftC γ (t, true))) +
        ENNReal.ofReal (1 - P.p) * (ENNReal.ofReal P.Ro + ERev P (shiftC γ (t, false))))
      ≤ G1 t + e t * D + G3 t := by
    filter_upwards [hcls, hu, ho] with t ht h2 h3
    have bu := hD _ (ht true)
    have bo := hD _ (ht false)
    unfold Hb at bu bo
    have hu2 : (EPay P (shiftC γ (t, true))).toReal = Ju t := by rw [h2]; rfl
    have ho2 : (EPay P (shiftC γ (t, false))).toReal = Jo t := by rw [h3]; rfl
    rw [hu2] at bu; rw [ho2] at bo
    calc e t * (ENNReal.ofReal P.p * (ENNReal.ofReal P.Ru + ERev P (shiftC γ (t, true))) +
          ENNReal.ofReal (1 - P.p) * (ENNReal.ofReal P.Ro + ERev P (shiftC γ (t, false))))
        ≤ e t * (ENNReal.ofReal P.p * (ENNReal.ofReal P.Ru + (ECost P (shiftC γ (t, true)) +
            ENNReal.ofReal (F (Ju t) + Ju t) + D)) +
          ENNReal.ofReal (1 - P.p) * (ENNReal.ofReal P.Ro + (ECost P (shiftC γ (t, false)) +
            ENNReal.ofReal (F (Jo t) + Jo t) + D))) := by gcongr
      _ = G1 t + e t * ((ENNReal.ofReal P.p + ENNReal.ofReal (1 - P.p)) * D) + G3 t := by
          simp only [hG1, hG3]; ring
      _ = G1 t + e t * D + G3 t := by rw [hp1e, one_mul]
  have hcost : ECost P γ = (∫⁻ t in S, ENNReal.ofReal (Real.exp (-((P.r + P.mu) * t))) *
      ENNReal.ofReal P.c) + ∫⁻ t in S, G3 t := by
    rw [ECost_rec P γ hT, ← lintegral_add_left]
    · apply lintegral_congr; intro t
      simp only [hG3, he]
      rw [ENNReal.ofReal_mul hmu.le, mul_add]
      ring
    · exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((measurable_id.const_mul _).neg))).mul measurable_const
  have hmonoH : F (Wnp P θ Ju Jo 0) + Wnp P θ Ju Jo 0 ≤
      F (EPay P γ).toReal + (EPay P γ).toReal :=
    hHmono (Wnp_nonneg P θ Ju Jo hJu0 hJo0 0) (show (0:ℝ) ≤ (EPay P γ).toReal from
      ENNReal.toReal_nonneg) hW0
  have hq : ∫⁻ t in S, e t * D ≤ ENNReal.ofReal (P.mu / (P.mu + P.r)) * D := by
    rw [lintegral_mul_const _ hem]
    exact mul_le_mul_left (lint_stage_le P θ) D
  calc ERev P γ ≤ ∫⁻ t in S, (G1 t + e t * D + G3 t) := by
        rw [ERev_rec P γ hT]; exact lintegral_mono_ae hpt
    _ = (∫⁻ t in S, G1 t) + (∫⁻ t in S, e t * D) + ∫⁻ t in S, G3 t := by
        rw [lintegral_add_left (f := fun t => G1 t + e t * D) (hG1m.add (hem.mul_const D)),
          lintegral_add_left (f := G1) hG1m]
    _ ≤ ((∫⁻ t in S, ENNReal.ofReal (Real.exp (-((P.r + P.mu) * t))) * ENNReal.ofReal P.c) +
          ENNReal.ofReal (F (Wnp P θ Ju Jo 0) + Wnp P θ Ju Jo 0)) +
          ENNReal.ofReal (P.mu / (P.mu + P.r)) * D + ∫⁻ t in S, G3 t := by
        gcongr
    _ ≤ Hb P F γ + ENNReal.ofReal (P.mu / (P.mu + P.r)) * D := by
        unfold Hb
        rw [hcost]
        have := ENNReal.ofReal_le_ofReal hmonoH
        calc _ = (∫⁻ t in S, ENNReal.ofReal (Real.exp (-((P.r + P.mu) * t))) *
              ENNReal.ofReal P.c) + (∫⁻ t in S, G3 t) +
              ENNReal.ofReal (F (Wnp P θ Ju Jo 0) + Wnp P θ Ju Jo 0) +
              ENNReal.ofReal (P.mu / (P.mu + P.r)) * D := by ring
          _ ≤ _ := by gcongr

include hPhi hconc hdiff hder hF0 hM hH0 hHmono in
/-- Verification: under the local incentive constraints at every stage, the principal's revenue
is at most the reimbursed cost plus `H(EPay)`, `H = F + id`. -/
theorem verif_main (γ : Contract) (hγ : Cls P γ) : ERev P γ ≤ Hb P F γ := by
  set D : ℝ≥0∞ := ⨆ (γ' : Contract) (_ : Cls P γ'), (ERev P γ' - Hb P F γ') with hDdef
  have hB : D ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((P.Ru + P.Ro) * (P.mu / P.r)))
      ENNReal.ofReal_ne_top (iSup₂_le fun γ' _ => ?_)
    exact tsub_le_self.trans (ERev_le P γ')
  have hD : ∀ γ', Cls P γ' → ERev P γ' ≤ Hb P F γ' + D := fun γ' h => by
    have h1 : ERev P γ' - Hb P F γ' ≤ D :=
      le_iSup₂ (f := fun (γ'' : Contract) (_ : Cls P γ'') => ERev P γ'' - Hb P F γ'') γ' h
    exact tsub_le_iff_left.mp h1
  have hstep := verif_step P F hPhi hconc hdiff hder hF0 M hM hH0 hHmono D hD
  have hDq : D ≤ ENNReal.ofReal (P.mu / (P.mu + P.r)) * D :=
    iSup₂_le fun γ' h => tsub_le_iff_left.mpr (hstep γ' h)
  have hD0 : D = 0 := by
    by_contra h
    have h1 : ENNReal.ofReal (P.mu / (P.mu + P.r)) * D < 1 * D :=
      ENNReal.mul_lt_mul_left h hB (qdisc_lt_one' P)
    rw [one_mul] at h1
    exact absurd hDq (not_le.mpr h1)
  have := hD γ hγ
  rwa [hD0, add_zero] at this

end Verif

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/F4Defs.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set
open scoped ENNReal

/-! ### Deviation strategies used to derive the local incentive constraints -/

/-- Normalized truncated prefix: the first `n` clocks (made nonnegative) and marks. -/
noncomputable def normTrunc (n : ℕ) (ω : Omega) : Omega :=
  fun k => if k < n then (max (ω k).1 0, (ω k).2) else (0, true)

/-- Time of the `k`-th entry of an agent history (`0` for `k = 0`). -/
def hTime (h : AgentHistory) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (h.getD k (0, true, true)).1

/-- Normalized clock prefix reconstructed from an agent history. -/
noncomputable def histCode (P : Params) (h : AgentHistory) : Omega := fun k =>
  if k < h.length then (P.mu * (hTime h (k + 1) - hTime h k), (h.getD k (0, true, true)).2.1)
  else (0, true)

/-- Time of the last arrival in an agent history (`0` if empty). -/
def lastTime (h : AgentHistory) : ℝ := hTime h h.length

open Classical in
/-- Stage-`n` hiding deviation on `V`: full effort; the `(n+1)`-st arrival (a `u`-arrival) is
hidden iff `(code of the first n arrivals, time since the n-th arrival) ∈ V`. -/
noncomputable def hideStrat (P : Params) (n : ℕ) (V : Set (Omega × ℝ)) : Strategy :=
  ⟨fun _ _ => true,
   fun h s => !(decide (h.length = n ∧ (histCode P h, s - lastTime h) ∈ V))⟩

open Classical in
/-- Stage-`n` shirking deviation on `V`: truthful; in stage `n` the agent shirks at time `s` iff
`(code of the first n arrivals, s - T_n) ∈ V`. -/
noncomputable def shirkStrat (P : Params) (n : ℕ) (V : Set (Omega × ℝ)) : Strategy :=
  ⟨fun h s => !(decide (h.length = n ∧ (histCode P h, s - lastTime h) ∈ V)),
   fun _ _ => true⟩

/-- Merge the `n`-th and `(n+1)`-st clocks: the sbar path whose public record coincides with the
record produced by hiding the `(n+1)`-st arrival. -/
noncomputable def mergeAt (n : ℕ) (ω : Omega) : Omega := fun k =>
  if k < n then ω k
  else if k = n then (max (ω n).1 0 + max (ω (n + 1)).1 0, (ω (n + 1)).2)
  else ω (k + 1)

open Classical in
/-- Absolute effort schedule in stage `n` of the shirking deviation. -/
noncomputable def shirkSched (P : Params) (n : ℕ) (V : Set (Omega × ℝ)) (ω : Omega) (s : ℝ) :
    Bool :=
  !(decide ((normTrunc n ω, s - sT P ω n) ∈ V))

/-- Time of the `(n+1)`-st arrival under the stage-`n` shirking deviation. -/
noncomputable def shirkTime (P : Params) (n : ℕ) (V : Set (Omega × ℝ)) (ω : Omega) : ℝ≥0∞ :=
  nextArrival P (shirkSched P n V ω) (sT P ω n) (ω n).1

/-- Time-changed path: the sbar path whose arrival times coincide with those of the stage-`n`
shirking deviation. -/
noncomputable def timeChange (P : Params) (n : ℕ) (V : Set (Omega × ℝ)) (ω : Omega) : Omega :=
  fun k => if k = n then (P.mu * ((shirkTime P n V ω).toReal - sT P ω n), (ω n).2) else ω k

/-- Concatenate the first `n` coordinates of `z` with `ω`. -/
def join (n : ℕ) (z ω : Omega) : Omega := fun k => if k < n then z k else ω (k - n)

open Classical in
/-- Discount-and-survival weight of stage `n`. -/
noncomputable def wt (P : Params) (n : ℕ) (γ : Contract) (ω : Omega) : ℝ≥0∞ :=
  if alive P n γ ω then ENNReal.ofReal (Real.exp (-(P.r * sT P ω n))) else 0

/-- Stage-`n` continuation contract along `ω`. -/
noncomputable def Gam (P : Params) (n : ℕ) (γ : Contract) (ω : Omega) : Contract :=
  shiftL γ (evList P ω n)

/-- The agent's realized payoff (same as `Xa` in the IC development). -/
noncomputable def payoff (P : Params) (γ : Contract) (σ : Strategy) (ω : Omega) : ℝ≥0∞ :=
  divertedCash P γ σ ω + discPayment P γ σ ω + shirkBenefit P γ σ ω

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/F4Nfold.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

/-! ### Splitting a sample path after `n` coordinates -/

lemma join_zero (z ω : Omega) : join 0 z ω = ω := by
  funext k; simp [join]

lemma cons_tail (z : Omega) : z = consΩ (z 0) (fun k => z (k + 1)) := by
  funext k; cases k <;> rfl

lemma join_succ (n : ℕ) (z ω : Omega) :
    join (n + 1) z ω = consΩ (z 0) (join n (fun k => z (k + 1)) ω) := by
  funext k
  cases k with
  | zero => simp [join, consΩ]
  | succ k =>
    change (if k + 1 < n + 1 then z (k + 1) else ω (k + 1 - (n + 1))) =
      (if k < n then z (k + 1) else ω (k - n))
    by_cases hk : k < n
    · rw [if_pos (by omega), if_pos hk]
    · rw [if_neg (by omega), if_neg hk]
      congr 1; omega

lemma measurable_join (n : ℕ) : Measurable (fun q : Omega × Omega => join n q.1 q.2) := by
  rw [measurable_pi_iff]
  intro k
  by_cases hk : k < n
  · have : (fun q : Omega × Omega => join n q.1 q.2 k) = fun q => q.1 k := by
      funext q; simp [join, hk]
    rw [this]; exact (measurable_pi_apply k).comp measurable_fst
  · have : (fun q : Omega × Omega => join n q.1 q.2 k) = fun q => q.2 (k - n) := by
      funext q; simp [join, hk]
    rw [this]; exact (measurable_pi_apply _).comp measurable_snd

lemma lintegral_join_meas (P : Params) (n : ℕ) :
    ∀ (f : Omega → ℝ≥0∞), Measurable f →
      ∫⁻ q, f (join n q.1 q.2) ∂((law P).prod (law P)) = ∫⁻ ω, f ω ∂(law P) := by
  induction n with
  | zero =>
    intro f hf
    simp_rw [join_zero]
    rw [lintegral_prod (fun q : Omega × Omega => f q.2) (hf.comp measurable_snd).aemeasurable]
    simp [lintegral_const, measure_univ]
  | succ n ih =>
    intro f hf
    have hfj : Measurable (fun q : Omega × Omega => f (join (n + 1) q.1 q.2)) :=
      hf.comp (measurable_join (n + 1))
    rw [lintegral_prod _ hfj.aemeasurable]
    have hg : Measurable (fun z : Omega => ∫⁻ ω, f (join (n + 1) z ω) ∂(law P)) :=
      hfj.lintegral_prod_right'
    rw [lintegral_law_cons P hg, lintegral_law_cons P hf]
    refine lintegral_congr (fun y => ?_)
    have hcy : Measurable (fun ω => f (consΩ y ω)) :=
      hf.comp (measurable_consΩ.comp (measurable_const.prodMk measurable_id))
    rw [← ih _ hcy]
    have hj : Measurable (fun q : Omega × Omega => f (consΩ y (join n q.1 q.2))) :=
      hcy.comp (measurable_join n)
    rw [lintegral_prod _ hj.aemeasurable]
    refine lintegral_congr (fun z => ?_)
    refine lintegral_congr (fun ω => ?_)
    rw [join_succ]
    rfl

lemma law_join (P : Params) (n : ℕ) :
    ((law P).prod (law P)).map (fun q => join n q.1 q.2) = law P := by
  ext s hs
  rw [Measure.map_apply (measurable_join n) hs, ← lintegral_indicator_one hs,
    ← lintegral_join_meas P n _ (measurable_one.indicator hs),
    ← lintegral_indicator_one ((measurable_join n) hs)]
  rfl

/-- Split an integral over the sample path into the first `n` coordinates and the rest. -/
lemma lintegral_join (P : Params) (n : ℕ) (f : Omega → ℝ≥0∞) (hf : AEMeasurable f (law P)) :
    ∫⁻ ω, f ω ∂(law P) = ∫⁻ z, ∫⁻ ω, f (join n z ω) ∂(law P) ∂(law P) := by
  have hf' : AEMeasurable f (((law P).prod (law P)).map (fun q => join n q.1 q.2)) := by
    rw [law_join]; exact hf
  conv_lhs => rw [← law_join P n]
  rw [lintegral_map' hf' (measurable_join n).aemeasurable]
  exact lintegral_prod _ (hf'.comp_measurable (measurable_join n))

lemma aemeasurable_comp_join (P : Params) (n : ℕ) (f : Omega → ℝ≥0∞)
    (hf : AEMeasurable f (law P)) :
    AEMeasurable (fun q : Omega × Omega => f (join n q.1 q.2)) ((law P).prod (law P)) := by
  have hf' : AEMeasurable f (((law P).prod (law P)).map (fun q => join n q.1 q.2)) := by
    rw [law_join]; exact hf
  exact hf'.comp_measurable (measurable_join n)

lemma isGood_join (P : Params) (n : ℕ) : ∀ (z ω : Omega), (∀ k < n, 0 < (z k).1) →
    IsGood P ω → IsGood P (join n z ω) := by
  induction n with
  | zero => intro z ω _ hω; rw [join_zero]; exact hω
  | succ n ih =>
    intro z ω hz hω
    rw [join_succ]
    exact isGood_cons P _ _ (hz 0 (Nat.succ_pos n))
      (ih _ ω (fun k hk => hz (k + 1) (by omega)) hω)

lemma ae_pos_prefix (P : Params) (n : ℕ) : ∀ᵐ z ∂(law P), ∀ k < n, 0 < (z k).1 := by
  filter_upwards [ae_good P] with z hz k _ using hz.1 k

/-! ### Reached stages, stage weights and pre-stage payments -/

/-- Stage `n` is reached (non-strict version). -/
def aliveLe (P : Params) : ℕ → Contract → Omega → Prop
  | 0, _, _ => True
  | n + 1, γ, z => ENNReal.ofReal (dT P (z 0)) ≤ γ.stop [] ∧
      aliveLe P n (shiftC γ (dT P (z 0), (z 0).2)) (fun k => z (k + 1))

lemma aliveLe_of_alive (P : Params) (n : ℕ) : ∀ γ z, alive P n γ z → aliveLe P n γ z := by
  induction n with
  | zero => intro _ _ _; trivial
  | succ n ih => intro γ z h; exact ⟨h.1.le, ih _ _ h.2⟩

open Classical in
/-- Discount weight of stage `n` (zero if not reached). -/
noncomputable def wtL (P : Params) (n : ℕ) (γ : Contract) (z : Omega) : ℝ≥0∞ :=
  if aliveLe P n γ z then ENNReal.ofReal (Real.exp (-(P.r * sT P z n))) else 0

/-- Discounted payments made before the `n`-th arrival. -/
noncomputable def Pre (P : Params) : ℕ → Contract → Omega → ℝ≥0∞
  | 0, _, _ => 0
  | n + 1, γ, z => stagePay P γ (dT P (z 0)) +
      (if ENNReal.ofReal (dT P (z 0)) ≤ γ.stop [] then
        ENNReal.ofReal (Real.exp (-(P.r * dT P (z 0)))) *
          Pre P n (shiftC γ (dT P (z 0), (z 0).2)) (fun k => z (k + 1))
       else 0)

lemma evList_cons_nf (P : Params) (y : ℝ × Bool) (ω : Omega) (n : ℕ) :
    evList P (consΩ y ω) (n + 1) = (dT P y, y.2) :: evList P ω n := by
  simp only [evList, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

lemma Gam_zero (P : Params) (γ : Contract) (z : Omega) : Gam P 0 γ z = γ := by
  simp [Gam, evList, shiftL]

lemma Gam_succ (P : Params) (n : ℕ) (γ : Contract) (z : Omega) :
    Gam P (n + 1) γ z = Gam P n (shiftC γ (dT P (z 0), (z 0).2)) (fun k => z (k + 1)) := by
  unfold Gam
  conv_lhs => rw [cons_tail z]
  rw [evList_cons_nf]
  rfl

lemma sT_succ_tail (P : Params) (z : Omega) (n : ℕ) :
    sT P z (n + 1) = dT P (z 0) + sT P (fun k => z (k + 1)) n := by
  conv_lhs => rw [cons_tail z]
  exact sT_cons' P _ _ n

lemma wtL_zero (P : Params) (γ : Contract) (z : Omega) : wtL P 0 γ z = 1 := by
  simp [wtL, aliveLe, sT]

lemma wtL_succ (P : Params) (n : ℕ) (γ : Contract) (z : Omega) :
    wtL P (n + 1) γ z =
      if ENNReal.ofReal (dT P (z 0)) ≤ γ.stop [] then
        ENNReal.ofReal (Real.exp (-(P.r * dT P (z 0)))) *
          wtL P n (shiftC γ (dT P (z 0), (z 0).2)) (fun k => z (k + 1))
      else 0 := by
  unfold wtL
  by_cases h1 : ENNReal.ofReal (dT P (z 0)) ≤ γ.stop []
  · rw [if_pos h1]
    by_cases h2 : aliveLe P n (shiftC γ (dT P (z 0), (z 0).2)) (fun k => z (k + 1))
    · rw [if_pos (show aliveLe P (n + 1) γ z from ⟨h1, h2⟩), if_pos h2, sT_succ_tail,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    · rw [if_neg (show ¬ aliveLe P (n + 1) γ z from fun h => h2 h.2), if_neg h2, mul_zero]
  · rw [if_neg h1, if_neg (show ¬ aliveLe P (n + 1) γ z from fun h => h1 h.1)]

/-- `n`-fold first-arrival decomposition of the discounted payments under `sbar`. -/
theorem nfold_disc (P : Params) (n : ℕ) : ∀ (γ : Contract) (z ω : Omega),
    (∀ k < n, 0 < (z k).1) → IsGood P ω → Monotone (payPath P γ sbar (join n z ω)) →
    discPayment P γ sbar (join n z ω) =
      Pre P n γ z + wtL P n γ z * discPayment P (Gam P n γ z) sbar ω := by
  induction n with
  | zero =>
    intro γ z ω _ _ _
    rw [join_zero, wtL_zero, Gam_zero]; simp [Pre]
  | succ n ih =>
    intro γ z ω hz hω hm
    have hz0 : 0 < (z 0).1 := hz 0 (Nat.succ_pos n)
    have hzt : ∀ k < n, 0 < ((fun k => z (k + 1)) k).1 := fun k hk => hz (k + 1) (by omega)
    have hgood := isGood_join P n _ ω hzt hω
    rw [join_succ] at hm ⊢
    rw [disc_cons_gen P γ (z 0) hz0 _ hgood hm, Gam_succ, wtL_succ]
    simp only [Pre]
    split_ifs with h1
    · have hm' := (mono_shift_of_mono P γ (z 0) hz0 _ hgood hm).1
      rw [ih _ _ ω hzt hω hm', mul_add, ← mul_assoc]
      ring
    · simp

lemma aliveLe_iff (P : Params) (n : ℕ) : ∀ (γ : Contract) (z ω : Omega),
    (∀ k < n, 0 < (z k).1) → IsGood P ω →
    (aliveLe P n γ z ↔ ENNReal.ofReal (sT P z n) ≤ termTime P γ sbar (join n z ω)) := by
  induction n with
  | zero => intro γ z ω _ _; simp [aliveLe, sT]
  | succ n ih =>
    intro γ z ω hz hω
    have hzt : ∀ k < n, 0 < ((fun k => z (k + 1)) k).1 := fun k hk => hz (k + 1) (by omega)
    have hgood := isGood_join P n _ ω hzt hω
    have hΔ := dT_nonneg P (z 0)
    rw [join_succ, termTime_cons_gen P γ (z 0) _ hgood, sT_succ_tail,
      ENNReal.ofReal_add hΔ (sT_nonneg P _ _)]
    simp only [aliveLe]
    split_ifs with h1
    · constructor
      · intro h; exact absurd h.1 (not_le.mpr h1)
      · intro h
        exfalso
        exact absurd (le_trans le_self_add h) (not_le.mpr h1)
    · rw [ih _ _ ω hzt hω, ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top]
      exact ⟨fun h => h.2, fun h => ⟨not_lt.mp h1, h⟩⟩

lemma termTime_join_of_aliveLe (P : Params) (n : ℕ) : ∀ (γ : Contract) (z ω : Omega),
    (∀ k < n, 0 < (z k).1) → IsGood P ω → aliveLe P n γ z →
    termTime P γ sbar (join n z ω) =
      ENNReal.ofReal (sT P z n) + termTime P (Gam P n γ z) sbar ω := by
  induction n with
  | zero => intro γ z ω _ _ _; simp [join_zero, Gam_zero, sT]
  | succ n ih =>
    intro γ z ω hz hω ha
    have hzt : ∀ k < n, 0 < ((fun k => z (k + 1)) k).1 := fun k hk => hz (k + 1) (by omega)
    have hgood := isGood_join P n _ ω hzt hω
    have hΔ := dT_nonneg P (z 0)
    rw [join_succ, termTime_cons_gen P γ (z 0) _ hgood, if_neg (not_lt.mpr ha.1),
      ih _ _ ω hzt hω ha.2, sT_succ_tail, ENNReal.ofReal_add hΔ (sT_nonneg P _ _), Gam_succ,
      add_assoc]

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/F4Fam.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-! ### Continuation contracts as a measurable family -/

/-- Rebase a payment path at time `T`: the increments after `T`, relative to the left limit. -/
noncomputable def rebase (f : ℝ → ℝ) (T : ℝ) : ℝ → ℝ := fun s =>
  if s < 0 then 0 else f (T + s) - Function.leftLim f T

lemma leftLim_zero_of_neg (f : ℝ → ℝ) (h : ∀ s, s < 0 → f s = 0) :
    Function.leftLim f 0 = 0 := by
  have := leftLim_eq_of_eqOn (fun _ => (0 : ℝ)) f 0 (-1) (by norm_num)
    (fun s _ hs => (h s hs).symm) monotone_const
  rw [this]
  apply leftLim_eq_of_tendsto
  · exact tendsto_const_nhds

lemma leftLim_shift_sub (f : ℝ → ℝ) (hf : Monotone f) (t S c : ℝ) :
    Function.leftLim (fun s => f (t + s) - c) S = Function.leftLim f (t + S) - c := by
  apply leftLim_eq_of_tendsto
  have h1 : Tendsto (fun s => t + s) (𝓝[<] S) (𝓝[<] (t + S)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact ((continuous_add_left t).tendsto S).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun s hs => by
        simp only [mem_Iio] at hs ⊢; linarith)
  exact ((hf.tendsto_leftLim (t + S)).comp h1).sub_const c

lemma rebase_mono (f : ℝ → ℝ) (hf : Monotone f) (T : ℝ) :
    Monotone (rebase f T) := by
  intro a b hab
  unfold rebase
  have hl : Function.leftLim f T ≤ f T := hf.leftLim_le le_rfl
  split_ifs with ha hb hb
  · exact le_rfl
  · have : Function.leftLim f T ≤ f (T + b) := hl.trans (hf (by linarith))
    linarith
  · exact absurd (lt_of_le_of_lt hab hb) ha
  · linarith [hf (show T + a ≤ T + b by linarith)]

lemma rebase_rebase (f : ℝ → ℝ) (hf : Monotone f) (t S : ℝ) (hS : 0 ≤ S) :
    rebase (rebase f t) S = rebase f (t + S) := by
  have hL : Function.leftLim (rebase f t) S = Function.leftLim f (t + S) - Function.leftLim f t := by
    rcases hS.lt_or_eq with hS | hS
    · rw [leftLim_eq_of_eqOn (fun s => f (t + s) - Function.leftLim f t) (rebase f t) S 0 hS
        (fun s hs _ => by simp only [rebase, if_neg (not_lt.mpr hs.le)])
        (fun a b hab => by simp only; linarith [hf (show t + a ≤ t + b by linarith)])]
      exact leftLim_shift_sub f hf t S _
    · subst hS
      rw [leftLim_zero_of_neg _ (fun s hs => by simp [rebase, hs]), add_zero, sub_self]
  funext s
  show (if s < 0 then 0 else rebase f t (S + s) - Function.leftLim (rebase f t) S) =
    (if s < 0 then 0 else f (t + S + s) - Function.leftLim f (t + S))
  split_ifs with hs
  · rfl
  · rw [hL]
    have h2 : ¬ (S + s < 0) := by intro h; exact hs (by linarith)
    simp only [rebase, if_neg h2]
    rw [show t + (S + s) = t + S + s by ring]; ring

lemma payPath_shift_rebase (P : Params) (γ : Contract) (y : ℝ × Bool) (hy : 0 < y.1) (ω : Omega)
    (hω : IsGood P ω) (hm : Monotone (payPath P γ sbar (consΩ y ω))) :
    payPath P (shiftC γ (dT P y, y.2)) sbar ω = rebase (payPath P γ sbar (consΩ y ω)) (dT P y) := by
  funext s
  unfold rebase
  split_ifs with hs
  · simp only [payPath, if_pos hs]
  · rw [payPath_cons_gen P γ y hy ω hω (dT P y + s),
      if_neg (show ¬ (dT P y + s < dT P y) by intro h; exact hs (by linarith)),
      ← c_eq_leftLim P γ y hy ω hω hm, show dT P y + s - dT P y = s by ring]
    ring

/-- Monotonicity of all continuation payment paths. -/
theorem nfold_mono (P : Params) (n : ℕ) : ∀ (γ : Contract) (z ω : Omega),
    (∀ k < n, 0 < (z k).1) → IsGood P ω → Monotone (payPath P γ sbar (join n z ω)) →
    Monotone (payPath P (Gam P n γ z) sbar ω) := by
  induction n with
  | zero => intro γ z ω _ _ hm; rw [Gam_zero]; rwa [join_zero] at hm
  | succ n ih =>
    intro γ z ω hz hω hm
    have hzt : ∀ k < n, 0 < ((fun k => z (k + 1)) k).1 := fun k hk => hz (k + 1) (by omega)
    have hgood := isGood_join P n _ ω hzt hω
    rw [join_succ] at hm
    rw [Gam_succ]
    exact ih _ _ ω hzt hω (mono_shift_of_mono P γ (z 0) (hz 0 (Nat.succ_pos n)) _ hgood hm).1

/-- The continuation payment path is the rebased payment path of the joined path. -/
theorem nfold_payPath (P : Params) (n : ℕ) : ∀ (γ : Contract) (z ω : Omega),
    (∀ k < n, 0 < (z k).1) → IsGood P ω → Monotone (payPath P γ sbar (join n z ω)) →
    payPath P (Gam P n γ z) sbar ω = rebase (payPath P γ sbar (join n z ω)) (sT P z n) := by
  induction n with
  | zero =>
    intro γ z ω _ _ _
    rw [Gam_zero, join_zero]
    have h0 : Function.leftLim (payPath P γ sbar ω) 0 = 0 :=
      leftLim_zero_of_neg _ (fun s hs => by simp [payPath, hs])
    funext s
    simp only [rebase, sT, Finset.range_zero, Finset.sum_empty, zero_add, h0, sub_zero]
    split_ifs with hs
    · simp [payPath, hs]
    · rfl
  | succ n ih =>
    intro γ z ω hz hω hm
    have hz0 : 0 < (z 0).1 := hz 0 (Nat.succ_pos n)
    have hzt : ∀ k < n, 0 < ((fun k => z (k + 1)) k).1 := fun k hk => hz (k + 1) (by omega)
    have hgood := isGood_join P n _ ω hzt hω
    rw [join_succ] at hm ⊢
    rw [Gam_succ, ih _ _ ω hzt hω (mono_shift_of_mono P γ (z 0) hz0 _ hgood hm).1,
      payPath_shift_rebase P γ (z 0) hz0 _ hgood hm, rebase_rebase _ hm _ _ (sT_nonneg P _ _),
      sT_succ_tail]

/-- `aliveLe` peeled at the last stage. -/
theorem aliveLe_succ_last (P : Params) (n : ℕ) : ∀ (γ : Contract) (z : Omega),
    aliveLe P (n + 1) γ z ↔
      aliveLe P n γ z ∧ ENNReal.ofReal (dT P (z n)) ≤ (Gam P n γ z).stop [] := by
  induction n with
  | zero => intro γ z; simp [aliveLe, Gam_zero]
  | succ n ih =>
    intro γ z
    change (_ ∧ aliveLe P (n + 1) _ _) ↔ (_ ∧ aliveLe P n _ _) ∧ _
    rw [ih, Gam_succ, and_assoc]

lemma Gam_succ_last (P : Params) (n : ℕ) (γ : Contract) (z : Omega) :
    Gam P (n + 1) γ z = shiftC (Gam P n γ z) (dT P (z n), (z n).2) := by
  unfold Gam shiftL evList
  rw [List.range_succ, List.map_append, List.foldl_append]
  rfl

lemma measurable_leftLim_family {α : Type*} [MeasurableSpace α] (L : α → ℝ → ℝ)
    (hL : Measurable (fun q : α × ℝ => L q.1 q.2)) (hmono : ∀ a, Monotone (L a))
    (x : α → ℝ) (hx : Measurable x) :
    Measurable (fun a => Function.leftLim (L a) (x a)) := by
  refine measurable_of_tendsto_metrizable (f := fun k a => L a (x a - 1 / ((k : ℝ) + 1)))
    (fun k => hL.comp (measurable_id.prodMk (hx.sub_const _))) ?_
  rw [tendsto_pi_nhds]
  intro a
  have hseq : Tendsto (fun k : ℕ => x a - 1 / ((k : ℝ) + 1)) atTop (𝓝[<] (x a)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using this.const_sub (x a)
    · exact Eventually.of_forall (fun k => by
        show x a - 1 / ((k : ℝ) + 1) < x a
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith)
  exact ((hmono a).tendsto_leftLim (x a)).comp hseq

/-- The set of prefixes with positive clocks. -/
lemma measurableSet_posPrefix (n : ℕ) :
    MeasurableSet {z : Omega | ∀ k < n, 0 < (z k).1} := by
  have : {z : Omega | ∀ k < n, 0 < (z k).1} = ⋂ k ∈ Finset.range n, {z : Omega | 0 < (z k).1} := by
    ext z; simp [Finset.mem_range]
  rw [this]
  exact Finset.measurableSet_biInter _ (fun k _ =>
    measurableSet_lt measurable_const (measurable_pi_apply k).fst)

section Family
variable (P : Params) (γ : Contract) (hγ : TreeOK P γ) (n : ℕ)
include hγ

/-- Measurable data for all stage-`n` continuation contracts. -/
theorem gam_data : ∃ τ' : Omega × Omega → ℝ≥0∞, Measurable τ' ∧
    ∃ L' : Omega × Omega × ℝ → ℝ, Measurable L' ∧
      ∀ z ω, (∀ k < n, 0 < (z k).1) → aliveLe P n γ z → IsGood P ω →
        Monotone (payPath P (Gam P n γ z) sbar ω) ∧
        termTime P (Gam P n γ z) sbar ω = τ' (z, ω) ∧
        ∀ s, payPath P (Gam P n γ z) sbar ω s = L' (z, ω, s) := by
  classical
  obtain ⟨hmono, ⟨τ0, hτ0, hτ0eq⟩, ⟨L0', hL0, hL0eq⟩⟩ := hγ
  set L2 : Omega → ℝ → ℝ := fun x s => if IsGood P x then L0' (x, s) else 0 with hL2
  have hL2m : Measurable (fun q : Omega × ℝ => L2 q.1 q.2) :=
    Measurable.ite ((measurableSet_good P).preimage measurable_fst) hL0 measurable_const
  have hL2eq : ∀ x, IsGood P x → payPath P γ sbar x = L2 x := fun x hx => by
    funext s; simp only [hL2, if_pos hx]; exact hL0eq x hx s
  have hL2mono : ∀ x, Monotone (L2 x) := by
    intro x
    by_cases hx : IsGood P x
    · rw [← hL2eq x hx]; exact hmono x hx
    · intro a b _; simp only [hL2, if_neg hx, le_refl]
  refine ⟨fun q => τ0 (join n q.1 q.2) - ENNReal.ofReal (sT P q.1 n),
    (hτ0.comp (measurable_join n)).sub
      (ENNReal.measurable_ofReal.comp ((measurable_sT P n).comp measurable_fst)),
    fun q => if q.2.2 < 0 then 0 else
      L2 (join n q.1 q.2.1) (sT P q.1 n + q.2.2) -
        Function.leftLim (L2 (join n q.1 q.2.1)) (sT P q.1 n), ?_, ?_⟩
  · have hj : Measurable (fun q : Omega × Omega × ℝ => join n q.1 q.2.1) :=
      (measurable_join n).comp (measurable_fst.prodMk measurable_snd.fst)
    have hs : Measurable (fun q : Omega × Omega × ℝ => sT P q.1 n) :=
      (measurable_sT P n).comp measurable_fst
    refine Measurable.ite (measurableSet_lt measurable_snd.snd measurable_const) measurable_const ?_
    refine Measurable.sub (hL2m.comp (hj.prodMk (hs.add measurable_snd.snd))) ?_
    exact measurable_leftLim_family (fun q : Omega × Omega × ℝ => L2 (join n q.1 q.2.1))
      (hL2m.comp ((hj.comp measurable_fst).prodMk measurable_snd)) (fun q => hL2mono _) _ hs
  · intro z ω hz ha hω
    have hx := isGood_join P n z ω hz hω
    have hm := hmono _ hx
    refine ⟨nfold_mono P n γ z ω hz hω hm, ?_, fun s => ?_⟩
    · show termTime P (Gam P n γ z) sbar ω = τ0 (join n z ω) - ENNReal.ofReal (sT P z n)
      rw [← hτ0eq _ hx, termTime_join_of_aliveLe P n γ z ω hz hω ha,
        ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
    · rw [nfold_payPath P n γ z ω hz hω hm, hL2eq _ hx]
      rfl

theorem measurableSet_aliveSet :
    MeasurableSet {z : Omega | (∀ k < n, 0 < (z k).1) ∧ aliveLe P n γ z} := by
  obtain ⟨hmono, ⟨τ0, hτ0, hτ0eq⟩, -⟩ := hγ
  obtain ⟨ω₀, hω₀⟩ := (ae_good P).exists
  have : {z : Omega | (∀ k < n, 0 < (z k).1) ∧ aliveLe P n γ z} =
      {z : Omega | ∀ k < n, 0 < (z k).1} ∩
        {z | ENNReal.ofReal (sT P z n) ≤ τ0 (join n z ω₀)} := by
    ext z
    simp only [mem_setOf_eq, mem_inter_iff]
    constructor
    · rintro ⟨hz, ha⟩
      refine ⟨hz, ?_⟩
      rw [← hτ0eq _ (isGood_join P n z ω₀ hz hω₀)]
      exact (aliveLe_iff P n γ z ω₀ hz hω₀).mp ha
    · rintro ⟨hz, ha⟩
      refine ⟨hz, (aliveLe_iff P n γ z ω₀ hz hω₀).mpr ?_⟩
      rw [hτ0eq _ (isGood_join P n z ω₀ hz hω₀)]
      exact ha
  rw [this]
  exact (measurableSet_posPrefix n).inter (measurableSet_le
    (ENNReal.measurable_ofReal.comp (measurable_sT P n))
    (hτ0.comp ((measurable_join n).comp (measurable_id.prodMk measurable_const))))

theorem treeOK_gam (z : Omega) (hz : ∀ k < n, 0 < (z k).1) (ha : aliveLe P n γ z) :
    TreeOK P (Gam P n γ z) := by
  obtain ⟨τ', hτ', L', hL', h⟩ := gam_data P γ hγ n
  exact ⟨fun ω hω => (h z ω hz ha hω).1,
    ⟨fun ω => τ' (z, ω), hτ'.comp (measurable_const.prodMk measurable_id),
      fun ω hω => (h z ω hz ha hω).2.1⟩,
    ⟨fun q => L' (z, q), hL'.comp (measurable_const.prodMk measurable_id),
      fun ω hω s => (h z ω hz ha hω).2.2 s⟩⟩

/-- Expected discounted payments of the stage-`n` continuation contract, as a measurable function
of the prefix on the reached set. -/
theorem measurable_EPay_gam : ∃ E : Omega → ℝ≥0∞, Measurable E ∧
    ∀ z, (∀ k < n, 0 < (z k).1) → aliveLe P n γ z → EPay P (Gam P n γ z) = E z := by
  classical
  have hA := measurableSet_aliveSet P γ hγ n
  set A := {z : Omega | (∀ k < n, 0 < (z k).1) ∧ aliveLe P n γ z} with hAdef
  obtain ⟨τ', hτ', L', hL', h⟩ := gam_data P γ hγ n
  obtain ⟨hmono, ⟨τ0, hτ0, hτ0eq⟩, ⟨L0', hL0, hL0eq⟩⟩ := hγ
  obtain ⟨D, hD, hDeq⟩ := disc_measurable_family P (fun z => if z ∈ A then Gam P n γ z else γ)
    (fun q => if q.1 ∈ A then τ' q else τ0 q.2)
    (Measurable.ite (hA.preimage measurable_fst) hτ' (hτ0.comp measurable_snd))
    (fun q => if q.1 ∈ A then L' q else L0' (q.2.1, q.2.2))
    (Measurable.ite (hA.preimage measurable_fst) hL'
      (hL0.comp (measurable_snd.fst.prodMk measurable_snd.snd)))
    (fun b ω hω => by
      by_cases hb : b ∈ A
      · simp only [if_pos hb]
        exact h b ω hb.1 hb.2 hω
      · simp only [if_neg hb]
        exact ⟨hmono ω hω, hτ0eq ω hω, hL0eq ω hω⟩)
  refine ⟨fun z => ∫⁻ ω, D (z, ω) ∂(law P), hD.lintegral_prod_right', fun z hz ha => ?_⟩
  have hzA : z ∈ A := ⟨hz, ha⟩
  unfold EPay
  apply lintegral_congr_ae
  filter_upwards [ae_good P] with ω hω
  have := hDeq z ω hω
  simp only [if_pos hzA] at this
  exact this

end Family

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/F4Jv.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-! ### Measurable versions of the stage-`n` post-event values and no-payment promise -/

/-- Prefix congruence: two paths whose first `n` events (relative times and marks) agree. -/
def PrefEq (P : Params) (n : ℕ) (z z' : Omega) : Prop :=
  ∀ k < n, dT P (z k) = dT P (z' k) ∧ (z k).2 = (z' k).2

lemma evList_congr (P : Params) (n : ℕ) (z z' : Omega) (h : PrefEq P n z z') :
    evList P z n = evList P z' n := by
  unfold evList
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  rw [(h k hk).1, (h k hk).2]

lemma Gam_congr (P : Params) (n : ℕ) (γ : Contract) (z z' : Omega) (h : PrefEq P n z z') :
    Gam P n γ z = Gam P n γ z' := by
  unfold Gam; rw [evList_congr P n z z' h]

lemma aliveLe_congr (P : Params) (n : ℕ) : ∀ (γ : Contract) (z z' : Omega), PrefEq P n z z' →
    (aliveLe P n γ z ↔ aliveLe P n γ z') := by
  induction n with
  | zero => intro _ _ _ _; simp [aliveLe]
  | succ n ih =>
    intro γ z z' h
    have h0 := h 0 (Nat.succ_pos n)
    simp only [aliveLe]
    rw [h0.1, h0.2, ih _ (fun k => z (k + 1)) (fun k => z' (k + 1))
      (fun k hk => h (k + 1) (by omega))]

lemma prefEq_update (P : Params) (n : ℕ) (z : Omega) (y : ℝ × Bool) :
    PrefEq P n (Function.update z n y) z := by
  intro k hk
  rw [Function.update_of_ne (by omega)]
  exact ⟨rfl, rfl⟩

lemma prefEq_normTrunc (P : Params) (n : ℕ) (z : Omega) : PrefEq P n (normTrunc n z) z := by
  intro k hk
  constructor
  · simp [normTrunc, hk, dT]
  · simp [normTrunc, hk]

lemma measurable_update_time (n : ℕ) (m : Bool) (a : ℝ) :
    Measurable (fun q : Omega × ℝ => Function.update q.1 n (a * q.2, m)) := by
  rw [measurable_pi_iff]
  intro k
  by_cases hk : k = n
  · subst hk
    simp only [Function.update_self]
    exact (measurable_snd.const_mul a).prodMk measurable_const
  · simp only [Function.update_of_ne hk]
    exact (measurable_pi_apply k).comp measurable_fst

lemma dT_mu_mul (P : Params) (t : ℝ) (m : Bool) (ht : 0 ≤ t) : dT P (P.mu * t, m) = t := by
  unfold dT
  rw [max_eq_left (mul_nonneg P.mu_pos.le ht)]
  field_simp [P.mu_pos.ne']

lemma normTrunc_measurable (n : ℕ) : Measurable (normTrunc n) := by
  rw [measurable_pi_iff]
  intro k
  by_cases hk : k < n
  · simp only [normTrunc, if_pos hk]
    exact (((measurable_pi_apply k).fst).max measurable_const).prodMk (measurable_pi_apply k).snd
  · simp only [normTrunc, if_neg hk]
    exact measurable_const

lemma stage_ae_eq (θ : ℝ≥0∞) :
    {v : ℝ | 0 < v ∧ ENNReal.ofReal v ≤ θ} =ᵐ[volume] stageSet θ := by
  have h1 : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ 0 := by
    rw [ae_iff]; simp
  have h2 : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ θ.toReal := by
    rw [ae_iff]; simp
  filter_upwards [h1, h2] with v hv1 hv2
  simp only [stageSet, eq_iff_iff]
  show (0 < v ∧ ENNReal.ofReal v ≤ θ) ↔ (0 ≤ v ∧ ENNReal.ofReal v < θ)
  constructor
  · rintro ⟨h0, hle⟩
    refine ⟨h0.le, lt_of_le_of_ne hle ?_⟩
    intro heq
    apply hv2
    rw [← heq, ENNReal.toReal_ofReal h0.le]
  · rintro ⟨h0, hlt⟩
    exact ⟨lt_of_le_of_ne h0 (Ne.symm hv1), hlt.le⟩

section Family
variable (P : Params) (γ : Contract) (hγ : TreeOK P γ) (n : ℕ)
include hγ

/-- The post-event values `t ↦ Jᵐ(t)` of the stage-`n` continuation contracts, jointly measurable
in the prefix and the event time. -/
theorem jv_family (m : Bool) : ∃ J : Omega × ℝ → ℝ, Measurable J ∧
    ∀ z t, (∀ k < n, 0 < (z k).1) → aliveLe P n γ z → 0 < t →
      ENNReal.ofReal t ≤ (Gam P n γ z).stop [] → Jv P (Gam P n γ z) m t = J (z, t) := by
  obtain ⟨E, hE, hEeq⟩ := measurable_EPay_gam P γ hγ (n + 1)
  refine ⟨fun q => (E (Function.update q.1 n (P.mu * q.2, m))).toReal,
    ENNReal.measurable_toReal.comp (hE.comp (measurable_update_time n m P.mu)),
    fun z t hz ha ht hθ => ?_⟩
  set z' := Function.update z n (P.mu * t, m) with hz'
  have hpe : PrefEq P n z' z := prefEq_update P n z _
  have hz'n : z' n = (P.mu * t, m) := Function.update_self _ _ _
  have hdt : dT P (z' n) = t := by rw [hz'n]; exact dT_mu_mul P t m ht.le
  have hpos : ∀ k < n + 1, 0 < (z' k).1 := by
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · rw [hz', Function.update_of_ne (by omega)]; exact hz k hk
    · subst hk; rw [hz'n]; exact mul_pos P.mu_pos ht
  have hal : aliveLe P (n + 1) γ z' := by
    rw [aliveLe_succ_last, Gam_congr P n γ z' z hpe, aliveLe_congr P n γ z' z hpe, hdt]
    exact ⟨ha, hθ⟩
  simp only
  rw [← hEeq z' hpos hal, Gam_succ_last, Gam_congr P n γ z' z hpe, hdt, hz'n]
  rfl

/-- Measurable set of `(prefix, time)` pairs inside the (closed) stage. -/
theorem stage_family : ∃ S : Set (Omega × ℝ), MeasurableSet S ∧
    ∀ z t, (∀ k < n, 0 < (z k).1) → aliveLe P n γ z →
      ((z, t) ∈ S ↔ 0 < t ∧ ENNReal.ofReal t ≤ (Gam P n γ z).stop []) := by
  have hA := measurableSet_aliveSet P γ hγ (n + 1)
  refine ⟨{q | 0 < q.2} ∩ (fun q : Omega × ℝ => Function.update q.1 n (P.mu * q.2, true)) ⁻¹'
      {z | (∀ k < n + 1, 0 < (z k).1) ∧ aliveLe P (n + 1) γ z},
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurable_update_time n true P.mu) hA), fun z t hz ha => ?_⟩
  simp only [mem_inter_iff, mem_setOf_eq, mem_preimage]
  constructor
  · rintro ⟨ht, -, hal⟩
    set z' := Function.update z n (P.mu * t, true)
    have hpe : PrefEq P n z' z := prefEq_update P n z _
    have hdt : dT P (z' n) = t := by
      rw [show z' n = (P.mu * t, true) from Function.update_self _ _ _]
      exact dT_mu_mul P t true ht.le
    rw [aliveLe_succ_last, Gam_congr P n γ z' z hpe, hdt] at hal
    exact ⟨ht, hal.2⟩
  · rintro ⟨ht, hθ⟩
    set z' := Function.update z n (P.mu * t, true)
    have hpe : PrefEq P n z' z := prefEq_update P n z _
    have hz'n : z' n = (P.mu * t, true) := Function.update_self _ _ _
    have hdt : dT P (z' n) = t := by rw [hz'n]; exact dT_mu_mul P t true ht.le
    refine ⟨ht, fun k hk => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
      · show 0 < (Function.update z n (P.mu * t, true) k).1
        rw [Function.update_of_ne (by omega)]; exact hz k hk
      · subst hk; rw [hz'n]; exact mul_pos P.mu_pos ht
    · rw [aliveLe_succ_last, Gam_congr P n γ z' z hpe, aliveLe_congr P n γ z' z hpe, hdt]
      exact ⟨ha, hθ⟩

/-- The no-payment promise `W'(t)` of the stage-`n` continuation contracts, jointly measurable in
the prefix and the time. -/
theorem wnp_family : ∃ W : Omega × ℝ → ℝ, Measurable W ∧
    ∀ z t, (∀ k < n, 0 < (z k).1) → aliveLe P n γ z →
      Wnp P ((Gam P n γ z).stop []) (Jv P (Gam P n γ z) true) (Jv P (Gam P n γ z) false) t =
        W (z, t) := by
  classical
  obtain ⟨Ju, hJu, hJueq⟩ := jv_family P γ hγ n true
  obtain ⟨Jo, hJo, hJoeq⟩ := jv_family P γ hγ n false
  obtain ⟨S, hS, hSeq⟩ := stage_family P γ hγ n
  set g : (Omega × ℝ) × ℝ → ℝ := fun q =>
    if (q.1.1, q.2) ∈ S ∧ q.1.2 ≤ q.2 then
      Real.exp (-((P.r + P.mu) * (q.2 - q.1.2))) *
        (P.mu * (P.p * Ju (q.1.1, q.2) + (1 - P.p) * Jo (q.1.1, q.2)))
    else 0 with hg
  have hgm : Measurable g := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (hS.preimage (measurable_fst.fst.prodMk measurable_snd)).inter
        (measurableSet_le measurable_fst.snd measurable_snd)
    · have hJu' : Measurable (fun q : (Omega × ℝ) × ℝ => Ju (q.1.1, q.2)) :=
        hJu.comp (measurable_fst.fst.prodMk measurable_snd)
      have hJo' : Measurable (fun q : (Omega × ℝ) × ℝ => Jo (q.1.1, q.2)) :=
        hJo.comp (measurable_fst.fst.prodMk measurable_snd)
      fun_prop
  refine ⟨fun q => ∫ v, g (q, v), hgm.stronglyMeasurable.integral_prod_right'.measurable,
    fun z t hz ha => ?_⟩
  unfold Wnp
  rw [← integral_indicator ((measurableSet_stageSet _).inter measurableSet_Ici)]
  apply integral_congr_ae
  filter_upwards [stage_ae_eq ((Gam P n γ z).stop [])] with v hv
  simp only [hg]
  have hv' : (0 < v ∧ ENNReal.ofReal v ≤ (Gam P n γ z).stop []) ↔
      v ∈ stageSet ((Gam P n γ z).stop []) := by
    have := hv; simp only [eq_iff_iff] at this; exact this
  by_cases hin : v ∈ stageSet ((Gam P n γ z).stop []) ∧ t ≤ v
  · have hS' : (z, v) ∈ S := (hSeq z v hz ha).mpr (hv'.mpr hin.1)
    have hvp := (hv'.mpr hin.1)
    rw [indicator_of_mem (show v ∈ stageSet _ ∩ Ici t from ⟨hin.1, hin.2⟩), if_pos ⟨hS', hin.2⟩,
      hJueq z v hz ha hvp.1 hvp.2, hJoeq z v hz ha hvp.1 hvp.2]
  · rw [indicator_of_notMem (show v ∉ stageSet _ ∩ Ici t from fun h => hin ⟨h.1, h.2⟩), if_neg]
    rintro ⟨hS', htv⟩
    exact hin ⟨hv'.mp ((hSeq z v hz ha).mp hS'), htv⟩

end Family

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/F4Hide.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set Filter
open scoped ENNReal

section Hide
variable (P : Params) (n : ℕ) (V : Set (Omega × ℝ))

/-- Agent history after `k` arrivals along `ω` with reporting flags `f`. -/
noncomputable def flagHist (ω : Omega) (f : ℕ → Bool) (k : ℕ) : AgentHistory :=
  (List.range k).map (fun j => (sT P ω (j + 1), (ω j).2, f j))

lemma sT_zero' (ω : Omega) : sT P ω 0 = 0 := by simp [sT]

lemma flagHist_length (ω : Omega) (f : ℕ → Bool) (k : ℕ) : (flagHist P ω f k).length = k := by
  simp [flagHist]

lemma flagHist_getD (ω : Omega) (f : ℕ → Bool) (k j : ℕ) (hj : j < k) :
    (flagHist P ω f k).getD j (0, true, true) = (sT P ω (j + 1), (ω j).2, f j) := by
  simp [flagHist, List.getD_eq_getElem?_getD, hj]

lemma hTime_flagHist (ω : Omega) (f : ℕ → Bool) (k j : ℕ) (hj : j ≤ k) :
    hTime (flagHist P ω f k) j = sT P ω j := by
  cases j with
  | zero => simp [hTime, sT_zero']
  | succ j => simp only [hTime]; rw [flagHist_getD P ω f k j (by omega)]

lemma flagHist_succ (ω : Omega) (f : ℕ → Bool) (k : ℕ) :
    flagHist P ω f (k + 1) = flagHist P ω f k ++ [(sT P ω (k + 1), (ω k).2, f k)] := by
  simp [flagHist, List.range_succ]

lemma histCode_flagHist (ω : Omega) (f : ℕ → Bool) (k : ℕ) :
    histCode P (flagHist P ω f k) = normTrunc k ω := by
  funext j
  unfold histCode normTrunc
  rw [flagHist_length]
  split_ifs with hj
  · rw [hTime_flagHist P ω f k (j + 1) (by omega), hTime_flagHist P ω f k j (by omega),
      flagHist_getD P ω f k j hj, sT_succ]
    have := P.mu_pos
    congr 1
    field_simp
    ring
  · rfl

lemma lastTime_flagHist (ω : Omega) (f : ℕ → Bool) (k : ℕ) :
    lastTime (flagHist P ω f k) = sT P ω k := by
  unfold lastTime; rw [flagHist_length, hTime_flagHist P ω f k k le_rfl]

open Classical in
/-- Reporting flags under the hiding deviation. -/
noncomputable def hFlag (ω : Omega) (j : ℕ) : Bool :=
  !(decide (j = n ∧ (ω n).2 = true ∧ (normTrunc n ω, dT P (ω n)) ∈ V))

lemma run_hide (ω : Omega) (k : ℕ) :
    run P (hideStrat P n V) ω k = (flagHist P ω (hFlag P n V ω) k, ENNReal.ofReal (sT P ω k)) := by
  induction k with
  | zero => simp [run, flagHist, sT_zero']
  | succ k ih =>
    rw [run, ih]
    simp only [ENNReal.ofReal_ne_top, if_false]
    rw [ENNReal.toReal_ofReal (sT_nonneg P ω k)]
    have hn : nextArrival P ((hideStrat P n V).effort (flagHist P ω (hFlag P n V ω) k)) (sT P ω k)
        (ω k).1 = ENNReal.ofReal (sT P ω (k + 1)) := by
      rw [sT_succ]; exact nextArrival_true P _ _
    rw [hn]
    simp only [ENNReal.ofReal_ne_top, if_false, ENNReal.toReal_ofReal (sT_nonneg P ω (k + 1))]
    have hd : sT P ω (k + 1) - sT P ω k = dT P (ω k) := by rw [sT_succ]; unfold dT; ring
    have hr : (if (ω k).2 = true then (hideStrat P n V).report (flagHist P ω (hFlag P n V ω) k)
        (sT P ω (k + 1)) else true) = hFlag P n V ω k := by
      by_cases hm : (ω k).2 = true
      · rw [if_pos hm]
        simp only [hideStrat, hFlag]
        refine congrArg (fun b => !b) ?_
        rw [decide_eq_decide, flagHist_length, histCode_flagHist, lastTime_flagHist, hd]
        by_cases hk : k = n
        · subst hk; simp [hm]
        · simp [hk]
      · rw [if_neg hm]
        simp only [Bool.not_eq_true] at hm
        unfold hFlag
        by_cases hk : k = n
        · subst hk; simp [hm]
        · simp [hk]
    rw [hr, flagHist_succ]

lemma hFlag_of_ne (ω : Omega) (j : ℕ) (hj : j ≠ n) : hFlag P n V ω j = true := by
  simp [hFlag, hj]

lemma hFlag_of_not (ω : Omega) (H : ¬((ω n).2 = true ∧ (normTrunc n ω, dT P (ω n)) ∈ V)) (j : ℕ) :
    hFlag P n V ω j = true := by
  unfold hFlag
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  exact fun h => H h.2

lemma hFlag_n (ω : Omega) (H : (ω n).2 = true ∧ (normTrunc n ω, dT P (ω n)) ∈ V) :
    hFlag P n V ω n = false := by
  simp [hFlag, H.1, H.2]

lemma flagHist_congr (ω : Omega) (f g : ℕ → Bool) (k : ℕ) (h : ∀ j < k, f j = g j) :
    flagHist P ω f k = flagHist P ω g k := by
  unfold flagHist
  refine List.map_congr_left (fun j hj => ?_)
  rw [h j (List.mem_range.mp hj)]

lemma flagHist_true (ω : Omega) (k : ℕ) : flagHist P ω (fun _ => true) k = hist P ω k := rfl

lemma sT_merge (ω : Omega) (k : ℕ) :
    sT P (mergeAt n ω) k = if k ≤ n then sT P ω k else sT P ω (k + 1) := by
  have hmu := P.mu_pos
  induction k with
  | zero => simp [sT_zero']
  | succ k ih =>
    rw [sT_succ, ih]
    rcases lt_trichotomy k n with hk | hk | hk
    · rw [if_pos hk.le, if_pos (by omega : k + 1 ≤ n), sT_succ]
      simp [mergeAt, hk]
    · subst hk
      rw [if_pos le_rfl, if_neg (by omega), sT_succ, sT_succ]
      simp only [mergeAt, lt_irrefl, if_false, if_true]
      rw [max_eq_left (add_nonneg (le_max_right _ _) (le_max_right _ _))]
      ring
    · have h1 : ¬ k < n := by omega
      have h2 : k ≠ n := by omega
      rw [if_neg (by omega), if_neg (by omega), sT_succ P ω (k + 1)]
      simp only [mergeAt, if_neg h1, if_neg h2]

lemma sT_merge_ge (ω : Omega) (k : ℕ) : sT P ω k ≤ sT P (mergeAt n ω) k := by
  rw [sT_merge]
  split_ifs
  · exact le_rfl
  · exact sT_mono P ω (Nat.le_succ k)

lemma merge_good (ω : Omega) (hω : IsGood P ω) : IsGood P (mergeAt n ω) := by
  refine ⟨fun k => ?_, tendsto_atTop_mono (sT_merge_ge P n ω) hω.2⟩
  unfold mergeAt
  split_ifs with h1 h2
  · exact hω.1 k
  · exact add_pos_of_pos_of_nonneg (lt_max_of_lt_left (hω.1 n)) (le_max_right _ _)
  · exact hω.1 (k + 1)

lemma pub_merge_le (ω : Omega) (k : ℕ) (hk : k ≤ n) : pub P (mergeAt n ω) k = pub P ω k := by
  unfold pub
  refine List.map_congr_left (fun j hj => ?_)
  have hj' := List.mem_range.mp hj
  rw [sT_merge, if_pos (by omega)]
  simp [mergeAt, (by omega : j < n)]

lemma pub_hide_le (ω : Omega) (k : ℕ) (hk : k ≤ n) :
    publicPart (flagHist P ω (hFlag P n V ω) k) = pub P ω k := by
  rw [flagHist_congr P ω _ (fun _ => true) k (fun j hj => hFlag_of_ne P n V ω j (by omega)),
    flagHist_true, publicPart_hist]

lemma pub_hide_not (ω : Omega) (H : ¬((ω n).2 = true ∧ (normTrunc n ω, dT P (ω n)) ∈ V))
    (k : ℕ) : flagHist P ω (hFlag P n V ω) k = hist P ω k := by
  rw [flagHist_congr P ω _ (fun _ => true) k (fun j _ => hFlag_of_not P n V ω H j), flagHist_true]

lemma pub_hide_gt (ω : Omega) (H : (ω n).2 = true ∧ (normTrunc n ω, dT P (ω n)) ∈ V) (m : ℕ) :
    publicPart (flagHist P ω (hFlag P n V ω) (n + 1 + m)) = pub P (mergeAt n ω) (n + m) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero]
    rw [flagHist_succ, publicPart_append, pub_hide_le P n V ω n le_rfl,
      hFlag_n P n V ω H, pub_merge_le P n ω n le_rfl]
    simp [publicPart, H.1]
  | succ m ih =>
    rw [(by omega : n + 1 + (m + 1) = (n + 1 + m) + 1), flagHist_succ, publicPart_append, ih,
      (by omega : n + (m + 1) = (n + m) + 1), pub_succ, hFlag_of_ne P n V ω _ (by omega),
      sT_merge, if_neg (by omega)]
    simp only [publicPart, List.filter_cons, Bool.or_true, if_true, List.filter_nil, List.map_cons,
      List.map_nil]
    have e2 : (mergeAt n ω (n + m)).2 = (ω (n + 1 + m)).2 := by
      rcases m with _ | m
      · simp [mergeAt]
      · have h1 : ¬ n + (m + 1) < n := by omega
        have h2 : n + (m + 1) ≠ n := by omega
        simp only [mergeAt, if_neg h1, if_neg h2]
        congr 2
        omega
    rw [e2]
    congr 4
    omega

lemma pub_hide_ge (ω : Omega) (H : (ω n).2 = true ∧ (normTrunc n ω, dT P (ω n)) ∈ V) (k : ℕ)
    (hk : n ≤ k) :
    publicPart (flagHist P ω (hFlag P n V ω) (k + 1)) = pub P (mergeAt n ω) k := by
  have := pub_hide_gt P n V ω H (k - n)
  rwa [show n + 1 + (k - n) = k + 1 by omega, show n + (k - n) = k by omega] at this

lemma iInf_merge {α : Type*} [CompleteLattice α] (a b : ℕ → α) (n : ℕ)
    (h1 : ∀ k < n, a k = b k) (h2 : b n = a n ⊓ a (n + 1)) (h3 : ∀ k, n < k → a (k + 1) = b k) :
    ⨅ k, a k = ⨅ k, b k := by
  apply le_antisymm
  · refine le_iInf (fun k => ?_)
    rcases lt_trichotomy k n with hk | hk | hk
    · exact iInf_le_of_le k (h1 k hk).le
    · subst hk; rw [h2]; exact le_inf (iInf_le _ k) (iInf_le _ (k + 1))
    · exact iInf_le_of_le (k + 1) (h3 k hk).le
  · refine le_iInf (fun k => ?_)
    rcases lt_trichotomy k n with hk | hk | hk
    · exact iInf_le_of_le k (h1 k hk).ge
    · subst hk; exact iInf_le_of_le k (h2 ▸ inf_le_left)
    · rcases Nat.exists_eq_add_of_lt hk with ⟨m, rfl⟩
      rcases m with _ | m
      · exact iInf_le_of_le n (h2 ▸ inf_le_right)
      · exact iInf_le_of_le (n + m + 1) (by rw [← h3 _ (by omega), show n + (m + 1) + 1 = n + m + 1 + 1 by omega])

lemma term_merge (s X Y Z : ℝ≥0∞) (hXY : X ≤ Y) (hYZ : Y ≤ Z) :
    (⨅ (_ : s < Z), max X s) = (⨅ (_ : s < Y), max X s) ⊓ (⨅ (_ : s < Z), max Y s) := by
  by_cases h1 : s < Y
  · have h2 : s < Z := lt_of_lt_of_le h1 hYZ
    simp only [iInf_pos h1, iInf_pos h2]
    exact (inf_eq_left.mpr (max_le_max hXY le_rfl)).symm
  · by_cases h2 : s < Z
    · push Not at h1
      simp only [iInf_pos h2, iInf_neg (not_lt.mpr h1), top_inf_eq]
      rw [max_eq_right (hXY.trans h1), max_eq_right h1]
    · simp only [iInf_neg h2, iInf_neg h1, inf_top_eq]

lemma termTime_hide_merge (γ : Contract) (ω : Omega)
    (H : (ω n).2 = true ∧ (normTrunc n ω, dT P (ω n)) ∈ V) :
    termTime P γ (hideStrat P n V) ω = termTime P γ sbar (mergeAt n ω) := by
  unfold termTime
  simp only [run_hide, run_sbar, publicPart_hist]
  apply iInf_merge _ _ n
  · intro k hk
    rw [pub_hide_le P n V ω k hk.le, pub_merge_le P n ω k hk.le, sT_merge, sT_merge,
      if_pos hk.le, if_pos (by omega : k + 1 ≤ n)]
  · rw [pub_hide_le P n V ω n le_rfl, pub_hide_ge P n V ω H n le_rfl, pub_merge_le P n ω n le_rfl,
      sT_merge, sT_merge, if_pos le_rfl, if_neg (by omega)]
    exact term_merge _ _ _ _ (ENNReal.ofReal_le_ofReal (sT_mono P ω (Nat.le_succ n)))
      (ENNReal.ofReal_le_ofReal (sT_mono P ω (Nat.le_succ (n + 1))))
  · intro k hk
    rw [pub_hide_ge P n V ω H k hk.le, sT_merge, sT_merge, if_neg (by omega), if_neg (by omega)]

lemma numArrivals_hide (ω : Omega) (t : ℝ) :
    numArrivals P (hideStrat P n V) ω t = numArrivals P sbar ω t := by
  unfold numArrivals
  simp only [run_hide, run_sbar]

lemma lt_numArrivals_iff (ω : Omega) (hω : IsGood P ω) (t : ℝ) (ht : 0 ≤ t) (j : ℕ) :
    j < numArrivals P sbar ω t ↔ sT P ω (j + 1) ≤ t := by
  rw [numArrivals_sbar P ω hω t ht]
  exact lt_firstAfter_iff _ (sT_succ_strictMono P ω hω) _ t j

lemma payPath_hide_merge (γ : Contract) (ω : Omega) (hω : IsGood P ω)
    (H : (ω n).2 = true ∧ (normTrunc n ω, dT P (ω n)) ∈ V) :
    payPath P γ (hideStrat P n V) ω = payPath P γ sbar (mergeAt n ω) := by
  funext t
  unfold payPath
  split_ifs with ht
  · rfl
  push Not at ht
  rw [numArrivals_hide, run_hide, run_sbar, publicPart_hist]
  set N := numArrivals P sbar ω t with hNdef
  set N' := numArrivals P sbar (mergeAt n ω) t with hN'def
  have hN := lt_numArrivals_iff P ω hω t ht
  have hN' := lt_numArrivals_iff P (mergeAt n ω) (merge_good P n ω hω) t ht
  have key : ∀ j, j < N' ↔ (if j < n then j < N else j + 1 < N) := by
    intro j
    rw [hN', sT_merge]
    by_cases hj : j < n
    · rw [if_pos (by omega : j + 1 ≤ n), if_pos hj, hN]
    · rw [if_neg (by omega : ¬ j + 1 ≤ n), if_neg hj, hN (j + 1)]
  by_cases hNn : N ≤ n
  · have : N' = N := by
      refine eq_of_forall_lt_iff (fun j => ?_)
      rw [key]
      split_ifs <;> omega
    rw [this, pub_hide_le P n V ω N hNn, pub_merge_le P n ω N hNn]
  · have : N' + 1 = N := by
      refine eq_of_forall_lt_iff (fun j => ?_)
      rcases j with _ | j
      · have := (key 0)
        split_ifs at this <;> omega
      · have := key j
        split_ifs at this <;> omega
    rw [← this, pub_hide_ge P n V ω H N' (by omega)]

lemma discPayment_congr (γ : Contract) (σ σ' : Strategy) (ω ω' : Omega)
    (h1 : payPath P γ σ ω = payPath P γ σ' ω') (h2 : termTime P γ σ ω = termTime P γ σ' ω') :
    discPayment P γ σ ω = discPayment P γ σ' ω' := by
  unfold discPayment
  rw [h2]
  generalize payPath P γ σ ω = f at h1 ⊢
  subst h1
  rfl

lemma arrival_hide (ω : Omega) (k : ℕ) :
    arrival P (hideStrat P n V) ω k = some (sT P ω (k + 1), (ω k).2, hFlag P n V ω k) := by
  unfold arrival
  rw [run_hide]
  simp [flagHist]

lemma shirk_hide (γ : Contract) (ω : Omega) : shirkBenefit P γ (hideStrat P n V) ω = 0 := by
  unfold shirkBenefit effortAt
  simp [hideStrat]

lemma divertedCash_hide_pos (γ : Contract) (ω : Omega)
    (H : (ω n).2 = true ∧ (normTrunc n ω, dT P (ω n)) ∈ V) :
    divertedCash P γ (hideStrat P n V) ω =
      if ENNReal.ofReal (sT P ω (n + 1)) ≤ termTime P γ (hideStrat P n V) ω then
        ENNReal.ofReal (Real.exp (-(P.r * sT P ω (n + 1))) * P.Ru) else 0 := by
  unfold divertedCash
  rw [tsum_eq_single n]
  · simp only [arrival_hide, hFlag_n P n V ω H, H.1, and_true]
  · intro k hk
    simp [arrival_hide, hFlag_of_ne P n V ω k hk]

lemma divertedCash_hide_neg (γ : Contract) (ω : Omega)
    (H : ¬((ω n).2 = true ∧ (normTrunc n ω, dT P (ω n)) ∈ V)) :
    divertedCash P γ (hideStrat P n V) ω = 0 := by
  unfold divertedCash
  simp [arrival_hide, hFlag_of_not P n V ω H]

end Hide
end DoubleMoralHazard.Baseline

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set
open scoped ENNReal

open Classical

/-- Hiding the `(n+1)`-st arrival produces the same public record as `sbar` on the merged path. -/
theorem payoff_hide (P : Params) (γ : Contract) (n : ℕ) (V : Set (Omega × ℝ)) (ω : Omega)
    (hω : IsGood P ω) :
    payoff P γ (hideStrat P n V) ω =
      if (ω n).2 = true ∧ (normTrunc n ω, dT P (ω n)) ∈ V then
        (if ENNReal.ofReal (sT P ω (n + 1)) ≤ termTime P γ sbar (mergeAt n ω) then
          ENNReal.ofReal (Real.exp (-(P.r * sT P ω (n + 1))) * P.Ru) else 0) +
        discPayment P γ sbar (mergeAt n ω)
      else discPayment P γ sbar ω := by
  unfold payoff
  rw [shirk_hide, add_zero]
  by_cases H : (ω n).2 = true ∧ (normTrunc n ω, dT P (ω n)) ∈ V
  · rw [if_pos H, divertedCash_hide_pos P n V γ ω H, termTime_hide_merge P n V γ ω H,
      discPayment_congr P γ _ _ _ _ (payPath_hide_merge P n V γ ω hω H)
        (termTime_hide_merge P n V γ ω H)]
  · rw [if_neg H, divertedCash_hide_neg P n V γ ω H, zero_add]
    have hrun : ∀ k, run P (hideStrat P n V) ω k = run P sbar ω k := fun k => by
      rw [run_hide, run_sbar, pub_hide_not P n V ω H]
    apply discPayment_congr
    · funext t
      simp only [payPath, numArrivals, hrun]
    · simp only [termTime, hrun]

theorem hideStrat_measurable (P : Params) (n : ℕ) (V : Set (Omega × ℝ))
    (hV : MeasurableSet V) : IsMeasurableStrategy P (hideStrat P n V) := by
  have hnorm : Measurable (normTrunc n) := by
    refine measurable_pi_lambda _ (fun k => ?_)
    by_cases hk : k < n
    · simp only [normTrunc, if_pos hk]
      exact ((measurable_pi_apply k).fst.max measurable_const).prodMk (measurable_pi_apply k).snd
    · simp only [normTrunc, if_neg hk]
      exact measurable_const
  have hg : Measurable (fun ω : Omega => (normTrunc n ω, dT P (ω n))) :=
    hnorm.prodMk (((measurable_pi_apply n).fst.max measurable_const).div_const _)
  refine ⟨fun h => measurable_const, ?_, fun k => ⟨?_, ?_⟩⟩
  · have : (fun q : Omega × ℝ => effortAt P (hideStrat P n V) q.1 q.2) = fun _ => true := rfl
    rw [this]
    exact measurable_const
  · simp only [run_hide]
    exact ENNReal.measurable_ofReal.comp (measurable_sT P k)
  · have hS : MeasurableSet {ω : Omega | (ω k).2 = true ∧ k = n ∧
        (normTrunc n ω, dT P (ω n)) ∈ V} :=
      ((measurable_pi_apply k).snd (measurableSet_singleton true)).inter
        ((MeasurableSet.const (k = n)).inter (hg hV))
    have : (fun ω => observedFlag P (hideStrat P n V) ω k) = fun ω =>
        if (ω k).2 = true ∧ k = n ∧ (normTrunc n ω, dT P (ω n)) ∈ V then false else true := by
      funext ω
      simp only [observedFlag, arrival_hide, Option.map_some, Option.getD_some, hFlag]
      by_cases hk : k = n
      · subst hk
        cases (ω k).2 <;> simp
      · simp [hk]
    rw [this]
    exact Measurable.ite hS measurable_const measurable_const

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/F4S0Hide.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set Filter Topology
open scoped ENNReal

lemma s0h_cons_zero (y : ℝ × Bool) (ω : Omega) : consΩ y ω 0 = y := rfl

lemma s0h_mu_dT (P : Params) (y : ℝ × Bool) (hy : 0 < y.1) : (P.mu * dT P y, y.2) = y := by
  unfold dT
  rw [max_eq_left hy.le, mul_div_cancel₀ _ P.mu_pos.ne']

lemma s0h_merge_cons (y y' : ℝ × Bool) (ω : Omega) :
    mergeAt 0 (consΩ y (consΩ y' ω)) = consΩ (max y.1 0 + max y'.1 0, y'.2) ω := by
  funext k
  cases k with
  | zero => simp only [mergeAt, lt_irrefl, if_false, if_true]; rfl
  | succ k => simp [mergeAt]; rfl

lemma s0h_dT_add (P : Params) (y y' : ℝ × Bool) :
    dT P (max y.1 0 + max y'.1 0, y'.2) = dT P y + dT P y' := by
  unfold dT
  rw [max_eq_left (add_nonneg (le_max_right _ _) (le_max_right _ _)), add_div]

lemma s0h_measurable_merge : Measurable (mergeAt 0) := by
  rw [measurable_pi_iff]
  intro k
  cases k with
  | zero =>
    simp only [mergeAt, Nat.not_lt_zero, if_false, if_true]
    exact ((((measurable_pi_apply 0).fst).max measurable_const).add
      (((measurable_pi_apply 1).fst).max measurable_const)).prodMk (measurable_pi_apply 1).snd
  | succ k =>
    simp only [mergeAt, Nat.not_lt_zero, if_false, Nat.succ_ne_zero]
    exact measurable_pi_apply _

lemma s0h_measurableSet_cond (P : Params) (B : Set ℝ) (hB : MeasurableSet B) :
    MeasurableSet {x : Omega | (x 0).2 = true ∧ dT P (x 0) ∈ B} := by
  have h1 : MeasurableSet {x : Omega | (x 0).2 = true} :=
    ((measurable_pi_apply 0).snd) (measurableSet_singleton true)
  exact h1.inter (((measurable_dT P).comp (measurable_pi_apply 0)) hB)

/-- Lower bound of the no-payment promise by the expected discounted continuation. -/
lemma s0h_W (P : Params) (Γ : Contract) (t : ℝ) :
    ENNReal.ofReal (Real.exp (-(P.r * t))) *
      ENNReal.ofReal (Wnp P (Γ.stop []) (Jv P Γ true) (Jv P Γ false) t) ≤
    ∫⁻ s in Ioi 0, ENNReal.ofReal (P.mu * Real.exp (-(P.mu * s))) *
      (ENNReal.ofReal P.p * (if ENNReal.ofReal (t + s) ≤ Γ.stop [] then
          ENNReal.ofReal (Real.exp (-(P.r * (t + s)))) * EPay P (shiftC Γ (t + s, true)) else 0) +
        ENNReal.ofReal (1 - P.p) * (if ENNReal.ofReal (t + s) ≤ Γ.stop [] then
          ENNReal.ofReal (Real.exp (-(P.r * (t + s)))) * EPay P (shiftC Γ (t + s, false)) else 0)) := by
  have hmu := P.mu_pos
  have hp := P.p_pos
  have hp1 := P.p_lt_one
  set θ := Γ.stop [] with hθ
  set H : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (P.mu * Real.exp (-(P.mu * (v - t)))) *
      (ENNReal.ofReal P.p * (if ENNReal.ofReal v ≤ θ then
          ENNReal.ofReal (Real.exp (-(P.r * v))) * EPay P (shiftC Γ (v, true)) else 0) +
        ENNReal.ofReal (1 - P.p) * (if ENNReal.ofReal v ≤ θ then
          ENNReal.ofReal (Real.exp (-(P.r * v))) * EPay P (shiftC Γ (v, false)) else 0)) with hH
  have hRHS : (∫⁻ s in Ioi 0, ENNReal.ofReal (P.mu * Real.exp (-(P.mu * s))) *
      (ENNReal.ofReal P.p * (if ENNReal.ofReal (t + s) ≤ θ then
          ENNReal.ofReal (Real.exp (-(P.r * (t + s)))) * EPay P (shiftC Γ (t + s, true)) else 0) +
        ENNReal.ofReal (1 - P.p) * (if ENNReal.ofReal (t + s) ≤ θ then
          ENNReal.ofReal (Real.exp (-(P.r * (t + s)))) * EPay P (shiftC Γ (t + s, false)) else 0)))
      = ∫⁻ v in Ioi t, H v := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    conv_rhs => rw [← lintegral_add_right_eq_self (μ := volume) _ t]
    refine lintegral_congr (fun s => ?_)
    by_cases hs : 0 < s
    · rw [indicator_of_mem (show s ∈ Ioi (0:ℝ) from hs),
        indicator_of_mem (show s + t ∈ Ioi t from by simp only [mem_Ioi]; linarith)]
      simp only [hH, show s + t - t = s by ring, show t + s = s + t by ring]
    · rw [indicator_of_notMem (show s ∉ Ioi (0:ℝ) from hs),
        indicator_of_notMem (show s + t ∉ Ioi t from by simp only [mem_Ioi]; intro h; exact hs (by linarith))]
  rw [hRHS]
  unfold Wnp
  set g : ℝ → ℝ := fun v => Real.exp (-((P.r + P.mu) * (v - t))) *
    (P.mu * (P.p * Jv P Γ true v + (1 - P.p) * Jv P Γ false v)) with hg
  by_cases hi : IntegrableOn g (stageSet θ ∩ Ici t)
  · calc ENNReal.ofReal (Real.exp (-(P.r * t))) * ENNReal.ofReal (∫ v in stageSet θ ∩ Ici t, g v)
        ≤ ENNReal.ofReal (Real.exp (-(P.r * t))) * ∫⁻ v in stageSet θ ∩ Ici t, ENNReal.ofReal (g v) :=
          by
            gcongr
            refine (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun v => ?_)).le
            exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hmu.le (add_nonneg
              (mul_nonneg hp.le ENNReal.toReal_nonneg) (mul_nonneg (by linarith) ENNReal.toReal_nonneg)))
      _ = ∫⁻ v in stageSet θ ∩ Ici t, ENNReal.ofReal (Real.exp (-(P.r * t))) * ENNReal.ofReal (g v) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ v in stageSet θ ∩ Ici t, H v := by
          rw [← lintegral_indicator ((measurableSet_stageSet θ).inter measurableSet_Ici),
            ← lintegral_indicator ((measurableSet_stageSet θ).inter measurableSet_Ici)]
          refine lintegral_mono (fun v => ?_)
          by_cases hv : v ∈ stageSet θ ∩ Ici t
          · rw [indicator_of_mem hv, indicator_of_mem hv]
            obtain ⟨⟨hv0, hvθ⟩, hvt⟩ := hv
            have hvt' : t ≤ v := hvt
            simp only [hH, if_pos hvθ.le]
            have hJu : 0 ≤ Jv P Γ true v := ENNReal.toReal_nonneg
            have hJo : 0 ≤ Jv P Γ false v := ENNReal.toReal_nonneg
            have hE : Real.exp (-(P.r * t)) * Real.exp (-((P.r + P.mu) * (v - t))) =
                Real.exp (-(P.mu * (v - t))) * Real.exp (-(P.r * v)) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            have hreal : Real.exp (-(P.r * t)) * g v =
                (P.mu * Real.exp (-(P.mu * (v - t)))) *
                  (P.p * (Real.exp (-(P.r * v)) * Jv P Γ true v) +
                    (1 - P.p) * (Real.exp (-(P.r * v)) * Jv P Γ false v)) := by
              simp only [hg]
              rw [show Real.exp (-(P.r * t)) * (Real.exp (-((P.r + P.mu) * (v - t))) *
                  (P.mu * (P.p * Jv P Γ true v + (1 - P.p) * Jv P Γ false v))) =
                (Real.exp (-(P.r * t)) * Real.exp (-((P.r + P.mu) * (v - t)))) *
                  (P.mu * (P.p * Jv P Γ true v + (1 - P.p) * Jv P Γ false v)) by ring, hE]
              ring
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hreal]
            rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ P.mu * Real.exp (-(P.mu * (v - t))) by positivity)]
            rw [ENNReal.ofReal_add (mul_nonneg hp.le (mul_nonneg (Real.exp_pos _).le hJu))
              (mul_nonneg (by linarith) (mul_nonneg (Real.exp_pos _).le hJo))]
            rw [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_mul (show (0:ℝ) ≤ 1 - P.p by linarith),
              ENNReal.ofReal_mul (Real.exp_pos (-(P.r * v))).le,
              ENNReal.ofReal_mul (Real.exp_pos (-(P.r * v))).le]
            gcongr
            · exact ENNReal.ofReal_toReal_le
            · exact ENNReal.ofReal_toReal_le
          · rw [indicator_of_notMem hv]; exact bot_le
      _ ≤ ∫⁻ v in Ici t, H v := lintegral_mono_set inter_subset_right
      _ = ∫⁻ v in Ioi t, H v := setLIntegral_congr Ioi_ae_eq_Ici.symm
  · rw [integral_undef hi, ENNReal.ofReal_zero, mul_zero]
    exact bot_le

open Classical

/-- Expected discounted payments when the first event is `(t, m)`. -/
lemma s0h_first (P : Params) (Γ : Contract) (hT : TreeOK P Γ) (t : ℝ) (ht : 0 < t) (m : Bool) :
    ∫⁻ ω, discPayment P Γ sbar (consΩ (P.mu * t, m) ω) ∂(law P) =
      stagePay P Γ t + (if ENNReal.ofReal t ≤ Γ.stop [] then
        ENNReal.ofReal (Real.exp (-(P.r * t))) * EPay P (shiftC Γ (t, m)) else 0) := by
  have hy : 0 < (P.mu * t, m).1 := mul_pos P.mu_pos ht
  have hdy : dT P (P.mu * t, m) = t := rec_dT_mul P t ht m
  have h1 : ∀ᵐ ω ∂(law P), discPayment P Γ sbar (consΩ (P.mu * t, m) ω) =
      stagePay P Γ t + (if ENNReal.ofReal t ≤ Γ.stop [] then
        ENNReal.ofReal (Real.exp (-(P.r * t))) * discPayment P (shiftC Γ (t, m)) sbar ω else 0) := by
    filter_upwards [ae_good P] with ω hω
    rw [disc_cons_gen P Γ _ hy ω hω (hT.1 _ (isGood_cons P _ ω hy hω)), hdy]
  rw [lintegral_congr_ae h1, lintegral_add_left measurable_const, lintegral_const, measure_univ,
    mul_one]
  split_ifs
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl
  · simp

/-- Lower bound for the expected payoff of hiding a first `u`-event at time `t ∈ B`. -/
lemma s0h_R_lower (P : Params) (Γ : Contract) (hT : TreeOK P Γ) (B : Set ℝ) (t : ℝ) (ht : 0 < t)
    (htB : t ∈ B) (g : Omega → ℝ≥0∞) (hg : Measurable g)
    (hfg : ∀ ω, IsGood P ω → (if (consΩ (P.mu * t, true) ω 0).2 = true ∧
        dT P (consΩ (P.mu * t, true) ω 0) ∈ B then
        (if ENNReal.ofReal (dT P (consΩ (P.mu * t, true) ω 0)) ≤
            termTime P Γ sbar (mergeAt 0 (consΩ (P.mu * t, true) ω)) then
          ENNReal.ofReal (Real.exp (-(P.r * dT P (consΩ (P.mu * t, true) ω 0))) * P.Ru) else 0) +
        discPayment P Γ sbar (mergeAt 0 (consΩ (P.mu * t, true) ω)) else 0) = g ω) :
    (if ENNReal.ofReal t < Γ.stop [] then ENNReal.ofReal (Real.exp (-(P.r * t)) * P.Ru) else 0) +
      stagePay P Γ t +
      ∫⁻ s in Ioi 0, ENNReal.ofReal (P.mu * Real.exp (-(P.mu * s))) *
        (ENNReal.ofReal P.p * (if ENNReal.ofReal (t + s) ≤ Γ.stop [] then
            ENNReal.ofReal (Real.exp (-(P.r * (t + s)))) * EPay P (shiftC Γ (t + s, true)) else 0) +
          ENNReal.ofReal (1 - P.p) * (if ENNReal.ofReal (t + s) ≤ Γ.stop [] then
            ENNReal.ofReal (Real.exp (-(P.r * (t + s)))) * EPay P (shiftC Γ (t + s, false)) else 0))
    ≤ ∫⁻ ω, (if (consΩ (P.mu * t, true) ω 0).2 = true ∧
        dT P (consΩ (P.mu * t, true) ω 0) ∈ B then
        (if ENNReal.ofReal (dT P (consΩ (P.mu * t, true) ω 0)) ≤
            termTime P Γ sbar (mergeAt 0 (consΩ (P.mu * t, true) ω)) then
          ENNReal.ofReal (Real.exp (-(P.r * dT P (consΩ (P.mu * t, true) ω 0))) * P.Ru) else 0) +
        discPayment P Γ sbar (mergeAt 0 (consΩ (P.mu * t, true) ω)) else 0) ∂(law P) := by
  set θ := Γ.stop [] with hθ
  set y : ℝ × Bool := (P.mu * t, true) with hydef
  have hy : 0 < y.1 := mul_pos P.mu_pos ht
  have hdy : dT P y = t := rec_dT_mul P t ht true
  choose R C D hR hC hD heq using fun m => rec_shift_mods P Γ hT m
  set base : ℝ≥0∞ := (if ENNReal.ofReal t < θ then ENNReal.ofReal (Real.exp (-(P.r * t)) * P.Ru)
    else 0) + stagePay P Γ t with hbase
  set Ψ : ℝ → Bool → ℝ≥0∞ := fun s m => if ENNReal.ofReal (t + s) ≤ θ then
    ENNReal.ofReal (Real.exp (-(P.r * (t + s)))) * EPay P (shiftC Γ (t + s, m)) else 0 with hΨ
  set Ψ' : ℝ → Bool → ℝ≥0∞ := fun s m => if ENNReal.ofReal (t + s) ≤ θ then
    ENNReal.ofReal (Real.exp (-(P.r * (t + s)))) * D m (t + s) else 0 with hΨ'
  have hΨ'm : ∀ m, Measurable (fun s => Ψ' s m) := fun m =>
    Measurable.ite (measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_const_add t))
      measurable_const) (((measurable_expneg' P.r).comp (measurable_const_add t)).mul
        ((hD m).comp (measurable_const_add t))) measurable_const
  have hΨeq : ∀ s, 0 < s → ∀ m, Ψ s m = Ψ' s m := by
    intro s hs m
    simp only [hΨ, hΨ']
    split_ifs with h
    · rw [(heq m (t + s) (by linarith) h).2.2]
    · rfl
  have hst := rec_step_time P (fun y' => Ψ (dT P y') y'.2) Ψ Ψ' hΨ'm hΨeq (fun y' _ => rfl)
  beta_reduce at hst
  -- the left side as an integral over the second event
  have hL : base + ∫⁻ s in Ioi 0, ENNReal.ofReal (P.mu * Real.exp (-(P.mu * s))) *
      (ENNReal.ofReal P.p * Ψ s true + ENNReal.ofReal (1 - P.p) * Ψ s false) =
      ∫⁻ y', (base + Ψ (dT P y') y'.2) ∂(stepLaw P) := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hst]
  simp only [hΨ] at hL
  rw [hL]
  rw [rec_first_step P _ g hg hfg]
  apply lintegral_mono_ae
  filter_upwards [rec_ae_step_pos P] with y' hy'
  -- inner integral over the remaining path
  have hinner : ∀ᵐ ω ∂(law P), base + (if ENNReal.ofReal (t + dT P y') ≤ θ then
      ENNReal.ofReal (Real.exp (-(P.r * (t + dT P y')))) *
        discPayment P (shiftC Γ (t + dT P y', y'.2)) sbar ω else 0) ≤
      (if (consΩ y (consΩ y' ω) 0).2 = true ∧ dT P (consΩ y (consΩ y' ω) 0) ∈ B then
        (if ENNReal.ofReal (dT P (consΩ y (consΩ y' ω) 0)) ≤
            termTime P Γ sbar (mergeAt 0 (consΩ y (consΩ y' ω))) then
          ENNReal.ofReal (Real.exp (-(P.r * dT P (consΩ y (consΩ y' ω) 0))) * P.Ru) else 0) +
        discPayment P Γ sbar (mergeAt 0 (consΩ y (consΩ y' ω))) else 0) := by
    filter_upwards [ae_good P] with ω hω
    simp only [s0h_cons_zero, hdy, s0h_merge_cons]
    rw [if_pos (show y.2 = true ∧ t ∈ B from ⟨rfl, htB⟩)]
    set yh : ℝ × Bool := (max y.1 0 + max y'.1 0, y'.2) with hyh
    have hyh0 : 0 < yh.1 := by
      simp only [hyh]; exact add_pos_of_pos_of_nonneg (lt_max_of_lt_left hy) (le_max_right _ _)
    have hdyh : dT P yh = t + dT P y' := by rw [hyh, s0h_dT_add, hdy]
    have hm := hT.1 _ (isGood_cons P yh ω hyh0 hω)
    rw [disc_cons_gen P Γ yh hyh0 ω hω hm, hdyh]
    have hsp : stagePay P Γ t ≤ stagePay P Γ (t + dT P y') := by
      have := (mono_shift_of_mono P Γ yh hyh0 ω hω hm).2
      rw [hdyh] at this
      exact stagePay_mono P Γ t _ (le_add_of_nonneg_right (dT_nonneg P y')) this
    have hRu : (if ENNReal.ofReal t < θ then ENNReal.ofReal (Real.exp (-(P.r * t)) * P.Ru) else 0) ≤
        (if ENNReal.ofReal t ≤ termTime P Γ sbar (consΩ yh ω) then
          ENNReal.ofReal (Real.exp (-(P.r * t)) * P.Ru) else 0) := by
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        rw [termTime_cons_gen P Γ yh ω hω, hdyh]
        split_ifs with h3
        · exact h1.le
        · exact le_trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (dT_nonneg P y')))
            le_self_add
      · exact bot_le
      · exact le_rfl
    rw [hbase, add_assoc]
    gcongr
  refine le_trans ?_ (lintegral_mono_ae hinner)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  split_ifs
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl
  · simp

/-- Almost every first-stage `u`-continuation has finite expected payments. -/
lemma s0h_fin (P : Params) (Γ : Contract) (hT : TreeOK P Γ) (hfin : EPay P Γ ≠ ⊤) :
    ∀ᵐ t ∂volume, t ∈ stageSet (Γ.stop []) → EPay P (shiftC Γ (t, true)) ≠ ⊤ := by
  have hle := EPay_rec_ge P Γ hT
  obtain ⟨-, -, hu⟩ := aemeas_shift P Γ hT true
  obtain ⟨-, -, ho⟩ := aemeas_shift P Γ hT false
  have hmeas : AEMeasurable (fun t => ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) *
      (ENNReal.ofReal P.p * EPay P (shiftC Γ (t, true)) +
        ENNReal.ofReal (1 - P.p) * EPay P (shiftC Γ (t, false))))
      (volume.restrict (stageSet (Γ.stop []))) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable fun t : ℝ =>
      P.mu * Real.exp (-((P.r + P.mu) * t)))).aemeasurable.mul
      ((hu.const_mul _).add (ho.const_mul _))
  have hlt := ae_lt_top' hmeas (ne_top_of_le_ne_top hfin hle)
  rw [← ae_restrict_iff' (measurableSet_stageSet _)]
  filter_upwards [hlt] with t ht htop
  apply (lt_irrefl (⊤ : ℝ≥0∞))
  have hc : ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by have := P.mu_pos; positivity)).ne'
  have hp : ENNReal.ofReal P.p ≠ 0 := (ENNReal.ofReal_pos.mpr P.p_pos).ne'
  rw [htop, ENNReal.mul_top hp, top_add, ENNReal.mul_top hc] at ht
  exact ht

/-- Hiding a `u`-arrival at a time `t ∈ B` of the first stage is worth `Rᵘ + W'(t)` to the agent,
against `Jᵘ(t)` when reporting it. -/
theorem stage0_hide (P : Params) (Γ : Contract) (hT : TreeOK P Γ) (hfin : EPay P Γ ≠ ⊤)
    (B : Set ℝ) (hB : MeasurableSet B) :
    (∫⁻ ω, (if (ω 0).2 = true ∧ dT P (ω 0) ∈ B then discPayment P Γ sbar ω else 0) ∂(law P)) +
      ∫⁻ t in B ∩ stageSet (Γ.stop []),
        ENNReal.ofReal (P.mu * P.p * Real.exp (-((P.r + P.mu) * t))) *
          ENNReal.ofReal (P.Ru + Wnp P (Γ.stop []) (Jv P Γ true) (Jv P Γ false) t)
    ≤ (∫⁻ ω, (if (ω 0).2 = true ∧ dT P (ω 0) ∈ B then
          (if ENNReal.ofReal (dT P (ω 0)) ≤ termTime P Γ sbar (mergeAt 0 ω) then
            ENNReal.ofReal (Real.exp (-(P.r * dT P (ω 0))) * P.Ru) else 0) +
          discPayment P Γ sbar (mergeAt 0 ω) else 0) ∂(law P)) +
      ∫⁻ t in B ∩ stageSet (Γ.stop []),
        ENNReal.ofReal (P.mu * P.p * Real.exp (-((P.r + P.mu) * t))) *
          ENNReal.ofReal (Jv P Γ true t) := by
  have hmu := P.mu_pos
  have hp := P.p_pos
  have hp1 := P.p_lt_one
  obtain ⟨-, ⟨τ', hτm, hτ'⟩, -⟩ := id hT
  obtain ⟨D0, hD0m, hD0⟩ := disc_ae_eq_of_treeOK P Γ hT
  have hC := s0h_measurableSet_cond P B hB
  have hd : Measurable (fun x : Omega => dT P (x 0)) :=
    (measurable_dT P).comp (measurable_pi_apply 0)
  set fA : Omega → ℝ≥0∞ := fun ω =>
    if (ω 0).2 = true ∧ dT P (ω 0) ∈ B then discPayment P Γ sbar ω else 0 with hfAdef
  set fR : Omega → ℝ≥0∞ := fun ω => if (ω 0).2 = true ∧ dT P (ω 0) ∈ B then
      (if ENNReal.ofReal (dT P (ω 0)) ≤ termTime P Γ sbar (mergeAt 0 ω) then
        ENNReal.ofReal (Real.exp (-(P.r * dT P (ω 0))) * P.Ru) else 0) +
      discPayment P Γ sbar (mergeAt 0 ω) else 0 with hfRdef
  set gA : Omega → ℝ≥0∞ := fun x => if (x 0).2 = true ∧ dT P (x 0) ∈ B then D0 x else 0 with hgAdef
  have hgA : Measurable gA := Measurable.ite hC hD0m measurable_const
  set gR : Omega → ℝ≥0∞ := fun x => if (x 0).2 = true ∧ dT P (x 0) ∈ B then
      (if ENNReal.ofReal (dT P (x 0)) ≤ τ' (mergeAt 0 x) then
        ENNReal.ofReal (Real.exp (-(P.r * dT P (x 0))) * P.Ru) else 0) + D0 (mergeAt 0 x)
      else 0 with hgRdef
  have hgR : Measurable gR := by
    refine Measurable.ite hC (Measurable.add (Measurable.ite
      (measurableSet_le (ENNReal.measurable_ofReal.comp hd) (hτm.comp s0h_measurable_merge))
      (ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp ((hd.const_mul P.r).neg)).mul_const _))
      measurable_const) (hD0m.comp s0h_measurable_merge)) measurable_const
  have hfA : ∀ x, IsGood P x → fA x = gA x := fun x hx => by
    simp only [hfAdef, hgAdef, hD0 x hx]
  have hfR : ∀ x, IsGood P x → fR x = gR x := fun x hx => by
    simp only [hfRdef, hgRdef, hτ' _ (merge_good P 0 x hx), hD0 _ (merge_good P 0 x hx)]
  have hcm : ∀ m : Bool, Measurable (fun q : ℝ × Omega => consΩ (P.mu * q.1, m) q.2) := fun m =>
    measurable_consΩ.comp (((measurable_const.mul measurable_fst).prodMk measurable_const).prodMk
      measurable_snd)
  -- first-step representations
  have hstep : ∀ (f g : Omega → ℝ≥0∞), Measurable g → (∀ x, IsGood P x → f x = g x) →
      ∫⁻ ω, f ω ∂(law P) = ∫⁻ t in Ioi 0, ENNReal.ofReal (P.mu * Real.exp (-(P.mu * t))) *
        (ENNReal.ofReal P.p * (∫⁻ ω, g (consΩ (P.mu * t, true) ω) ∂(law P)) +
          ENNReal.ofReal (1 - P.p) * (∫⁻ ω, g (consΩ (P.mu * t, false) ω) ∂(law P))) := by
    intro f g hg hfg
    rw [rec_first_step P f g hg hfg]
    refine rec_step_time P _ (fun t m => ∫⁻ ω, g (consΩ (P.mu * t, m) ω) ∂(law P))
      (fun t m => ∫⁻ ω, g (consΩ (P.mu * t, m) ω) ∂(law P))
      (fun m => (hg.comp (hcm m)).lintegral_prod_right') (fun _ _ _ => rfl) (fun y hy => ?_)
    rw [s0h_mu_dT P y hy]
    apply lintegral_congr_ae
    filter_upwards [ae_good P] with ω hω
    exact hfg _ (isGood_cons P y ω hy hω)
  rw [hstep fA gA hgA hfA, hstep fR gR hgR hfR]
  -- move to the whole line
  have hS := hB.inter (measurableSet_stageSet (Γ.stop []))
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator hS, ← lintegral_indicator hS]
  have hKm : Measurable (fun t : ℝ => ENNReal.ofReal (P.mu * Real.exp (-(P.mu * t)))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hbm : Measurable ((Ioi (0:ℝ)).indicator (fun t =>
      ENNReal.ofReal (P.mu * Real.exp (-(P.mu * t))) *
        (ENNReal.ofReal P.p * (∫⁻ ω, gR (consΩ (P.mu * t, true) ω) ∂(law P)) +
          ENNReal.ofReal (1 - P.p) * (∫⁻ ω, gR (consΩ (P.mu * t, false) ω) ∂(law P))))) :=
    (hKm.mul ((measurable_const.mul (hgR.comp (hcm true)).lintegral_prod_right').add
      (measurable_const.mul (hgR.comp (hcm false)).lintegral_prod_right'))).indicator
      measurableSet_Ioi
  refine le_trans (le_lintegral_add _ _) ?_
  rw [← lintegral_add_left hbm]
  apply lintegral_mono_ae
  have h0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by rw [ae_iff]; simp
  have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (Γ.stop []).toReal := by rw [ae_iff]; simp
  filter_upwards [s0h_fin P Γ hT hfin, h0, h1] with t hfint ht0 htθ
  by_cases htp : 0 < t
  swap
  · have htn : t < 0 := lt_of_le_of_ne (not_lt.mp htp) ht0
    have hnS : t ∉ B ∩ stageSet (Γ.stop []) := fun h => absurd h.2.1 (not_le.mpr htn)
    rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from htp), indicator_of_notMem hnS]
    simp
  have hy : ∀ m : Bool, 0 < (P.mu * t, m).1 := fun m => mul_pos hmu htp
  have hgAeq : ∀ m, ∫⁻ ω, gA (consΩ (P.mu * t, m) ω) ∂(law P) =
      ∫⁻ ω, fA (consΩ (P.mu * t, m) ω) ∂(law P) := fun m => lintegral_congr_ae (by
    filter_upwards [ae_good P] with ω hω
    exact (hfA _ (isGood_cons P _ ω (hy m) hω)).symm)
  have hgReq : ∀ m, ∫⁻ ω, gR (consΩ (P.mu * t, m) ω) ∂(law P) =
      ∫⁻ ω, fR (consΩ (P.mu * t, m) ω) ∂(law P) := fun m => lintegral_congr_ae (by
    filter_upwards [ae_good P] with ω hω
    exact (hfR _ (isGood_cons P _ ω (hy m) hω)).symm)
  have hdt : ∀ m, dT P (P.mu * t, m) = t := fun m => rec_dT_mul P t htp m
  have hAf : ∫⁻ ω, fA (consΩ (P.mu * t, false) ω) ∂(law P) = 0 := by
    simp [hfAdef, s0h_cons_zero]
  have hRf : ∫⁻ ω, fR (consΩ (P.mu * t, false) ω) ∂(law P) = 0 := by
    simp [hfRdef, s0h_cons_zero]
  rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from htp), indicator_of_mem (show t ∈ Ioi (0:ℝ) from htp),
    hgAeq, hgAeq, hgReq, hgReq, hAf, hRf]
  simp only [mul_zero, add_zero]
  set K := ENNReal.ofReal (P.mu * Real.exp (-(P.mu * t))) with hK
  by_cases htB : t ∈ B
  swap
  · have hA0 : ∫⁻ ω, fA (consΩ (P.mu * t, true) ω) ∂(law P) = 0 := by
      simp [hfAdef, s0h_cons_zero, hdt, htB]
    rw [hA0, indicator_of_notMem (fun h => htB h.1), mul_zero, mul_zero, zero_add]
    exact bot_le
  have hA : ∫⁻ ω, fA (consΩ (P.mu * t, true) ω) ∂(law P) =
      stagePay P Γ t + (if ENNReal.ofReal t ≤ Γ.stop [] then
        ENNReal.ofReal (Real.exp (-(P.r * t))) * EPay P (shiftC Γ (t, true)) else 0) := by
    rw [← s0h_first P Γ hT t htp true]
    refine lintegral_congr (fun ω => ?_)
    simp [hfAdef, s0h_cons_zero, hdt, htB]
  have hR := s0h_R_lower P Γ hT B t htp htB (fun ω => gR (consΩ (P.mu * t, true) ω))
    (hgR.comp (measurable_consΩ.comp (measurable_const.prodMk measurable_id)))
    (fun ω hω => hfR _ (isGood_cons P _ ω (hy true) hω))
  rw [hA]
  set ΨR := ∫⁻ ω, fR (consΩ (P.mu * t, true) ω) ∂(law P) with hΨR
  have hR' : (if ENNReal.ofReal t < Γ.stop [] then ENNReal.ofReal (Real.exp (-(P.r * t)) * P.Ru)
      else 0) + stagePay P Γ t + ENNReal.ofReal (Real.exp (-(P.r * t))) *
        ENNReal.ofReal (Wnp P (Γ.stop []) (Jv P Γ true) (Jv P Γ false) t) ≤ ΨR :=
    by refine le_trans ?_ hR; gcongr; exact s0h_W P Γ t
  by_cases hst : t ∈ stageSet (Γ.stop [])
  · have hEf := hfint hst
    rw [indicator_of_mem (show t ∈ B ∩ stageSet (Γ.stop []) from ⟨htB, hst⟩),
      indicator_of_mem (show t ∈ B ∩ stageSet (Γ.stop []) from ⟨htB, hst⟩)]
    rw [if_pos hst.2] at hR'
    rw [if_pos hst.2.le]
    have hc : ENNReal.ofReal (P.mu * P.p * Real.exp (-((P.r + P.mu) * t))) =
        K * ENNReal.ofReal P.p * ENNReal.ofReal (Real.exp (-(P.r * t))) := by
      rw [hK, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show -((P.r + P.mu) * t) = -(P.mu * t) + -(P.r * t) by ring, Real.exp_add]
      ring
    have hY : ENNReal.ofReal (Jv P Γ true t) = EPay P (shiftC Γ (t, true)) :=
      ENNReal.ofReal_toReal hEf
    have hX : ENNReal.ofReal (P.Ru + Wnp P (Γ.stop []) (Jv P Γ true) (Jv P Γ false) t) ≤
        ENNReal.ofReal P.Ru + ENNReal.ofReal (Wnp P (Γ.stop []) (Jv P Γ true) (Jv P Γ false) t) :=
      ENNReal.ofReal_add_le
    have hRu : ENNReal.ofReal (Real.exp (-(P.r * t)) * P.Ru) =
        ENNReal.ofReal (Real.exp (-(P.r * t))) * ENNReal.ofReal P.Ru :=
      ENNReal.ofReal_mul (Real.exp_pos _).le
    rw [hc, hY]
    rw [hRu] at hR'
    set e := ENNReal.ofReal (Real.exp (-(P.r * t)))
    set W := ENNReal.ofReal (Wnp P (Γ.stop []) (Jv P Γ true) (Jv P Γ false) t)
    set E := EPay P (shiftC Γ (t, true))
    set Sp := stagePay P Γ t
    calc K * (ENNReal.ofReal P.p * (Sp + e * E)) + K * ENNReal.ofReal P.p * e *
          ENNReal.ofReal (P.Ru + Wnp P (Γ.stop []) (Jv P Γ true) (Jv P Γ false) t)
        ≤ K * (ENNReal.ofReal P.p * (Sp + e * E)) + K * ENNReal.ofReal P.p * e *
          (ENNReal.ofReal P.Ru + W) := by gcongr
      _ = K * ENNReal.ofReal P.p * ((e * ENNReal.ofReal P.Ru + Sp + e * W) + e * E) := by ring
      _ ≤ K * ENNReal.ofReal P.p * (ΨR + e * E) := by gcongr
      _ = K * (ENNReal.ofReal P.p * ΨR) + K * ENNReal.ofReal P.p * e * E := by ring
  · rw [indicator_of_notMem (fun h => hst h.2), indicator_of_notMem (fun h => hst h.2), add_zero,
      add_zero]
    have hnot : ¬ ENNReal.ofReal t ≤ Γ.stop [] := by
      intro hle
      apply hst
      refine ⟨htp.le, lt_of_le_of_ne hle ?_⟩
      intro heq
      apply htθ
      rw [← heq, ENNReal.toReal_ofReal htp.le]
    rw [if_neg hnot, add_zero]
    have : stagePay P Γ t ≤ ΨR :=
      le_trans (le_trans le_add_self le_self_add) hR'
    gcongr

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/F4Shirk.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set Filter
open scoped ENNReal

section Shirk
open Classical
variable (P : Params) (n : ℕ) (V : Set (Omega × ℝ))

lemma shirkSched_eq_true (K : ℝ) (hK : ∀ z t, (z, t) ∈ V → t ≤ K) (ω : Omega) (s : ℝ)
    (hs : K < s - sT P ω n) : shirkSched P n V ω s = true := by
  unfold shirkSched
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  intro h; exact absurd (hK _ _ h) (not_le.mpr hs)

lemma measurable_shirkSched (hV : MeasurableSet V) (ω : Omega) :
    Measurable (shirkSched P n V ω) := by
  have hS : MeasurableSet {s : ℝ | (normTrunc n ω, s - sT P ω n) ∈ V} :=
    (measurable_const.prodMk (measurable_id.sub_const _)) hV
  have : shirkSched P n V ω =
      fun s => if s ∈ {s : ℝ | (normTrunc n ω, s - sT P ω n) ∈ V} then false else true := by
    funext s; unfold shirkSched
    by_cases h : (normTrunc n ω, s - sT P ω n) ∈ V <;> simp [h]
  rw [this]; exact Measurable.ite hS measurable_const measurable_const

lemma shirkTime_ne_top (hV : MeasurableSet V) (K : ℝ) (hK : ∀ z t, (z, t) ∈ V → t ≤ K)
    (ω : Omega) : shirkTime P n V ω ≠ ⊤ := by
  set a := sT P ω n with ha
  set K' := max K 0 + 1 with hK'def
  set t := a + K' + max (ω n).1 0 / P.mu with htdef
  have hmu := P.mu_pos
  have hK' : 0 < K' := by have := le_max_right K 0; linarith
  have hε : 0 ≤ max (ω n).1 0 / P.mu := div_nonneg (le_max_right _ _) hmu.le
  have he := measurable_shirkSched P n V hV ω
  have hI : ∀ b c : ℝ, IntervalIntegrable (fun s => if shirkSched P n V ω s then (1:ℝ) else 0)
      volume b c := fun b c => intervalIntegrable_indE _ he b c
  have hle : shirkTime P n V ω ≤ ENNReal.ofReal t := by
    unfold shirkTime nextArrival
    refine iInf₂_le t ⟨by linarith, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI a (a + K')) (hI (a + K') t)]
    have h1 : 0 ≤ ∫ s in a..(a + K'), (if shirkSched P n V ω s then (1:ℝ) else 0) :=
      intervalIntegral.integral_nonneg (by linarith) (fun s _ => by split_ifs <;> norm_num)
    have h2 : ∫ s in (a + K')..t, (if shirkSched P n V ω s then (1:ℝ) else 0) = t - (a + K') := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) ?_]
      · simp
      · intro s hs
        rw [Set.uIcc_of_le (by linarith)] at hs
        have : shirkSched P n V ω s = true :=
          shirkSched_eq_true P n V K hK ω s (by have := le_max_left K 0; linarith [hs.1])
        simp only [this, if_true]
    rw [h2]
    have h3 : t - (a + K') = max (ω n).1 0 / P.mu := by rw [htdef]; ring
    rw [h3, mul_add, mul_div_cancel₀ _ hmu.ne']
    nlinarith [le_max_left (ω n).1 0, mul_nonneg hmu.le h1]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

lemma shirkTime_ge (ω : Omega) :
    ENNReal.ofReal (sT P ω n + max (ω n).1 0 / P.mu) ≤ shirkTime P n V ω :=
  nextArrival_ge P _ _ _

lemma tc_ne (ω : Omega) (k : ℕ) (hk : k ≠ n) : timeChange P n V ω k = ω k := by
  simp [timeChange, hk]

lemma tc_snd (ω : Omega) (k : ℕ) : (timeChange P n V ω k).2 = (ω k).2 := by
  unfold timeChange; split_ifs with h
  · subst h; rfl
  · rfl

lemma sT_tc_le (ω : Omega) (k : ℕ) (hk : k ≤ n) :
    sT P (timeChange P n V ω) k = sT P ω k := by
  unfold sT
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [tc_ne P n V ω j (by simp at hj; omega)]

lemma sT_le_shirkTime (ω : Omega) (hfin : shirkTime P n V ω ≠ ⊤) :
    sT P ω n + max (ω n).1 0 / P.mu ≤ (shirkTime P n V ω).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (shirkTime_ge P n V ω)

lemma sT_tc_succ (ω : Omega) (hfin : shirkTime P n V ω ≠ ⊤) :
    sT P (timeChange P n V ω) (n + 1) = (shirkTime P n V ω).toReal := by
  have hmu := P.mu_pos
  have hge := sT_le_shirkTime P n V ω hfin
  have hε : 0 ≤ max (ω n).1 0 / P.mu := div_nonneg (le_max_right _ _) hmu.le
  rw [sT_succ, sT_tc_le P n V ω n le_rfl]
  rw [show timeChange P n V ω n = (P.mu * ((shirkTime P n V ω).toReal - sT P ω n), (ω n).2) by
    simp [timeChange]]
  rw [max_eq_left (mul_nonneg hmu.le (by linarith)), mul_div_cancel_left₀ _ hmu.ne']
  ring

lemma tc_time_eq (ω : Omega) (hfin : shirkTime P n V ω ≠ ⊤) :
    ENNReal.ofReal (sT P (timeChange P n V ω) (n + 1)) = shirkTime P n V ω := by
  rw [sT_tc_succ P n V ω hfin, ENNReal.ofReal_toReal hfin]

lemma normTrunc_tc (ω : Omega) : normTrunc n (timeChange P n V ω) = normTrunc n ω := by
  funext k; unfold normTrunc
  split_ifs with hk
  · rw [tc_ne P n V ω k (by omega)]
  · rfl

lemma hist_length (ω : Omega) (k : ℕ) : (hist P ω k).length = k := by simp [hist]

lemma effort_shirk_n (ω : Omega) :
    (shirkStrat P n V).effort (hist P (timeChange P n V ω) n) = shirkSched P n V ω := by
  funext s
  have hc := histCode_flagHist P (timeChange P n V ω) (fun _ => true) n
  have hl := lastTime_flagHist P (timeChange P n V ω) (fun _ => true) n
  rw [flagHist_true] at hc hl
  simp only [shirkStrat, shirkSched, hc, hl, normTrunc_tc, sT_tc_le P n V ω n le_rfl,
    hist_length, true_and]

lemma effort_shirk_ne (ω : Omega) (k : ℕ) (hk : k ≠ n) :
    (shirkStrat P n V).effort (hist P (timeChange P n V ω) k) = fun _ => true := by
  funext s
  simp [shirkStrat, hist_length, hk]

lemma run_shirk (hV : MeasurableSet V) (K : ℝ) (hK : ∀ z t, (z, t) ∈ V → t ≤ K) (ω : Omega)
    (k : ℕ) : run P (shirkStrat P n V) ω k = run P sbar (timeChange P n V ω) k := by
  rw [run_sbar]
  induction k with
  | zero => simp [run, hist, sT]
  | succ k ih =>
    rw [run, ih]
    simp only [ENNReal.ofReal_ne_top, if_false]
    rw [ENNReal.toReal_ofReal (sT_nonneg P _ k)]
    have hn : nextArrival P ((shirkStrat P n V).effort (hist P (timeChange P n V ω) k))
        (sT P (timeChange P n V ω) k) (ω k).1 =
          ENNReal.ofReal (sT P (timeChange P n V ω) (k + 1)) := by
      by_cases hk : k = n
      · rw [hk, effort_shirk_n, sT_tc_le P n V ω n le_rfl,
          tc_time_eq P n V ω (shirkTime_ne_top P n V hV K hK ω)]
        rfl
      · rw [effort_shirk_ne P n V ω k hk, nextArrival_true, sT_succ, tc_ne P n V ω k hk]
    rw [hn]
    simp only [ENNReal.ofReal_ne_top, if_false, ENNReal.toReal_ofReal (sT_nonneg P _ (k + 1))]
    congr 1
    simp only [hist, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [tc_snd]
    congr 2
    cases (ω k).2 <;> rfl

end Shirk

section Shirk2
open Classical
variable (P : Params) (n : ℕ) (V : Set (Omega × ℝ)) (hV : MeasurableSet V) (K : ℝ)
  (hK : ∀ z t, (z, t) ∈ V → t ≤ K)

include hV hK in
lemma payPath_shirk (γ : Contract) (ω : Omega) :
    payPath P γ (shirkStrat P n V) ω = payPath P γ sbar (timeChange P n V ω) := by
  funext t; simp only [payPath, numArrivals, run_shirk P n V hV K hK]

include hV hK in
lemma termTime_shirk (γ : Contract) (ω : Omega) :
    termTime P γ (shirkStrat P n V) ω = termTime P γ sbar (timeChange P n V ω) := by
  simp only [termTime, run_shirk P n V hV K hK]

include hV hK in
lemma arrival_shirk (ω : Omega) (k : ℕ) :
    arrival P (shirkStrat P n V) ω k =
      some (sT P (timeChange P n V ω) (k + 1), (timeChange P n V ω k).2, true) := by
  unfold arrival
  rw [run_shirk P n V hV K hK, run_sbar]
  simp [hist]

include hV hK in
lemma divertedCash_shirk (γ : Contract) (ω : Omega) :
    divertedCash P γ (shirkStrat P n V) ω = 0 := by
  unfold divertedCash
  simp [arrival_shirk P n V hV K hK]

include hV hK in
lemma nab_shirk (ω : Omega) (t : ℝ) :
    numArrivalsBefore P (shirkStrat P n V) ω t =
      numArrivalsBefore P sbar (timeChange P n V ω) t := by
  simp only [numArrivalsBefore, run_shirk P n V hV K hK]

include hV hK in
lemma effortAt_shirk (ω : Omega) (t : ℝ) :
    effortAt P (shirkStrat P n V) ω t =
      !(decide (numArrivalsBefore P sbar (timeChange P n V ω) t = n ∧
        (normTrunc n ω, t - sT P ω n) ∈ V)) := by
  unfold effortAt
  rw [nab_shirk P n V hV K hK, run_shirk P n V hV K hK, run_sbar]
  by_cases hN : numArrivalsBefore P sbar (timeChange P n V ω) t = n
  · rw [hN, effort_shirk_n]
    unfold shirkSched
    simp
  · simp only [shirkStrat, hist_length]
    simp [hN]

include hV hK in
lemma tc_good (ω : Omega) (hω : IsGood P ω) : IsGood P (timeChange P n V ω) := by
  have hmu := P.mu_pos
  have hfin := shirkTime_ne_top P n V hV K hK ω
  have hge := sT_le_shirkTime P n V ω hfin
  have hεpos : 0 < max (ω n).1 0 / P.mu := div_pos (lt_max_of_lt_left (hω.1 n)) hmu
  have htc : timeChange P n V ω n = (P.mu * ((shirkTime P n V ω).toReal - sT P ω n), (ω n).2) := by
    simp [timeChange]
  have hclk : (ω n).1 ≤ (timeChange P n V ω n).1 := by
    rw [htc]
    have : max (ω n).1 0 ≤ P.mu * ((shirkTime P n V ω).toReal - sT P ω n) := by
      have h1 : max (ω n).1 0 / P.mu ≤ (shirkTime P n V ω).toReal - sT P ω n := by linarith
      rwa [div_le_iff₀ hmu, mul_comm] at h1
    exact (le_max_left _ _).trans this
  refine ⟨fun k => ?_, ?_⟩
  · by_cases hk : k = n
    · subst hk; exact lt_of_lt_of_le (hω.1 k) hclk
    · rw [tc_ne P n V ω k hk]; exact hω.1 k
  · refine tendsto_atTop_mono (fun k => ?_) hω.2
    unfold sT
    refine Finset.sum_le_sum (fun j _ => ?_)
    refine div_le_div_of_nonneg_right (max_le_max ?_ le_rfl) hmu.le
    by_cases hj : j = n
    · subst hj; exact hclk
    · rw [tc_ne P n V ω j hj]

end Shirk2

lemma ncard_monotone_lt_eq_iff (a : ℕ → ℝ≥0∞) (ha : Monotone a) (x : ℝ≥0∞) (n : ℕ) :
    {k : ℕ | 0 < k ∧ a k < x}.ncard = n ↔
      (n = 0 ∧ ∀ k, 0 < k → a k < x) ∨ ((∀ k, 0 < k → k ≤ n → a k < x) ∧ x ≤ a (n + 1)) := by
  by_cases H : ∀ k, 0 < k → a k < x
  · have hS : {k : ℕ | 0 < k ∧ a k < x} = Set.Ioi 0 := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
      exact ⟨fun h => h.1, fun h => ⟨h, H k h⟩⟩
    rw [hS, Set.Infinite.ncard (Set.Ioi_infinite 0)]
    constructor
    · intro h; exact Or.inl ⟨h.symm, H⟩
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact h.symm
      · exact absurd (H (n + 1) (Nat.succ_pos n)) (not_lt.mpr h)
  · push Not at H
    have hex : ∃ m, x ≤ a (m + 1) := by
      obtain ⟨k, hk, hk'⟩ := H
      exact ⟨k - 1, by rwa [Nat.sub_add_cancel hk]⟩
    classical
    set m := Nat.find hex with hm
    have hspec : x ≤ a (m + 1) := Nat.find_spec hex
    have hmin : ∀ j < m, ¬ x ≤ a (j + 1) := fun j hj => Nat.find_min hex hj
    have hS : {k : ℕ | 0 < k ∧ a k < x} = Set.Icc 1 m := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨hk, hk'⟩
        refine ⟨hk, ?_⟩
        by_contra hlt; push Not at hlt
        exact absurd (le_trans hspec (ha hlt)) (not_le.mpr hk')
      · rintro ⟨hk, hk'⟩
        refine ⟨hk, ?_⟩
        have := hmin (k - 1) (by omega)
        rw [Nat.sub_add_cancel hk] at this
        exact not_le.mp this
    rw [hS, Set.ncard_eq_toFinset_card', Set.toFinset_Icc, Nat.card_Icc, Nat.add_sub_cancel]
    constructor
    · intro h
      subst h
      right
      refine ⟨fun k hk hk' => ?_, hspec⟩
      have := hmin (k - 1) (by omega)
      rw [Nat.sub_add_cancel hk] at this
      exact not_le.mp this
    · rintro (⟨_, h⟩ | ⟨h1, h2⟩)
      · obtain ⟨k, hk, hk'⟩ := H
        exact absurd (h k hk) (not_lt.mpr hk')
      · apply le_antisymm
        · exact Nat.find_min' hex h2
        · by_contra hlt; push Not at hlt
          exact absurd (h1 (m + 1) (Nat.succ_pos m) hlt) (not_lt.mpr hspec)

lemma nab_sbar_iff (P : Params) (ω : Omega) (hω : IsGood P ω) (t : ℝ) (ht : 0 < t) (n : ℕ) :
    numArrivalsBefore P sbar ω t = n ↔ sT P ω n < t ∧ t ≤ sT P ω (n + 1) := by
  unfold numArrivalsBefore
  simp only [run_sbar]
  rw [ncard_monotone_lt_eq_iff _ (fun i j hij => ENNReal.ofReal_le_ofReal (sT_mono P ω hij))]
  simp only [ENNReal.ofReal_lt_ofReal_iff ht, ENNReal.ofReal_le_ofReal_iff (sT_nonneg P ω _)]
  constructor
  · rintro (⟨_, h⟩ | ⟨h1, h2⟩)
    · exfalso
      obtain ⟨k, hk⟩ := (hω.2.eventually (eventually_ge_atTop t)).exists_forall_of_atTop
      have := h (k + 1) (Nat.succ_pos k)
      linarith [hk (k + 1) (Nat.le_succ k)]
    · refine ⟨?_, h2⟩
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp [sT]; exact ht
      · exact h1 n hn le_rfl
  · rintro ⟨h1, h2⟩
    right
    exact ⟨fun k _ hk => lt_of_le_of_lt (sT_mono P ω hk) h1, h2⟩

section Shirk3
open Classical
variable (P : Params) (n : ℕ) (V : Set (Omega × ℝ)) (hV : MeasurableSet V) (K : ℝ)
  (hK : ∀ z t, (z, t) ∈ V → t ≤ K)

include hV hK in
lemma shirkBenefit_shirk (γ : Contract) (ω : Omega) (hω : IsGood P ω) :
    shirkBenefit P γ (shirkStrat P n V) ω =
      ∫⁻ s in employed (termTime P γ sbar (timeChange P n V ω)),
          if sT P ω n < s ∧ ENNReal.ofReal s ≤ shirkTime P n V ω ∧
              (normTrunc n ω, s - sT P ω n) ∈ V then
            ENNReal.ofReal (Real.exp (-(P.r * s)) * P.c) else 0 := by
  unfold shirkBenefit
  rw [termTime_shirk P n V hV K hK]
  apply lintegral_congr_ae
  have h0 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton]
  have hfin := shirkTime_ne_top P n V hV K hK ω
  have hgood := tc_good P n V hV K hK ω hω
  filter_upwards [ae_restrict_of_ae h0, ae_restrict_mem (measurableSet_employed' _)] with s hs hse
  have hpos : 0 < s := lt_of_le_of_ne hse.1 (Ne.symm hs)
  have hiff : (numArrivalsBefore P sbar (timeChange P n V ω) s = n ∧
      (normTrunc n ω, s - sT P ω n) ∈ V) ↔ (sT P ω n < s ∧ ENNReal.ofReal s ≤ shirkTime P n V ω ∧
        (normTrunc n ω, s - sT P ω n) ∈ V) := by
    rw [nab_sbar_iff P _ hgood s hpos, sT_tc_le P n V ω n le_rfl, ← tc_time_eq P n V ω hfin,
      ENNReal.ofReal_le_ofReal_iff (sT_nonneg P _ _), and_assoc]
  rw [effortAt_shirk P n V hV K hK]
  by_cases h : (numArrivalsBefore P sbar (timeChange P n V ω) s = n ∧
      (normTrunc n ω, s - sT P ω n) ∈ V)
  · rw [if_pos (hiff.mp h)]; simp [h]
  · rw [if_neg (fun h' => h (hiff.mpr h'))]; simp [h]

end Shirk3

open Classical

/-- Shirking in stage `n` on a set with bounded time-sections produces the same public record as
`sbar` on the time-changed path, plus the saved effort cost. -/
theorem payoff_shirk (P : Params) (γ : Contract) (n : ℕ) (V : Set (Omega × ℝ))
    (hV : MeasurableSet V) (K : ℝ) (hK : ∀ z t, (z, t) ∈ V → t ≤ K) (ω : Omega)
    (hω : IsGood P ω) :
    payoff P γ (shirkStrat P n V) ω =
      discPayment P γ sbar (timeChange P n V ω) +
        ∫⁻ s in employed (termTime P γ sbar (timeChange P n V ω)),
          if sT P ω n < s ∧ ENNReal.ofReal s ≤ shirkTime P n V ω ∧
              (normTrunc n ω, s - sT P ω n) ∈ V then
            ENNReal.ofReal (Real.exp (-(P.r * s)) * P.c) else 0 := by
  unfold payoff
  rw [divertedCash_shirk P n V hV K hK, zero_add,
    discPayment_congr P γ _ _ _ _ (payPath_shirk P n V hV K hK γ ω)
      (termTime_shirk P n V hV K hK γ ω),
    shirkBenefit_shirk P n V hV K hK γ ω hω]


/-! ### Measurability of the shirking deviation -/

lemma nextArrival_le_iff_gen (P : Params) (e : ℝ → Bool) (he : Measurable e) (a ε x : ℝ)
    (hax : a ≤ x) (hx : 0 ≤ x) :
    nextArrival P e a ε ≤ ENNReal.ofReal x ↔
      ε ≤ P.mu * ∫ s in a..x, (if e s then (1:ℝ) else 0) := by
  have hmu := P.mu_pos
  have hI : ∀ b c : ℝ, IntervalIntegrable (fun s => if e s then (1:ℝ) else 0) volume b c :=
    fun b c => intervalIntegrable_indE e he b c
  have hadd : ∀ t, ∫ s in a..t, (if e s then (1:ℝ) else 0) ≤
      (∫ s in a..x, (if e s then (1:ℝ) else 0)) + max (t - x) 0 := by
    intro t
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI a x) (hI x t)]
    rcases le_total x t with h | h
    · have := integral_indE_le e x t h
      simp only [indE] at this
      have h2 : max (t - x) 0 = t - x := max_eq_left (by linarith)
      rw [h2]; linarith
    · have : ∫ s in x..t, (if e s then (1:ℝ) else 0) ≤ 0 := by
        rw [intervalIntegral.integral_symm]
        have := intervalIntegral.integral_nonneg (μ := volume) h
          (fun s _ => (show (0:ℝ) ≤ if e s then 1 else 0 by split_ifs <;> norm_num))
        linarith
      have h2 : 0 ≤ max (t - x) 0 := le_max_right _ _
      linarith
  constructor
  · intro h
    by_contra hc
    push Not at hc
    set Ix := ∫ s in a..x, (if e s then (1:ℝ) else 0) with hIx
    set δ := (ε - P.mu * Ix) / P.mu with hδ
    have hδpos : 0 < δ := div_pos (by linarith) hmu
    have hge : ENNReal.ofReal (x + δ) ≤ nextArrival P e a ε := by
      unfold nextArrival
      refine le_iInf₂ (fun t ht => ENNReal.ofReal_le_ofReal ?_)
      have h2 : ε ≤ P.mu * (Ix + max (t - x) 0) :=
        ht.2.trans (mul_le_mul_of_nonneg_left (hadd t) hmu.le)
      have h3 : δ ≤ max (t - x) 0 := by rw [hδ, div_le_iff₀ hmu]; nlinarith
      rcases le_total (t - x) 0 with h4 | h4
      · rw [max_eq_right h4] at h3; linarith
      · rw [max_eq_left h4] at h3; linarith
    have := hge.trans h
    rw [ENNReal.ofReal_le_ofReal_iff hx] at this
    linarith
  · intro h
    unfold nextArrival
    exact iInf₂_le x ⟨hax, h⟩

lemma measurable_normTrunc (n : ℕ) : Measurable (normTrunc n) := by
  refine measurable_pi_lambda _ (fun k => ?_)
  by_cases hk : k < n
  · simp only [normTrunc, if_pos hk]
    exact ((measurable_pi_apply k).fst.max measurable_const).prodMk (measurable_pi_apply k).snd
  · simp only [normTrunc, if_neg hk]
    exact measurable_const

lemma measurable_shirkTime (P : Params) (n : ℕ) (V : Set (Omega × ℝ)) (hV : MeasurableSet V) :
    Measurable (shirkTime P n V) := by
  have ha : Measurable (fun ω : Omega => sT P ω n) := measurable_sT P n
  have hS : MeasurableSet {q : Omega × ℝ | (normTrunc n q.1, q.2 - sT P q.1 n) ∈ V} :=
    (((measurable_normTrunc n).comp measurable_fst).prodMk
      (measurable_snd.sub (ha.comp measurable_fst))) hV
  apply measurable_of_Iic
  intro y
  by_cases hy : y = ⊤
  · subst hy; simp
  have hy' : y = ENNReal.ofReal y.toReal := (ENNReal.ofReal_toReal hy).symm
  set x := y.toReal with hxdef
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  set g : Omega × ℝ → ℝ := fun q => if sT P q.1 n < q.2 ∧ q.2 ≤ x ∧
      (normTrunc n q.1, q.2 - sT P q.1 n) ∉ V then 1 else 0 with hg
  have hgm : Measurable g := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_const).inter hS.compl)
  have hJ : Measurable (fun ω => ∫ s, g (ω, s)) :=
    hgm.stronglyMeasurable.integral_prod_right'.measurable
  have hset : shirkTime P n V ⁻¹' Iic y =
      {ω | sT P ω n ≤ x} ∩ {ω | (ω n).1 ≤ P.mu * ∫ s, g (ω, s)} := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
    rw [hy']
    by_cases hax : sT P ω n ≤ x
    · rw [shirkTime, nextArrival_le_iff_gen P _ (measurable_shirkSched P n V hV ω) _ _ x hax hx0]
      have : ∫ s in (sT P ω n)..x, (if shirkSched P n V ω s then (1:ℝ) else 0) =
          ∫ s, g (ω, s) := by
        rw [intervalIntegral.integral_of_le hax, ← integral_indicator measurableSet_Ioc]
        congr 1; funext s
        simp only [indicator, mem_Ioc, hg, shirkSched]
        by_cases h1 : sT P ω n < s <;> by_cases h1' : s ≤ x <;>
          by_cases h2 : (normTrunc n ω, s - sT P ω n) ∈ V <;> simp [h1, h1', h2]
      rw [this]; simp [hax]
    · simp only [hax, false_and, iff_false, not_le]
      push Not at hax
      calc ENNReal.ofReal x < ENNReal.ofReal (sT P ω n) :=
            (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hx0 hax)).mpr hax
        _ ≤ shirkTime P n V ω := le_nextArrival P _ _ _
  rw [hset]
  exact (measurableSet_le ha measurable_const).inter
    (measurableSet_le (measurable_pi_apply n).fst (hJ.const_mul _))

lemma measurable_tc (P : Params) (n : ℕ) (V : Set (Omega × ℝ)) (hV : MeasurableSet V) :
    Measurable (timeChange P n V) := by
  refine measurable_pi_lambda _ (fun k => ?_)
  by_cases hk : k = n
  · subst hk
    have : (fun ω => timeChange P k V ω k) =
        fun ω => (P.mu * ((shirkTime P k V ω).toReal - sT P ω k), (ω k).2) := by
      funext ω; simp [timeChange]
    rw [this]
    exact ((((measurable_shirkTime P k V hV).ennreal_toReal).sub (measurable_sT P k)).const_mul
      _).prodMk (measurable_pi_apply k).snd
  · have : (fun ω => timeChange P n V ω k) = fun ω => ω k := by
      funext ω; simp [timeChange, hk]
    rw [this]; exact measurable_pi_apply k

theorem shirkStrat_measurable (P : Params) (n : ℕ) (V : Set (Omega × ℝ))
    (hV : MeasurableSet V) (K : ℝ) (hK : ∀ z t, (z, t) ∈ V → t ≤ K) :
    IsMeasurableStrategy P (shirkStrat P n V) := by
  have htc := measurable_tc P n V hV
  have hT : ∀ k, Measurable (fun ω => ENNReal.ofReal (sT P (timeChange P n V ω) k)) :=
    fun k => ENNReal.measurable_ofReal.comp ((measurable_sT P k).comp htc)
  refine ⟨fun h => ?_, ?_, fun k => ⟨?_, ?_⟩⟩
  · have hS : MeasurableSet {s : ℝ | h.length = n ∧ (histCode P h, s - lastTime h) ∈ V} :=
      (MeasurableSet.const _).inter ((measurable_const.prodMk (measurable_id.sub_const _)) hV)
    have : (shirkStrat P n V).effort h = fun s =>
        if s ∈ {s : ℝ | h.length = n ∧ (histCode P h, s - lastTime h) ∈ V} then false else true := by
      funext s; simp only [shirkStrat]
      by_cases hh : (h.length = n ∧ (histCode P h, s - lastTime h) ∈ V)
      · rw [if_pos (show s ∈ _ from hh)]; simp [hh]
      · rw [if_neg (show s ∉ _ from hh)]; simp [hh]
    rw [this]; exact Measurable.ite hS measurable_const measurable_const
  · have hT' : ∀ k, Measurable (fun q : Omega × ℝ =>
        ENNReal.ofReal (sT P (timeChange P n V q.1) k)) := fun k => (hT k).comp measurable_fst
    have hx : Measurable (fun q : Omega × ℝ => ENNReal.ofReal q.2) :=
      ENNReal.measurable_ofReal.comp measurable_snd
    have hNm : MeasurableSet
        {q : Omega × ℝ | numArrivalsBefore P sbar (timeChange P n V q.1) q.2 = n} := by
      have hset : {q : Omega × ℝ | numArrivalsBefore P sbar (timeChange P n V q.1) q.2 = n} =
          ({q | n = 0} ∩ ⋂ k : ℕ, {q | 0 < k →
            ENNReal.ofReal (sT P (timeChange P n V q.1) k) < ENNReal.ofReal q.2}) ∪
          ((⋂ k : ℕ, {q | 0 < k → k ≤ n →
            ENNReal.ofReal (sT P (timeChange P n V q.1) k) < ENNReal.ofReal q.2}) ∩
            {q | ENNReal.ofReal q.2 ≤ ENNReal.ofReal (sT P (timeChange P n V q.1) (n + 1))}) := by
        ext q
        simp only [numArrivalsBefore, run_sbar, Set.mem_union, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Set.mem_iInter]
        exact ncard_monotone_lt_eq_iff _
          (fun i j hij => ENNReal.ofReal_le_ofReal (sT_mono P _ hij)) _ n
      rw [hset]
      refine MeasurableSet.union ?_ ?_
      · refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun k => ?_)
        · by_cases hn : n = 0 <;> simp [hn]
        · by_cases hk : 0 < k
          · simp only [hk, true_implies]; exact measurableSet_lt (hT' k) hx
          · simp [hk]
      · refine MeasurableSet.inter (MeasurableSet.iInter fun k => ?_) (measurableSet_le hx (hT' _))
        by_cases hk : 0 < k ∧ k ≤ n
        · simp only [hk.1, hk.2, true_implies]; exact measurableSet_lt (hT' k) hx
        · rcases not_and_or.mp hk with hk | hk <;> simp [hk]
    have hV' : MeasurableSet {q : Omega × ℝ | (normTrunc n q.1, q.2 - sT P q.1 n) ∈ V} :=
      (((measurable_normTrunc n).comp measurable_fst).prodMk
        (measurable_snd.sub ((measurable_sT P n).comp measurable_fst))) hV
    have : (fun q : Omega × ℝ => effortAt P (shirkStrat P n V) q.1 q.2) = fun q =>
        if q ∈ ({q : Omega × ℝ | numArrivalsBefore P sbar (timeChange P n V q.1) q.2 = n} ∩
          {q | (normTrunc n q.1, q.2 - sT P q.1 n) ∈ V}) then false else true := by
      funext q
      rw [effortAt_shirk P n V hV K hK]
      by_cases hh : numArrivalsBefore P sbar (timeChange P n V q.1) q.2 = n ∧
          (normTrunc n q.1, q.2 - sT P q.1 n) ∈ V
      · rw [if_pos (show q ∈ _ from hh)]; simp [hh]
      · rw [if_neg (show q ∉ _ from hh)]; simp [hh]
    rw [this]; exact Measurable.ite (hNm.inter hV') measurable_const measurable_const
  · simp only [run_shirk P n V hV K hK, run_sbar]; exact hT k
  · have : (fun ω => observedFlag P (shirkStrat P n V) ω k) = fun _ => true := by
      funext ω; simp [observedFlag, arrival_shirk P n V hV K hK]
    rw [this]; exact measurable_const

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/F4S0Shirk.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal
open Classical

/-! ### Stage-0 shirking bound: auxiliary analysis -/

open Classical in
/-- The effort schedule `s ↦ [s ∉ B]` of the stage-0 shirking deviation on `B`. -/
noncomputable def s0sE (B : Set ℝ) : ℝ → Bool := fun s => if s ∈ B then false else true

lemma s0s_measurable_e (B : Set ℝ) (hB : MeasurableSet B) : Measurable (s0sE B) := by
  unfold s0sE; exact Measurable.ite hB measurable_const measurable_const

lemma s0s_indE (B : Set ℝ) (s : ℝ) : indE (s0sE B) s = if s ∈ B then 0 else 1 := by
  unfold indE s0sE; by_cases h : s ∈ B <;> simp [h]

lemma s0s_cumE (B : Set ℝ) (hB : MeasurableSet B) (t : ℝ) (ht : 0 ≤ t) :
    cumE (s0sE B) t = (volume (Icc 0 t \ B)).toReal := by
  unfold cumE
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  have h1 : (fun s => indE (s0sE B) s) = Bᶜ.indicator 1 := by
    funext s; rw [s0s_indE]; by_cases h : s ∈ B <;> simp [h]
  rw [h1, integral_indicator_one hB.compl, measureReal_def, Measure.restrict_apply hB.compl]
  congr 2
  ext s; simp [and_comm]

lemma s0s_survE (P : Params) (B : Set ℝ) (hB : MeasurableSet B) (t : ℝ) (ht : 0 ≤ t) :
    survE P (s0sE B) t = Real.exp (-(P.mu * (volume (Icc 0 t \ B)).toReal)) := by
  unfold survE; rw [s0s_cumE B hB t ht]

/-- The law of the first arrival time under an effort schedule `e`: density `µ 1_e(t) S(t)`. -/
lemma s0s_dist (P : Params) (e : ℝ → Bool) (he : Measurable e)
    (hfin : ∀ ε, nextArrival P e 0 ε ≠ ⊤) (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ε, G (nextArrival P e 0 ε).toReal ∂(expMeasure 1) =
      ∫⁻ t in Ici 0, ENNReal.ofReal (P.mu * indE e t * survE P e t) * G t := by
  set T : ℝ → ℝ := fun ε => (nextArrival P e 0 ε).toReal with hTdef
  have hT : Measurable T := (measurable_nextArrival_zero P e he).ennreal_toReal
  have hdens : Measurable (fun t => ENNReal.ofReal (P.mu * indE e t * survE P e t)) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (measurable_indE e he)).mul (continuous_survE P e he).measurable)
  have hmap : (expMeasure 1).map T =
      (volume.restrict (Ici (0 : ℝ))).withDensity
        (fun t => ENNReal.ofReal (P.mu * indE e t * survE P e t)) := by
    apply Measure.ext_of_Iic
    intro x
    rw [Measure.map_apply hT measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    by_cases hx : 0 ≤ x
    · have h1 : T ⁻¹' Iic x = Iic (P.mu * cumE e x) := by
        ext ε
        simp only [mem_preimage, mem_Iic, hTdef]
        rw [← ENNReal.le_ofReal_iff_toReal_le (hfin ε) hx, nextArrival_le_iff P e he ε x hx]
      rw [h1, expOne_Iic _ (mul_nonneg P.mu_pos.le (cumE_nonneg e he hx)), Iic_inter_Ici,
        lintegral_surv P e he x hx]
      rfl
    · have h1 : T ⁻¹' Iic x = ∅ := by
        ext ε
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le, hTdef]
        exact lt_of_lt_of_le (not_le.mp hx) ENNReal.toReal_nonneg
      have h2 : Iic x ∩ Ici (0 : ℝ) = ∅ := by
        ext s; simp only [mem_inter_iff, mem_Iic, mem_Ici, mem_empty_iff_false, iff_false]
        intro h; exact hx (h.2.trans h.1)
      rw [h1, h2]; simp
  rw [← lintegral_map hG hT, hmap, lintegral_withDensity_eq_lintegral_mul _ hdens hG]
  rfl

/-- `ψ(s) = e^{µ |B ∩ [0,s]|}` satisfies `ψ(b) - 1 = ∫_{B ∩ [0,b]} µ ψ`. -/
lemma s0s_psi_integral (P : Params) (e : ℝ → Bool) (he : Measurable e) (b : ℝ) (hb : 0 ≤ b) :
    ∫ t in (0 : ℝ)..b, P.mu * (1 - indE e t) * Real.exp (P.mu * (t - cumE e t)) =
      Real.exp (P.mu * (b - cumE e b)) - 1 := by
  have hmu := P.mu_pos
  set ψ : ℝ → ℝ := fun t => Real.exp (P.mu * (t - cumE e t)) with hψ
  have hlip : LipschitzOnWith (Real.toNNReal (Real.exp (P.mu * b) * P.mu)) ψ (uIcc 0 b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [uIcc_of_le hb] at hx hy
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    -- the exponent is µ-Lipschitz and bounded by µ b
    have hA : ∀ u v : ℝ, u ∈ Icc 0 b → v ∈ Icc 0 b → v ≤ u →
        0 ≤ (u - cumE e u) - (v - cumE e v) ∧ (u - cumE e u) - (v - cumE e v) ≤ u - v := by
      intro u v hu hv hvu
      have h1 := cumE_mono e he hvu
      have h2 := cumE_le_add e he v u
      rw [max_eq_left (by linarith)] at h2
      constructor <;> linarith
    have hB : ∀ u : ℝ, u ∈ Icc 0 b → P.mu * (u - cumE e u) ≤ P.mu * b := by
      intro u hu
      have := cumE_nonneg e he hu.1
      exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) hmu.le
    have key : ∀ u v : ℝ, u ∈ Icc 0 b → v ∈ Icc 0 b → v ≤ u →
        |ψ u - ψ v| ≤ Real.exp (P.mu * b) * P.mu * |u - v| := by
      intro u v hu hv hvu
      obtain ⟨h1, h2⟩ := hA u v hu hv hvu
      set a := P.mu * (u - cumE e u)
      set a' := P.mu * (v - cumE e v)
      have haa : a' ≤ a := by
        have : a - a' = P.mu * ((u - cumE e u) - (v - cumE e v)) := by ring
        nlinarith
      have hE : Real.exp a' = Real.exp a * Real.exp (-(a - a')) := by
        rw [← Real.exp_add]; ring_nf
      have h3 := Real.add_one_le_exp (-(a - a'))
      have h4 : Real.exp a ≤ Real.exp (P.mu * b) := Real.exp_le_exp.mpr (hB u hu)
      have h5 : Real.exp a' ≤ Real.exp a := Real.exp_le_exp.mpr haa
      have h7 : Real.exp (-(a - a')) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h6 : a - a' ≤ P.mu * (u - v) := by
        have : a - a' = P.mu * ((u - cumE e u) - (v - cumE e v)) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left h2 hmu.le
      show |Real.exp a - Real.exp a'| ≤ _
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ Real.exp a - Real.exp a'),
        abs_of_nonneg (by linarith : (0:ℝ) ≤ u - v)]
      calc Real.exp a - Real.exp a' = Real.exp a * (1 - Real.exp (-(a - a'))) := by rw [hE]; ring
        _ ≤ Real.exp (P.mu * b) * (a - a') :=
          mul_le_mul h4 (by linarith) (by linarith) (Real.exp_pos _).le
        _ ≤ Real.exp (P.mu * b) * (P.mu * (u - v)) :=
          mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
        _ = Real.exp (P.mu * b) * P.mu * (u - v) := by ring
    rcases le_total y x with h | h
    · exact key x y hx hy h
    · rw [abs_sub_comm, abs_sub_comm x y]; exact key y x hy hx h
  have hac := hlip.absolutelyContinuousOnInterval
  have hftc := hac.integral_deriv_eq_sub
  have hA := (intervalIntegrable_indE e he 0 b).ae_hasDerivAt_integral
  have hcongr : ∫ x in (0 : ℝ)..b, deriv ψ x =
      ∫ x in (0 : ℝ)..b, P.mu * (1 - indE e x) * Real.exp (P.mu * (x - cumE e x)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hA] with x hx hxI
    have hxI' : x ∈ uIcc 0 b := uIoc_subset_uIcc hxI
    have hd := hx hxI' 0 (by simp [hb])
    have hS : HasDerivAt ψ (Real.exp (P.mu * (x - cumE e x)) * (P.mu * (1 - indE e x))) x :=
      (((hasDerivAt_id x).sub hd).const_mul P.mu).exp
    rw [hS.deriv]; ring
  rw [hcongr] at hftc
  rw [hftc]
  simp [hψ, cumE]

lemma s0s_psi (P : Params) (e : ℝ → Bool) (he : Measurable e) (b : ℝ) (hb : 0 ≤ b) :
    ∫⁻ t in Icc 0 b, ENNReal.ofReal (P.mu * (1 - indE e t) * Real.exp (P.mu * (t - cumE e t))) =
      ENNReal.ofReal (Real.exp (P.mu * (b - cumE e b)) - 1) := by
  have hmu := P.mu_pos
  have hcont : Continuous (fun t => Real.exp (P.mu * (t - cumE e t))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub (continuous_cumE e he)))
  have hmeas : Measurable (fun t => P.mu * (1 - indE e t) * Real.exp (P.mu * (t - cumE e t))) :=
    (measurable_const.mul (measurable_const.sub (measurable_indE e he))).mul hcont.measurable
  have hnn : ∀ t, 0 ≤ P.mu * (1 - indE e t) * Real.exp (P.mu * (t - cumE e t)) := fun t =>
    mul_nonneg (mul_nonneg hmu.le (by linarith [indE_le_one e t])) (Real.exp_pos _).le
  have hint : IntegrableOn (fun t => P.mu * (1 - indE e t) * Real.exp (P.mu * (t - cumE e t)))
      (Icc 0 b) := by
    refine IntegrableOn.of_bound (by simp) hmeas.aestronglyMeasurable
      (P.mu * Real.exp (P.mu * b))
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall (fun t ht => ?_)))
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn t)]
    have h1 : 1 - indE e t ≤ 1 := by linarith [indE_nonneg e t]
    have h2 : Real.exp (P.mu * (t - cumE e t)) ≤ Real.exp (P.mu * b) := by
      apply Real.exp_le_exp.mpr
      have := cumE_nonneg e he ht.1
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hmu.le
    have h3 : 0 ≤ 1 - indE e t := by linarith [indE_le_one e t]
    calc P.mu * (1 - indE e t) * Real.exp (P.mu * (t - cumE e t))
        ≤ P.mu * 1 * Real.exp (P.mu * b) := by gcongr
      _ = P.mu * Real.exp (P.mu * b) := by ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb,
    s0s_psi_integral P e he b hb]

/-! ### Paths of the stage-0 shirking deviation -/

lemma s0s_tail_good (P : Params) (ω : Omega) (hω : IsGood P ω) :
    IsGood P (fun k => ω (k + 1)) := by
  refine ⟨fun k => hω.1 (k + 1), ?_⟩
  have hc : consΩ (ω 0) (fun k => ω (k + 1)) = ω := by funext k; cases k <;> rfl
  have h1 : ∀ k, sT P (fun k => ω (k + 1)) k = sT P ω (k + 1) + (-(dT P (ω 0))) := by
    intro k
    have := sT_cons' P (ω 0) (fun k => ω (k + 1)) k
    rw [hc] at this
    linarith
  have h2 : Tendsto (fun k => sT P ω (k + 1)) atTop atTop :=
    hω.2.comp (tendsto_add_atTop_nat 1)
  rw [show sT P (fun k => ω (k + 1)) = fun k => sT P ω (k + 1) + (-(dT P (ω 0))) from funext h1]
  exact tendsto_atTop_add_const_right _ _ h2

lemma s0s_tc_eq (P : Params) (V : Set (Omega × ℝ)) (ω : Omega) :
    timeChange P 0 V ω =
      consΩ (P.mu * (shirkTime P 0 V ω).toReal, (ω 0).2) (fun k => ω (k + 1)) := by
  funext k
  cases k with
  | zero => simp [timeChange, consΩ, sT]
  | succ k => simp [timeChange, consΩ]

lemma s0s_shirkTime (P : Params) (B : Set ℝ) (ω : Omega) :
    shirkTime P 0 (univ ×ˢ B) ω = nextArrival P (s0sE B) 0 (ω 0).1 := by
  unfold shirkTime
  have h1 : shirkSched P 0 (univ ×ˢ B) ω = s0sE B := by
    funext s
    unfold shirkSched s0sE
    by_cases h : s ∈ B <;> simp [h, sT]
  rw [h1, rec_sT_zero]

lemma s0s_T_fin (P : Params) (B : Set ℝ) (hB : MeasurableSet B) (K : ℝ) (hK : B ⊆ Iic K)
    (ε : ℝ) : nextArrival P (s0sE B) 0 ε ≠ ⊤ := by
  have h := shirkTime_ne_top P 0 (univ ×ˢ B) (MeasurableSet.univ.prod hB) K
    (fun z t h => hK h.2) (fun _ => (ε, true))
  rwa [s0s_shirkTime] at h

lemma s0s_T_ge (P : Params) (e : ℝ → Bool) (hfin : ∀ ε, nextArrival P e 0 ε ≠ ⊤) (ε : ℝ) :
    max ε 0 / P.mu ≤ (nextArrival P e 0 ε).toReal := by
  have h := nextArrival_ge P e 0 ε
  rw [zero_add] at h
  have := ENNReal.toReal_mono (hfin ε) h
  rwa [ENNReal.toReal_ofReal (div_nonneg (le_max_right _ _) P.mu_pos.le)] at this

lemma s0s_T_pos (P : Params) (e : ℝ → Bool) (hfin : ∀ ε, nextArrival P e 0 ε ≠ ⊤) (ε : ℝ)
    (hε : 0 < ε) : 0 < (nextArrival P e 0 ε).toReal :=
  lt_of_lt_of_le (div_pos (lt_max_of_lt_left hε) P.mu_pos) (s0s_T_ge P e hfin ε)

/-! ### The `sbar` side: first-arrival decomposition of the expected payments -/

lemma s0s_sbar (P : Params) (Γ : Contract) (hT : TreeOK P Γ) :
    EPay P Γ ≤ (∫⁻ y, stagePay P Γ (dT P y) ∂(stepLaw P)) +
      ∫⁻ t in stageSet (Γ.stop []),
        ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) *
          (ENNReal.ofReal P.p * EPay P (shiftC Γ (t, true)) +
            ENNReal.ofReal (1 - P.p) * EPay P (shiftC Γ (t, false))) := by
  obtain ⟨hmono, -, -⟩ := id hT
  choose R C D hR hC hD heq using fun m => rec_shift_mods P Γ hT m
  obtain ⟨D0, hD0m, hD0⟩ := disc_ae_eq_of_treeOK P Γ hT
  have hE : EPay P Γ = ∫⁻ ω, discPayment P Γ sbar ω ∂(law P) := rfl
  rw [hE, rec_first_step P _ D0 hD0m hD0]
  set Ψ : ℝ → Bool → ℝ≥0∞ := fun t m => if ENNReal.ofReal t ≤ Γ.stop [] then
    ENNReal.ofReal (Real.exp (-(P.r * t))) * EPay P (shiftC Γ (t, m)) else 0 with hΨ
  set Ψ' : ℝ → Bool → ℝ≥0∞ := fun t m => if ENNReal.ofReal t ≤ Γ.stop [] then
    ENNReal.ofReal (Real.exp (-(P.r * t))) * D m t else 0 with hΨ'
  have hΨ'm : ∀ m, Measurable (fun t => Ψ' t m) := fun m =>
    Measurable.ite (measurableSet_le ENNReal.measurable_ofReal measurable_const)
      ((measurable_expneg' P.r).mul (hD m)) measurable_const
  have hΨeq : ∀ t, 0 < t → ∀ m, Ψ t m = Ψ' t m := by
    intro t ht m
    simp only [hΨ, hΨ']
    split_ifs with h
    · rw [(heq m t ht h).2.2]
    · rfl
  have hin : ∀ y : ℝ × Bool, 0 < y.1 →
      ∫⁻ ω, discPayment P Γ sbar (consΩ y ω) ∂(law P) =
        stagePay P Γ (dT P y) + Ψ (dT P y) y.2 := by
    intro y hy
    have h1 : ∀ᵐ ω ∂(law P), discPayment P Γ sbar (consΩ y ω) =
        stagePay P Γ (dT P y) + (if ENNReal.ofReal (dT P y) ≤ Γ.stop [] then
          ENNReal.ofReal (Real.exp (-(P.r * dT P y))) *
            discPayment P (shiftC Γ (dT P y, y.2)) sbar ω else 0) := by
      filter_upwards [ae_good P] with ω hω
      exact disc_cons_gen P Γ y hy ω hω (hmono _ (isGood_cons P y ω hy hω))
    rw [lintegral_congr_ae h1, lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one]
    congr 1
    simp only [hΨ]
    split_ifs with h
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl
    · simp
  have hjm : Measurable (fun q : ℝ × Bool => Ψ' q.1 q.2) :=
    measurable_from_prod_countable_left hΨ'm
  have hae : AEMeasurable (fun y : ℝ × Bool => Ψ (dT P y) y.2) (stepLaw P) := by
    refine (hjm.comp ((measurable_dT P).prodMk measurable_snd)).aemeasurable.congr ?_
    filter_upwards [rec_ae_step_pos P] with y hy
    exact (hΨeq _ (dT_pos P y hy) y.2).symm
  have h2 : ∫⁻ y, ∫⁻ ω, discPayment P Γ sbar (consΩ y ω) ∂(law P) ∂(stepLaw P) =
      ∫⁻ y, (stagePay P Γ (dT P y) + Ψ (dT P y) y.2) ∂(stepLaw P) := by
    apply lintegral_congr_ae
    filter_upwards [rec_ae_step_pos P] with y hy using hin y hy
  rw [h2, lintegral_add_right' _ hae]
  refine add_le_add le_rfl (le_of_eq ?_)
  have hst := rec_step_time P (fun y => Ψ (dT P y) y.2) Ψ Ψ' hΨ'm hΨeq (fun y _ => rfl)
  beta_reduce at hst
  rw [hst, ← rec_Ioi_guard]
  refine lintegral_congr (fun t => ?_)
  simp only [hΨ]
  split_ifs with h
  · rw [rec_exp_split]; ring
  · simp

/-! ### The deviation side -/

lemma s0s_step_dist (P : Params) (e : ℝ → Bool) (he : Measurable e)
    (hfin : ∀ ε, nextArrival P e 0 ε ≠ ⊤) (Φ : ℝ → Bool → ℝ≥0∞)
    (hΦ : ∀ m, Measurable (fun t => Φ t m)) :
    ∫⁻ y, Φ (nextArrival P e 0 y.1).toReal y.2 ∂(stepLaw P) =
      ∫⁻ t in Ici 0, ENNReal.ofReal (P.mu * indE e t * survE P e t) *
        (ENNReal.ofReal P.p * Φ t true + ENNReal.ofReal (1 - P.p) * Φ t false) := by
  have hjm : Measurable (fun q : ℝ × Bool => Φ q.1 q.2) := measurable_from_prod_countable_left hΦ
  have hTm : Measurable (fun ε => (nextArrival P e 0 ε).toReal) :=
    (measurable_nextArrival_zero P e he).ennreal_toReal
  have hgm : Measurable (fun y : ℝ × Bool => Φ (nextArrival P e 0 y.1).toReal y.2) :=
    hjm.comp ((hTm.comp measurable_fst).prodMk measurable_snd)
  unfold stepLaw
  rw [lintegral_prod _ hgm.aemeasurable]
  simp only [lintegral_markLaw]
  exact s0s_dist P e he hfin (fun t => ENNReal.ofReal P.p * Φ t true + ENNReal.ofReal (1 - P.p) * Φ t false)
    ((measurable_const.mul (hΦ true)).add (measurable_const.mul (hΦ false)))

lemma s0s_dev_disc (P : Params) (Γ : Contract) (hT : TreeOK P Γ) (B : Set ℝ)
    (hB : MeasurableSet B) (K : ℝ) (hK : B ⊆ Iic K) (D : Bool → ℝ → ℝ≥0∞)
    (hD : ∀ m, Measurable (D m))
    (heq : ∀ m t, 0 < t → ENNReal.ofReal t ≤ Γ.stop [] → EPay P (shiftC Γ (t, m)) = D m t) :
    (∫⁻ y, stagePay P Γ (dT P y) ∂(stepLaw P)) +
      ∫⁻ t in stageSet (Γ.stop []), ENNReal.ofReal (P.mu * indE (s0sE B) t * survE P (s0sE B) t) *
        (ENNReal.ofReal (Real.exp (-(P.r * t))) *
          (ENNReal.ofReal P.p * D true t + ENNReal.ofReal (1 - P.p) * D false t))
    ≤ ∫⁻ ω, discPayment P Γ sbar (timeChange P 0 (univ ×ˢ B) ω) ∂(law P) := by
  have hV : MeasurableSet (univ ×ˢ B : Set (Omega × ℝ)) := MeasurableSet.univ.prod hB
  have hK' : ∀ (z : Omega) (t : ℝ), (z, t) ∈ (univ ×ˢ B : Set (Omega × ℝ)) → t ≤ K :=
    fun z t h => hK h.2
  have he := s0s_measurable_e B hB
  have hfin := s0s_T_fin P B hB K hK
  obtain ⟨hmono, -, -⟩ := id hT
  obtain ⟨D0, hD0m, hD0⟩ := disc_ae_eq_of_treeOK P Γ hT
  rw [rec_first_step P (fun ω => discPayment P Γ sbar (timeChange P 0 (univ ×ˢ B) ω))
    (fun ω => D0 (timeChange P 0 (univ ×ˢ B) ω)) (hD0m.comp (measurable_tc P 0 _ hV))
    (fun ω hω => hD0 _ (tc_good P 0 _ hV K hK' ω hω))]
  set Ψ' : ℝ → Bool → ℝ≥0∞ := fun t m => if ENNReal.ofReal t ≤ Γ.stop [] then
    ENNReal.ofReal (Real.exp (-(P.r * t))) * D m t else 0 with hΨ'
  have hΨ'm : ∀ m, Measurable (fun t => Ψ' t m) := fun m =>
    Measurable.ite (measurableSet_le ENNReal.measurable_ofReal measurable_const)
      ((measurable_expneg' P.r).mul (hD m)) measurable_const
  have hjm : Measurable (fun q : ℝ × Bool => Ψ' q.1 q.2) := measurable_from_prod_countable_left hΨ'm
  have hTm : Measurable (fun ε => (nextArrival P (s0sE B) 0 ε).toReal) :=
    (measurable_nextArrival_zero P _ he).ennreal_toReal
  have hgm : Measurable (fun y : ℝ × Bool => Ψ' (nextArrival P (s0sE B) 0 y.1).toReal y.2) :=
    hjm.comp ((hTm.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨ω₀, hω₀⟩ := rec_exists_good P
  have hin : ∀ y : ℝ × Bool, 0 < y.1 →
      stagePay P Γ (dT P y) + Ψ' (nextArrival P (s0sE B) 0 y.1).toReal y.2 ≤
        ∫⁻ ω, discPayment P Γ sbar (timeChange P 0 (univ ×ˢ B) (consΩ y ω)) ∂(law P) := by
    intro y hy
    have hTpos := s0s_T_pos P _ hfin y.1 hy
    set T := (nextArrival P (s0sE B) 0 y.1).toReal with hTdef
    set y' : ℝ × Bool := (P.mu * T, y.2) with hy'def
    have hy' : 0 < y'.1 := mul_pos P.mu_pos hTpos
    have hdT : dT P y' = T := rec_dT_mul P T hTpos y.2
    have htc : ∀ ω, timeChange P 0 (univ ×ˢ B) (consΩ y ω) = consΩ y' ω := by
      intro ω; rw [s0s_tc_eq, s0s_shirkTime]; rfl
    have hL0 : Monotone (L0 Γ T) := by
      have := (mono_shift_of_mono P Γ y' hy' ω₀ hω₀ (hmono _ (isGood_cons P y' ω₀ hy' hω₀))).2
      rwa [hdT] at this
    have hsp : stagePay P Γ (dT P y) ≤ stagePay P Γ T :=
      stagePay_mono P Γ _ _ (s0s_T_ge P _ hfin y.1) hL0
    have h1 : ∀ᵐ ω ∂(law P), discPayment P Γ sbar (timeChange P 0 (univ ×ˢ B) (consΩ y ω)) =
        stagePay P Γ T + (if ENNReal.ofReal T ≤ Γ.stop [] then
          ENNReal.ofReal (Real.exp (-(P.r * T))) *
            discPayment P (shiftC Γ (T, y.2)) sbar ω else 0) := by
      filter_upwards [ae_good P] with ω hω
      rw [htc, disc_cons_gen P Γ y' hy' ω hω (hmono _ (isGood_cons P y' ω hy' hω)), hdT]
    rw [lintegral_congr_ae h1, lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one]
    refine add_le_add hsp (le_of_eq ?_)
    simp only [hΨ']
    split_ifs with h
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← heq y.2 _ hTpos h]; rfl
    · simp
  have h2 : ∫⁻ t in stageSet (Γ.stop []), ENNReal.ofReal (P.mu * indE (s0sE B) t *
        survE P (s0sE B) t) * (ENNReal.ofReal (Real.exp (-(P.r * t))) *
          (ENNReal.ofReal P.p * D true t + ENNReal.ofReal (1 - P.p) * D false t)) ≤
      ∫⁻ y, Ψ' (nextArrival P (s0sE B) 0 y.1).toReal y.2 ∂(stepLaw P) := by
    rw [s0s_step_dist P _ he hfin Ψ' hΨ'm]
    have hsub : stageSet (Γ.stop []) ⊆ Ici 0 := fun t ht => ht.1
    refine le_trans (le_of_eq ?_) (lintegral_mono_set hsub)
    apply setLIntegral_congr_fun (measurableSet_stageSet _)
    intro t ht
    have h' : ENNReal.ofReal t ≤ Γ.stop [] := ht.2.le
    simp only [hΨ', if_pos h']
    ring
  calc _ ≤ (∫⁻ y, stagePay P Γ (dT P y) ∂(stepLaw P)) +
        ∫⁻ y, Ψ' (nextArrival P (s0sE B) 0 y.1).toReal y.2 ∂(stepLaw P) := add_le_add le_rfl h2
    _ = ∫⁻ y, (stagePay P Γ (dT P y) + Ψ' (nextArrival P (s0sE B) 0 y.1).toReal y.2)
          ∂(stepLaw P) := (lintegral_add_right _ hgm).symm
    _ ≤ _ := lintegral_mono_ae (by
          filter_upwards [rec_ae_step_pos P] with y hy using hin y hy)

lemma s0s_dev_ben (P : Params) (Γ : Contract) (B : Set ℝ) (hB : MeasurableSet B) (K : ℝ)
    (hK : B ⊆ Iic K) :
    ∫⁻ t in B ∩ stageSet (Γ.stop []),
        ENNReal.ofReal (Real.exp (-(P.r * t)) * P.c) * ENNReal.ofReal (survE P (s0sE B) t)
    ≤ ∫⁻ ω, (∫⁻ s in employed (termTime P Γ sbar (timeChange P 0 (univ ×ˢ B) ω)),
          if sT P ω 0 < s ∧ ENNReal.ofReal s ≤ shirkTime P 0 (univ ×ˢ B) ω ∧
              (normTrunc 0 ω, s - sT P ω 0) ∈ (univ ×ˢ B : Set (Omega × ℝ)) then
            ENNReal.ofReal (Real.exp (-(P.r * s)) * P.c) else 0) ∂(law P) := by
  have he := s0s_measurable_e B hB
  have hfin := s0s_T_fin P B hB K hK
  have hSm : MeasurableSet (B ∩ stageSet (Γ.stop [])) := hB.inter (measurableSet_stageSet _)
  set f : ℝ × ℝ → ℝ≥0∞ := fun q => if 0 < q.2 ∧ ENNReal.ofReal q.2 ≤ nextArrival P (s0sE B) 0 q.1
    then ENNReal.ofReal (Real.exp (-(P.r * q.2)) * P.c) else 0 with hfdef
  have hfm : Measurable f := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le (ENNReal.measurable_ofReal.comp measurable_snd)
          ((measurable_nextArrival_zero P _ he).comp measurable_fst))
    · exact ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
        (measurable_const.mul measurable_snd).neg).mul measurable_const)
  set bl : ℝ → ℝ≥0∞ := fun ε => ∫⁻ s in B ∩ stageSet (Γ.stop []), f (ε, s) with hbldef
  have hbl : Measurable bl := hfm.lintegral_prod_right'
  -- Step 1: pathwise lower bound
  have hpt : ∀ ω, IsGood P ω → bl (ω 0).1 ≤
      ∫⁻ s in employed (termTime P Γ sbar (timeChange P 0 (univ ×ˢ B) ω)),
        if sT P ω 0 < s ∧ ENNReal.ofReal s ≤ shirkTime P 0 (univ ×ˢ B) ω ∧
            (normTrunc 0 ω, s - sT P ω 0) ∈ (univ ×ˢ B : Set (Omega × ℝ)) then
          ENNReal.ofReal (Real.exp (-(P.r * s)) * P.c) else 0 := by
    intro ω hω
    have hTpos := s0s_T_pos P _ hfin (ω 0).1 (hω.1 0)
    set y' : ℝ × Bool := (P.mu * (nextArrival P (s0sE B) 0 (ω 0).1).toReal, (ω 0).2)
    have hdT : dT P y' = (nextArrival P (s0sE B) 0 (ω 0).1).toReal := rec_dT_mul P _ hTpos _
    have htc : timeChange P 0 (univ ×ˢ B) ω = consΩ y' (fun k => ω (k + 1)) := by
      rw [s0s_tc_eq, s0s_shirkTime]
    have htt := termTime_cons_gen P Γ y' (fun k => ω (k + 1)) (s0s_tail_good P ω hω)
    rw [hdT, ENNReal.ofReal_toReal (hfin _)] at htt
    simp only [hbldef]
    rw [← lintegral_indicator hSm, ← lintegral_indicator (measurableSet_employed' _)]
    refine lintegral_mono (fun s => ?_)
    by_cases hs : s ∈ B ∩ stageSet (Γ.stop [])
    · rw [indicator_of_mem hs]
      by_cases hc : 0 < s ∧ ENNReal.ofReal s ≤ nextArrival P (s0sE B) 0 (ω 0).1
      · have hemp : s ∈ employed (termTime P Γ sbar (timeChange P 0 (univ ×ˢ B) ω)) := by
          refine ⟨hc.1.le, ?_⟩
          rw [htc, htt]
          split_ifs with h
          · exact hs.2.2.le
          · exact hc.2.trans le_self_add
        rw [indicator_of_mem hemp]
        have hcond : sT P ω 0 < s ∧ ENNReal.ofReal s ≤ shirkTime P 0 (univ ×ˢ B) ω ∧
            (normTrunc 0 ω, s - sT P ω 0) ∈ (univ ×ˢ B : Set (Omega × ℝ)) := by
          rw [rec_sT_zero, s0s_shirkTime, sub_zero]
          exact ⟨hc.1, hc.2, mem_univ _, hs.1⟩
        simp only [hfdef, if_pos hc, if_pos hcond, le_refl]
      · simp only [hfdef, if_neg hc]; exact zero_le
    · rw [indicator_of_notMem hs]; exact zero_le
  -- Step 2: reduce to the first clock
  have h2 : ∫⁻ ω, bl (ω 0).1 ∂(law P) = ∫⁻ ε, bl ε ∂(expMeasure 1) := by
    rw [lintegral_law_cons P (f := fun ω : Omega => bl (ω 0).1) (hbl.comp (measurable_pi_apply 0).fst)]
    have : ∀ y : ℝ × Bool, ∫⁻ ω, bl ((consΩ y ω) 0).1 ∂(law P) = bl y.1 := by
      intro y; show ∫⁻ _ω, bl y.1 ∂(law P) = bl y.1
      rw [lintegral_const, measure_univ, mul_one]
    simp_rw [this]
    unfold stepLaw
    rw [lintegral_prod (fun y : ℝ × Bool => bl y.1) (hbl.comp measurable_fst).aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
  -- Step 3: swap
  have h3 : ∫⁻ ε, bl ε ∂(expMeasure 1) =
      ∫⁻ s in B ∩ stageSet (Γ.stop []), ∫⁻ ε, f (ε, s) ∂(expMeasure 1) := by
    simp only [hbldef]
    exact lintegral_lintegral_swap hfm.aemeasurable
  -- Step 4: survival bound
  have h4 : ∀ s, 0 < s → ENNReal.ofReal (Real.exp (-(P.r * s)) * P.c) *
      ENNReal.ofReal (survE P (s0sE B) s) ≤ ∫⁻ ε, f (ε, s) ∂(expMeasure 1) := by
    intro s hs
    have hS : expMeasure 1 (Ioi (P.mu * cumE (s0sE B) s)) = ENNReal.ofReal (survE P (s0sE B) s) :=
      expOne_Ioi _ (mul_nonneg P.mu_pos.le (cumE_nonneg _ he hs.le))
    rw [← hS, ← lintegral_indicator_const measurableSet_Ioi]
    refine lintegral_mono (fun ε => ?_)
    by_cases hε : ε ∈ Ioi (P.mu * cumE (s0sE B) s)
    · rw [indicator_of_mem hε]
      have hle : ENNReal.ofReal s ≤ nextArrival P (s0sE B) 0 ε := by
        by_contra hc
        push Not at hc
        have := (nextArrival_le_iff P _ he ε s hs.le).mp hc.le
        exact absurd hε (not_lt.mpr this)
      simp only [hfdef, if_pos (And.intro hs hle), le_refl]
    · rw [indicator_of_notMem hε]; exact zero_le
  have h0 : ∀ᵐ s ∂(volume.restrict (B ∩ stageSet (Γ.stop []))), s ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]; simp [measure_singleton]
  calc _ ≤ ∫⁻ s in B ∩ stageSet (Γ.stop []), ∫⁻ ε, f (ε, s) ∂(expMeasure 1) := by
        apply lintegral_mono_ae
        filter_upwards [h0, ae_restrict_mem hSm] with s hs0 hsS
        exact h4 s (lt_of_le_of_ne hsS.2.1 (Ne.symm hs0))
    _ = ∫⁻ ω, bl (ω 0).1 ∂(law P) := by rw [h2, h3]
    _ ≤ _ := lintegral_mono_ae (by filter_upwards [ae_good P] with ω hω using hpt ω hω)

/-! ### Deterministic identities -/

lemma s0s_ofReal_integral_le (g : ℝ → ℝ) (A : Set ℝ) (hA : MeasurableSet A)
    (hg : ∀ x ∈ A, 0 ≤ g x) :
    ENNReal.ofReal (∫ x in A, g x) ≤ ∫⁻ x in A, ENNReal.ofReal (g x) := by
  by_cases hi : IntegrableOn g A
  · rw [ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' hA).mpr (ae_of_all _ hg))]
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le

lemma s0s_psi_ge (e : ℝ → Bool) (v : ℝ) (hv : 0 ≤ v) (a : ℝ) (ha : 0 ≤ a) :
    1 ≤ Real.exp (a * (v - cumE e v)) := by
  have h := integral_indE_le e 0 v hv
  have : cumE e v ≤ v := by unfold cumE; linarith
  exact Real.one_le_exp (mul_nonneg ha (by linarith))

lemma s0s_exp_id (P : Params) (e : ℝ → Bool) (v : ℝ) :
    Real.exp (-((P.r + P.mu) * v)) * Real.exp (P.mu * (v - cumE e v)) =
      survE P e v * Real.exp (-(P.r * v)) := by
  unfold survE; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

lemma s0s_exp_id2 (P : Params) (e : ℝ → Bool) (s v : ℝ) :
    survE P e s * Real.exp (-(P.r * s)) * (P.mu * (Real.exp (-((P.r + P.mu) * (v - s))) * P.mu)) =
      P.mu * Real.exp (-((P.r + P.mu) * v)) * (P.mu * (1 - 0) * Real.exp (P.mu * (s - cumE e s))) := by
  unfold survE
  have : Real.exp (-(P.mu * cumE e s)) * Real.exp (-(P.r * s)) *
      Real.exp (-((P.r + P.mu) * (v - s))) =
      Real.exp (-((P.r + P.mu) * v)) * Real.exp (P.mu * (s - cumE e s)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc _ = P.mu * P.mu * (Real.exp (-(P.mu * cumE e s)) * Real.exp (-(P.r * s)) *
        Real.exp (-((P.r + P.mu) * (v - s)))) := by ring
    _ = _ := by rw [this]; ring

lemma s0s_tonelli (P : Params) (Γ : Contract) (B : Set ℝ) (hB : MeasurableSet B)
    (D : Bool → ℝ → ℝ≥0∞) (hD : ∀ m, Measurable (D m))
    (heqD : ∀ m t, 0 < t → ENNReal.ofReal t ≤ Γ.stop [] → EPay P (shiftC Γ (t, m)) = D m t) :
    ∫⁻ t in B ∩ stageSet (Γ.stop []), ENNReal.ofReal (survE P (s0sE B) t * Real.exp (-(P.r * t))) *
        (ENNReal.ofReal P.mu * ENNReal.ofReal (Wnp P (Γ.stop []) (Jv P Γ true) (Jv P Γ false) t))
    ≤ ∫⁻ v in stageSet (Γ.stop []), ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * v))) *
        (ENNReal.ofReal P.p * D true v + ENNReal.ofReal (1 - P.p) * D false v) *
        ENNReal.ofReal (Real.exp (P.mu * (v - cumE (s0sE B) v)) - 1) := by
  have hmu := P.mu_pos
  have hp := P.p_pos
  have hp1 := P.p_lt_one
  have he := s0s_measurable_e B hB
  set S := stageSet (Γ.stop []) with hSdef
  have hSm : MeasurableSet S := measurableSet_stageSet _
  set Qm : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal P.p * D true t + ENNReal.ofReal (1 - P.p) * D false t
    with hQm
  have hQmm : Measurable Qm := (measurable_const.mul (hD true)).add (measurable_const.mul (hD false))
  -- the no-payment promise as a lower integral
  have hW : ∀ s ∈ B ∩ S, ENNReal.ofReal (Wnp P (Γ.stop []) (Jv P Γ true) (Jv P Γ false) s) ≤
      ∫⁻ v in S ∩ Ici s, ENNReal.ofReal (Real.exp (-((P.r + P.mu) * (v - s)))) *
        (ENNReal.ofReal P.mu * Qm v) := by
    intro s hs
    unfold Wnp
    refine (s0s_ofReal_integral_le _ _ (hSm.inter measurableSet_Ici) (fun v _ => ?_)).trans ?_
    · have h1 : 0 ≤ Jv P Γ true v := ENNReal.toReal_nonneg
      have h2 : 0 ≤ Jv P Γ false v := ENNReal.toReal_nonneg
      have : 0 ≤ P.p * Jv P Γ true v + (1 - P.p) * Jv P Γ false v := by
        have := mul_nonneg hp.le h1; have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - P.p) h2; linarith
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hmu.le this)
    · have h0 : ∀ᵐ v ∂(volume.restrict (S ∩ Ici s)), v ≠ 0 := by
        apply ae_restrict_of_ae; rw [ae_iff]; simp [measure_singleton]
      apply lintegral_mono_ae
      filter_upwards [h0, ae_restrict_mem (hSm.inter measurableSet_Ici)] with v hv0 hv
      have hvpos : 0 < v := lt_of_le_of_ne hv.1.1 (Ne.symm hv0)
      have hvθ : ENNReal.ofReal v ≤ Γ.stop [] := hv.1.2.le
      have h1 : 0 ≤ Jv P Γ true v := ENNReal.toReal_nonneg
      have h2 : 0 ≤ Jv P Γ false v := ENNReal.toReal_nonneg
      have hJu : ENNReal.ofReal (Jv P Γ true v) ≤ D true v := by
        rw [← heqD true v hvpos hvθ]; exact ENNReal.ofReal_toReal_le
      have hJo : ENNReal.ofReal (Jv P Γ false v) ≤ D false v := by
        rw [← heqD false v hvpos hvθ]; exact ENNReal.ofReal_toReal_le
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul hmu.le]
      gcongr
      calc ENNReal.ofReal (P.p * Jv P Γ true v + (1 - P.p) * Jv P Γ false v)
          ≤ ENNReal.ofReal (P.p * Jv P Γ true v) + ENNReal.ofReal ((1 - P.p) * Jv P Γ false v) :=
            ENNReal.ofReal_add_le
        _ = ENNReal.ofReal P.p * ENNReal.ofReal (Jv P Γ true v) +
            ENNReal.ofReal (1 - P.p) * ENNReal.ofReal (Jv P Γ false v) := by
            rw [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_mul (by linarith)]
        _ ≤ Qm v := by simp only [hQm]; gcongr
  -- the kernel
  set H : ℝ → ℝ → ℝ≥0∞ := fun s v => if s ∈ B ∧ s ∈ S ∧ v ∈ S ∧ s ≤ v then
    ENNReal.ofReal (survE P (s0sE B) s * Real.exp (-(P.r * s))) *
      (ENNReal.ofReal P.mu * (ENNReal.ofReal (Real.exp (-((P.r + P.mu) * (v - s)))) *
        (ENNReal.ofReal P.mu * Qm v))) else 0 with hHdef
  have hHm : Measurable (Function.uncurry H) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (hB.preimage measurable_fst).inter ((hSm.preimage measurable_fst).inter
        ((hSm.preimage measurable_snd).inter (measurableSet_le measurable_fst measurable_snd)))
    · refine (ENNReal.measurable_ofReal.comp (((continuous_survE P _ he).measurable.comp
        measurable_fst).mul (Real.measurable_exp.comp (measurable_const.mul measurable_fst).neg))).mul
        (measurable_const.mul ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (measurable_snd.sub measurable_fst)).neg)).mul
          (measurable_const.mul (hQmm.comp measurable_snd))))
  have step1 : ∫⁻ t in B ∩ S, ENNReal.ofReal (survE P (s0sE B) t * Real.exp (-(P.r * t))) *
        (ENNReal.ofReal P.mu * ENNReal.ofReal (Wnp P (Γ.stop []) (Jv P Γ true) (Jv P Γ false) t))
      ≤ ∫⁻ s, ∫⁻ v, H s v := by
    rw [← lintegral_indicator (hB.inter hSm)]
    refine lintegral_mono (fun s => ?_)
    by_cases hs : s ∈ B ∩ S
    · rw [indicator_of_mem hs]
      have : ∫⁻ v, H s v = ENNReal.ofReal (survE P (s0sE B) s * Real.exp (-(P.r * s))) *
          (ENNReal.ofReal P.mu * ∫⁻ v in S ∩ Ici s,
            ENNReal.ofReal (Real.exp (-((P.r + P.mu) * (v - s)))) * (ENNReal.ofReal P.mu * Qm v)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator (hSm.inter measurableSet_Ici)]
        refine lintegral_congr (fun v => ?_)
        by_cases hv : v ∈ S ∩ Ici s
        · rw [indicator_of_mem hv]
          simp only [hHdef]
          rw [if_pos ⟨hs.1, hs.2, hv.1, hv.2⟩]
        · rw [indicator_of_notMem hv]
          simp only [hHdef]
          rw [if_neg]
          rintro ⟨-, -, h1, h2⟩; exact hv ⟨h1, h2⟩
      rw [this]
      gcongr
      exact hW s hs
    · rw [indicator_of_notMem hs]; exact zero_le
  have step2 : ∫⁻ v, ∫⁻ s, H s v ≤ ∫⁻ v in S, ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * v))) *
        Qm v * ENNReal.ofReal (Real.exp (P.mu * (v - cumE (s0sE B) v)) - 1) := by
    rw [← lintegral_indicator hSm]
    refine lintegral_mono (fun v => le_of_eq ?_)
    by_cases hv : v ∈ S
    · rw [indicator_of_mem hv]
      set k : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (P.mu * (1 - indE (s0sE B) s) *
        Real.exp (P.mu * (s - cumE (s0sE B) s))) with hk
      have hkm : Measurable k := ENNReal.measurable_ofReal.comp
        ((measurable_const.mul (measurable_const.sub (measurable_indE _ he))).mul
          (Real.measurable_exp.comp (measurable_const.mul (measurable_id.sub
            (continuous_cumE _ he).measurable))))
      rw [← s0s_psi P _ he v hv.1, ← lintegral_const_mul _ hkm, ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr (fun s => ?_)
      by_cases hs : s ∈ Icc 0 v
      · rw [indicator_of_mem hs]
        have hsS : s ∈ S := ⟨hs.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.2) hv.2⟩
        by_cases hsB : s ∈ B
        · simp only [hHdef, hk]
          rw [if_pos ⟨hsB, hsS, hv, hs.2⟩, s0s_indE, if_pos hsB]
          have ha : 0 ≤ survE P (s0sE B) s * Real.exp (-(P.r * s)) :=
            mul_nonneg (survE_nonneg _ _ _) (Real.exp_pos _).le
          have hc1 : 0 ≤ P.mu * Real.exp (-((P.r + P.mu) * v)) := by positivity
          calc ENNReal.ofReal (survE P (s0sE B) s * Real.exp (-(P.r * s))) *
                (ENNReal.ofReal P.mu * (ENNReal.ofReal (Real.exp (-((P.r + P.mu) * (v - s)))) *
                  (ENNReal.ofReal P.mu * Qm v)))
              = ENNReal.ofReal (survE P (s0sE B) s * Real.exp (-(P.r * s)) *
                  (P.mu * (Real.exp (-((P.r + P.mu) * (v - s))) * P.mu))) * Qm v := by
                rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hmu.le,
                  ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
            _ = ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * v)) *
                  (P.mu * (1 - 0) * Real.exp (P.mu * (s - cumE (s0sE B) s)))) * Qm v := by
                rw [s0s_exp_id2]
            _ = _ := by rw [ENNReal.ofReal_mul hc1]; ring
        · simp only [hHdef, hk, s0s_indE, if_neg hsB, sub_self, mul_zero, zero_mul,
            ENNReal.ofReal_zero]
          simp [hsB]
      · rw [indicator_of_notMem hs]
        simp only [hHdef]
        rw [if_neg]
        rintro ⟨-, h1, -, h2⟩; exact hs ⟨h1.1, h2⟩
    · rw [indicator_of_notMem hv]
      have : ∀ s, H s v = 0 := fun s => by
        simp only [hHdef]; rw [if_neg]; rintro ⟨-, -, h, -⟩; exact hv h
      simp [this]
  calc _ ≤ ∫⁻ s, ∫⁻ v, H s v := step1
    _ = ∫⁻ v, ∫⁻ s, H s v := lintegral_lintegral_swap hHm.aemeasurable
    _ ≤ _ := step2

lemma s0s_combine (E SP0 A0 X Ben X2 X3 Fi A1 Y2 Y Dd Bb U : ℝ≥0∞) (h1 : E ≤ SP0 + A0)
    (h3 : X ≤ Ben + X2) (h4 : X2 ≤ X3) (h4c : A0 + X3 = Fi) (h4d : Fi ≤ A1 + Y2) (h4e : Y2 ≤ Y)
    (h2a : SP0 + A1 ≤ Dd) (h2b : Ben ≤ Bb) (hu : Dd + Bb ≤ U) : E + X ≤ U + Y := by
  calc E + X ≤ (SP0 + A0) + (Ben + X3) := add_le_add h1 (h3.trans (add_le_add le_rfl h4))
    _ = SP0 + Ben + (A0 + X3) := by ring
    _ = SP0 + Ben + Fi := by rw [h4c]
    _ ≤ SP0 + Ben + (A1 + Y) := add_le_add le_rfl (h4d.trans (add_le_add le_rfl h4e))
    _ = (SP0 + A1) + Ben + Y := by ring
    _ ≤ (Dd + Bb) + Y := add_le_add (add_le_add h2a h2b) le_rfl
    _ ≤ U + Y := add_le_add hu le_rfl

/-- Shirking on a bounded set `B` of first-stage times: the saved cost `c` plus the delayed
continuation, against the lost arrival intensity. Here `φ_B(t) = e^{-µ |[0,t] \ B|}` is the
probability that the first arrival has not occurred by `t`. -/
theorem stage0_shirk (P : Params) (Γ : Contract) (hT : TreeOK P Γ) (hfin : EPay P Γ ≠ ⊤)
    (B : Set ℝ) (hB : MeasurableSet B) (K : ℝ) (hK : B ⊆ Iic K) :
    (∫⁻ ω, discPayment P Γ sbar ω ∂(law P)) +
      ∫⁻ t in B ∩ stageSet (Γ.stop []),
        ENNReal.ofReal (Real.exp (-(P.mu * (volume (Icc 0 t \ B)).toReal)) *
          Real.exp (-(P.r * t))) *
          ENNReal.ofReal (P.c + P.mu * Wnp P (Γ.stop []) (Jv P Γ true) (Jv P Γ false) t)
    ≤ (∫⁻ ω, payoff P Γ (shirkStrat P 0 (univ ×ˢ B)) ω ∂(law P)) +
      ∫⁻ t in B ∩ stageSet (Γ.stop []),
        ENNReal.ofReal (Real.exp (-(P.mu * (volume (Icc 0 t \ B)).toReal)) *
          Real.exp (-(P.r * t))) *
          ENNReal.ofReal (P.mu * (P.p * Jv P Γ true t + (1 - P.p) * Jv P Γ false t)) := by
  have hmu := P.mu_pos
  have hp := P.p_pos
  have hp1 := P.p_lt_one
  have hc := P.c_pos
  have he := s0s_measurable_e B hB
  have hV : MeasurableSet (univ ×ˢ B : Set (Omega × ℝ)) := MeasurableSet.univ.prod hB
  have hK' : ∀ (z : Omega) (t : ℝ), (z, t) ∈ (univ ×ˢ B : Set (Omega × ℝ)) → t ≤ K :=
    fun z t h => hK h.2
  choose R C D hR hC hD heq using fun m => rec_shift_mods P Γ hT m
  have heqD : ∀ m t, 0 < t → ENNReal.ofReal t ≤ Γ.stop [] → EPay P (shiftC Γ (t, m)) = D m t :=
    fun m t ht hθ => (heq m t ht hθ).2.2
  have hSm : MeasurableSet (stageSet (Γ.stop [])) := measurableSet_stageSet _
  have hQmm : Measurable (fun t => ENNReal.ofReal P.p * D true t +
      ENNReal.ofReal (1 - P.p) * D false t) :=
    (measurable_const.mul (hD true)).add (measurable_const.mul (hD false))
  have hA0 : ∫⁻ t in stageSet (Γ.stop []),
        ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) *
          (ENNReal.ofReal P.p * EPay P (shiftC Γ (t, true)) +
            ENNReal.ofReal (1 - P.p) * EPay P (shiftC Γ (t, false))) =
      ∫⁻ t in stageSet (Γ.stop []), ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) *
          (ENNReal.ofReal P.p * D true t + ENNReal.ofReal (1 - P.p) * D false t) := by
    apply lintegral_congr_ae
    filter_upwards [rec_ae_stage_pos (Γ.stop [])] with t ht
    rw [heqD true t ht.1 ht.2, heqD false t ht.1 ht.2]
  have hcm : Measurable (fun t : ℝ => ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t)))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  -- finiteness of the post-event values
  have hfinD : ∀ᵐ t ∂(volume.restrict (stageSet (Γ.stop []))), D true t ≠ ⊤ ∧ D false t ≠ ⊤ := by
    have hle := EPay_rec_ge P Γ hT
    rw [hA0] at hle
    have hne := ne_top_of_le_ne_top hfin hle
    filter_upwards [ae_lt_top (hcm.mul hQmm) hne] with t ht
    simp only [Pi.mul_apply] at ht
    have hc0 : ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hp0 : ENNReal.ofReal P.p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
    have hq0 : ENNReal.ofReal (1 - P.p) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    constructor
    · intro htop
      rw [htop, ENNReal.mul_top hp0, top_add, ENNReal.mul_top hc0] at ht
      exact lt_irrefl _ ht
    · intro htop
      rw [htop, ENNReal.mul_top hq0, add_top, ENNReal.mul_top hc0] at ht
      exact lt_irrefl _ ht
  have h1 := s0s_sbar P Γ hT
  rw [hA0] at h1
  have h2a := s0s_dev_disc P Γ hT B hB K hK D hD heqD
  have h2b := s0s_dev_ben P Γ B hB K hK
  have h4 := s0s_tonelli P Γ B hB D hD heqD
  -- (3) splitting off the saved cost
  have hBenm : Measurable (fun t => ENNReal.ofReal (Real.exp (-(P.r * t)) * P.c) *
      ENNReal.ofReal (survE P (s0sE B) t)) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (ENNReal.measurable_ofReal.comp (continuous_survE P _ he).measurable)
  have h3 : ∫⁻ t in B ∩ stageSet (Γ.stop []),
        ENNReal.ofReal (Real.exp (-(P.mu * (volume (Icc 0 t \ B)).toReal)) *
          Real.exp (-(P.r * t))) *
          ENNReal.ofReal (P.c + P.mu * Wnp P (Γ.stop []) (Jv P Γ true) (Jv P Γ false) t) ≤
      (∫⁻ t in B ∩ stageSet (Γ.stop []),
        ENNReal.ofReal (Real.exp (-(P.r * t)) * P.c) * ENNReal.ofReal (survE P (s0sE B) t)) +
      ∫⁻ t in B ∩ stageSet (Γ.stop []),
        ENNReal.ofReal (survE P (s0sE B) t * Real.exp (-(P.r * t))) *
        (ENNReal.ofReal P.mu * ENNReal.ofReal (Wnp P (Γ.stop []) (Jv P Γ true) (Jv P Γ false) t)) := by
    rw [← lintegral_add_left hBenm]
    apply setLIntegral_mono' (hB.inter hSm)
    intro t ht
    rw [← s0s_survE P B hB t ht.2.1]
    have hse : 0 ≤ survE P (s0sE B) t * Real.exp (-(P.r * t)) :=
      mul_nonneg (survE_nonneg _ _ _) (Real.exp_pos _).le
    have hec : 0 ≤ Real.exp (-(P.r * t)) * P.c := mul_nonneg (Real.exp_pos _).le hc.le
    calc ENNReal.ofReal (survE P (s0sE B) t * Real.exp (-(P.r * t))) *
          ENNReal.ofReal (P.c + P.mu * Wnp P (Γ.stop []) (Jv P Γ true) (Jv P Γ false) t)
        ≤ ENNReal.ofReal (survE P (s0sE B) t * Real.exp (-(P.r * t))) *
          (ENNReal.ofReal P.c + ENNReal.ofReal P.mu *
            ENNReal.ofReal (Wnp P (Γ.stop []) (Jv P Γ true) (Jv P Γ false) t)) := by
          gcongr
          rw [← ENNReal.ofReal_mul hmu.le]
          exact ENNReal.ofReal_add_le
      _ = _ := by
          rw [mul_add]
          congr 1
          rw [← ENNReal.ofReal_mul hse, ← ENNReal.ofReal_mul hec]
          congr 1; ring
  -- (4c) combining the direct and the delayed continuation
  have h4c : (∫⁻ t in stageSet (Γ.stop []), ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) *
          (ENNReal.ofReal P.p * D true t + ENNReal.ofReal (1 - P.p) * D false t)) +
      (∫⁻ v in stageSet (Γ.stop []), ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * v))) *
        (ENNReal.ofReal P.p * D true v + ENNReal.ofReal (1 - P.p) * D false v) *
        ENNReal.ofReal (Real.exp (P.mu * (v - cumE (s0sE B) v)) - 1)) =
      ∫⁻ v in stageSet (Γ.stop []), ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * v)) *
        Real.exp (P.mu * (v - cumE (s0sE B) v))) *
        (ENNReal.ofReal P.p * D true v + ENNReal.ofReal (1 - P.p) * D false v) := by
    have hA0m : Measurable (fun t => ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) *
        (ENNReal.ofReal P.p * D true t + ENNReal.ofReal (1 - P.p) * D false t)) := hcm.mul hQmm
    rw [← lintegral_add_left hA0m]
    apply setLIntegral_congr_fun hSm
    intro v hv
    have hψ1 := s0s_psi_ge (s0sE B) v hv.1 P.mu hmu.le
    have hψ : ENNReal.ofReal (Real.exp (P.mu * (v - cumE (s0sE B) v))) =
        ENNReal.ofReal (Real.exp (P.mu * (v - cumE (s0sE B) v)) - 1) + 1 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) zero_le_one]
      congr 1; ring
    simp only
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ P.mu * Real.exp (-((P.r + P.mu) * v))), hψ]
    ring
  -- (4d) splitting the stage according to `B`
  have h4d : ∫⁻ v in stageSet (Γ.stop []), ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * v)) *
        Real.exp (P.mu * (v - cumE (s0sE B) v))) *
        (ENNReal.ofReal P.p * D true v + ENNReal.ofReal (1 - P.p) * D false v) ≤
      (∫⁻ t in stageSet (Γ.stop []), ENNReal.ofReal (P.mu * indE (s0sE B) t * survE P (s0sE B) t) *
        (ENNReal.ofReal (Real.exp (-(P.r * t))) *
          (ENNReal.ofReal P.p * D true t + ENNReal.ofReal (1 - P.p) * D false t))) +
      ∫⁻ t in B ∩ stageSet (Γ.stop []),
        ENNReal.ofReal (survE P (s0sE B) t * Real.exp (-(P.r * t))) *
        (ENNReal.ofReal P.mu * (ENNReal.ofReal P.p * D true t + ENNReal.ofReal (1 - P.p) * D false t)) := by
    have hA1m : Measurable (fun t => ENNReal.ofReal (P.mu * indE (s0sE B) t * survE P (s0sE B) t) *
        (ENNReal.ofReal (Real.exp (-(P.r * t))) *
          (ENNReal.ofReal P.p * D true t + ENNReal.ofReal (1 - P.p) * D false t))) :=
      (ENNReal.measurable_ofReal.comp ((measurable_const.mul (measurable_indE _ he)).mul
        (continuous_survE P _ he).measurable)).mul ((measurable_expneg' P.r).mul hQmm)
    rw [← Measure.restrict_restrict hB, ← lintegral_indicator hB, ← lintegral_add_left hA1m]
    apply setLIntegral_mono' hSm
    intro v hv
    have hid : P.mu * Real.exp (-((P.r + P.mu) * v)) * Real.exp (P.mu * (v - cumE (s0sE B) v)) =
        P.mu * (survE P (s0sE B) v * Real.exp (-(P.r * v))) := by
      rw [mul_assoc, s0s_exp_id]
    have hse : 0 ≤ survE P (s0sE B) v * Real.exp (-(P.r * v)) :=
      mul_nonneg (survE_nonneg _ _ _) (Real.exp_pos _).le
    by_cases hvB : v ∈ B
    · rw [indicator_of_mem hvB, s0s_indE, if_pos hvB, mul_zero, zero_mul, ENNReal.ofReal_zero,
        zero_mul, zero_add, hid, ENNReal.ofReal_mul hmu.le]
      apply le_of_eq; ring
    · rw [indicator_of_notMem hvB, s0s_indE, if_neg hvB, add_zero, hid, mul_one]
      have e1 : ENNReal.ofReal (P.mu * (survE P (s0sE B) v * Real.exp (-(P.r * v)))) =
          ENNReal.ofReal P.mu * ENNReal.ofReal (survE P (s0sE B) v) *
            ENNReal.ofReal (Real.exp (-(P.r * v))) := by
        rw [ENNReal.ofReal_mul hmu.le, ENNReal.ofReal_mul (survE_nonneg _ _ _), mul_assoc]
      have e2 : ENNReal.ofReal (P.mu * survE P (s0sE B) v) =
          ENNReal.ofReal P.mu * ENNReal.ofReal (survE P (s0sE B) v) := ENNReal.ofReal_mul hmu.le
      rw [e1, e2]
      apply le_of_eq; ring
  -- (4e) identifying the post-event values
  have h4e : ∫⁻ t in B ∩ stageSet (Γ.stop []),
        ENNReal.ofReal (survE P (s0sE B) t * Real.exp (-(P.r * t))) *
        (ENNReal.ofReal P.mu * (ENNReal.ofReal P.p * D true t + ENNReal.ofReal (1 - P.p) * D false t)) ≤
      ∫⁻ t in B ∩ stageSet (Γ.stop []),
        ENNReal.ofReal (Real.exp (-(P.mu * (volume (Icc 0 t \ B)).toReal)) *
          Real.exp (-(P.r * t))) *
          ENNReal.ofReal (P.mu * (P.p * Jv P Γ true t + (1 - P.p) * Jv P Γ false t)) := by
    have h0 : ∀ᵐ t ∂(volume.restrict (B ∩ stageSet (Γ.stop []))), t ≠ 0 := by
      apply ae_restrict_of_ae; rw [ae_iff]; simp [measure_singleton]
    have hf' : ∀ᵐ t ∂(volume.restrict (B ∩ stageSet (Γ.stop []))),
        t ∈ stageSet (Γ.stop []) → D true t ≠ ⊤ ∧ D false t ≠ ⊤ :=
      ae_restrict_of_ae ((ae_restrict_iff' hSm).mp hfinD)
    apply lintegral_mono_ae
    filter_upwards [h0, ae_restrict_mem (hB.inter hSm), hf'] with t ht0 ht hft
    obtain ⟨hu, ho⟩ := hft ht.2
    have htpos : 0 < t := lt_of_le_of_ne ht.2.1 (Ne.symm ht0)
    have htθ : ENNReal.ofReal t ≤ Γ.stop [] := ht.2.2.le
    rw [← s0s_survE P B hB t ht.2.1]
    unfold Jv
    rw [heqD true t htpos htθ, heqD false t htpos htθ]
    have hq : (0:ℝ) ≤ 1 - P.p := by linarith
    have key : ENNReal.ofReal (P.mu * (P.p * (D true t).toReal + (1 - P.p) * (D false t).toReal)) =
        ENNReal.ofReal P.mu * (ENNReal.ofReal P.p * D true t + ENNReal.ofReal (1 - P.p) * D false t) := by
      rw [ENNReal.ofReal_mul hmu.le, ENNReal.ofReal_add (mul_nonneg hp.le ENNReal.toReal_nonneg)
        (mul_nonneg hq ENNReal.toReal_nonneg), ENNReal.ofReal_mul hp.le, ENNReal.ofReal_mul hq,
        ENNReal.ofReal_toReal hu, ENNReal.ofReal_toReal ho]
    rw [key]
  refine s0s_combine _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h3 h4 h4c h4d h4e h2a h2b ?_
  refine le_trans (le_lintegral_add _ _) (le_of_eq ?_)
  apply lintegral_congr_ae
  filter_upwards [ae_good P] with ω hω
  convert (payoff_shirk P Γ 0 (univ ×ˢ B) hV K hK' ω hω).symm using 3
  funext s
  split_ifs <;> rfl

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/F4AsmHide.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set Filter
open scoped ENNReal

open Classical

/-! ### Joined paths: elementary identities -/

lemma join_apply_n (n : ℕ) (z ω : Omega) : join n z ω n = ω 0 := by simp [join]

lemma normTrunc_join (n : ℕ) (z ω : Omega) : normTrunc n (join n z ω) = normTrunc n z := by
  funext k; by_cases hk : k < n <;> simp [normTrunc, join, hk]

lemma normTrunc_idem (n : ℕ) (z : Omega) : normTrunc n (normTrunc n z) = normTrunc n z := by
  funext k; by_cases hk : k < n <;> simp [normTrunc, hk]

lemma posPrefix_normTrunc (n : ℕ) (z : Omega) (hz : ∀ k < n, 0 < (z k).1) :
    ∀ k < n, 0 < (normTrunc n z k).1 := by
  intro k hk; simp [normTrunc, hk, hz k hk]

lemma sT_join_le (P : Params) (n : ℕ) (z ω : Omega) (k : ℕ) (hk : k ≤ n) :
    sT P (join n z ω) k = sT P z k := by
  unfold sT
  apply Finset.sum_congr rfl
  intro j hj
  have : j < n := by have := Finset.mem_range.mp hj; omega
  simp [join, this]

lemma sT_join_succ (P : Params) (n : ℕ) (z ω : Omega) :
    sT P (join n z ω) (n + 1) = sT P z n + dT P (ω 0) := by
  have h : sT P (join n z ω) (n + 1) = sT P (join n z ω) n + dT P (join n z ω n) := by
    unfold sT dT; rw [Finset.sum_range_succ]
  rw [h, sT_join_le P n z ω n le_rfl, join_apply_n]

lemma mergeAt_join (n : ℕ) (z ω : Omega) : mergeAt n (join n z ω) = join n z (mergeAt 0 ω) := by
  funext k
  rcases lt_trichotomy k n with h | h | h
  · simp [mergeAt, join, h]
  · subst h; simp [mergeAt, join]
  · have h1 : ¬ k < n := by omega
    have h2 : k ≠ n := by omega
    have h3 : ¬ k + 1 < n := by omega
    have h4 : k - n ≠ 0 := by omega
    simp only [mergeAt, join, if_neg h1, if_neg h2, if_neg h3, if_neg h4,
      if_neg (show ¬ (k - n < 0) by omega)]
    congr 1; omega

lemma wtL_ne_top (P : Params) (n : ℕ) (γ : Contract) (z : Omega) : wtL P n γ z ≠ ⊤ := by
  unfold wtL; split_ifs
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

lemma wtL_pos (P : Params) (n : ℕ) (γ : Contract) (z : Omega) (ha : aliveLe P n γ z) :
    0 < wtL P n γ z := by
  unfold wtL; rw [if_pos ha]; exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

lemma u_sbar_eq (P : Params) (γ : Contract) :
    u P γ sbar = ∫⁻ ω, discPayment P γ sbar ω ∂(law P) := by
  unfold u; simp only [divertedCash_sbar, shirk_sbar, zero_add, add_zero]

/-- The agent's gain from hiding the first arrival (of a stage-0 contract). -/
noncomputable def hideGain (P : Params) (Γ : Contract) (ω : Omega) : ℝ≥0∞ :=
  if ENNReal.ofReal (dT P (ω 0)) ≤ termTime P Γ sbar (mergeAt 0 ω) then
    ENNReal.ofReal (Real.exp (-(P.r * dT P (ω 0))) * P.Ru) else 0

/-- Stage-`n` hide payoff along a joined path. -/
noncomputable def hideH (P : Params) (Γ : Contract) (B : Set ℝ) (ω : Omega) : ℝ≥0∞ :=
  if (ω 0).2 = true ∧ dT P (ω 0) ∈ B then
    hideGain P Γ ω + discPayment P Γ sbar (mergeAt 0 ω)
  else discPayment P Γ sbar ω

lemma measurableSet_firstIn (P : Params) (B : Set ℝ) (hB : MeasurableSet B) :
    MeasurableSet {ω : Omega | (ω 0).2 = true ∧ dT P (ω 0) ∈ B} := by
  have hd : Measurable (fun ω : Omega => dT P (ω 0)) := by
    unfold dT
    exact (((measurable_pi_apply 0).fst).max measurable_const).div_const _
  exact ((measurable_pi_apply 0).snd (measurableSet_singleton true)).inter (hd hB)


lemma measurable_mergeAt (n : ℕ) : Measurable (mergeAt n) := by
  rw [measurable_pi_iff]
  intro k
  by_cases hk : k < n
  · simp only [mergeAt, if_pos hk]; exact measurable_pi_apply k
  · by_cases hk2 : k = n
    · subst hk2
      simp only [mergeAt, lt_irrefl, if_false, if_true]
      exact ((((measurable_pi_apply k).fst).max measurable_const).add
        (((measurable_pi_apply (k + 1)).fst).max measurable_const)).prodMk
        (measurable_pi_apply (k + 1)).snd
    · simp only [mergeAt, if_neg hk, if_neg hk2]; exact measurable_pi_apply (k + 1)

lemma measurable_dT0 (P : Params) (k : ℕ) : Measurable (fun ω : Omega => dT P (ω k)) := by
  unfold dT
  exact (((measurable_pi_apply k).fst).max measurable_const).div_const _

theorem aemeasurable_payoff_hide (P : Params) (γ : Contract) (hT : TreeOK P γ) (n : ℕ)
    (V : Set (Omega × ℝ)) (hV : MeasurableSet V) :
    AEMeasurable (payoff P γ (hideStrat P n V)) (law P) := by
  obtain ⟨D, hD, hDeq⟩ := disc_ae_eq_of_treeOK P γ hT
  obtain ⟨-, ⟨τ0, hτ0, hτ0eq⟩, -⟩ := hT
  have hcond : MeasurableSet {ω : Omega | (ω n).2 = true ∧ (normTrunc n ω, dT P (ω n)) ∈ V} :=
    ((measurable_pi_apply n).snd (measurableSet_singleton true)).inter
      (((normTrunc_measurable n).prodMk (measurable_dT0 P n)) hV)
  refine ⟨fun ω => if (ω n).2 = true ∧ (normTrunc n ω, dT P (ω n)) ∈ V then
      (if ENNReal.ofReal (sT P ω (n + 1)) ≤ τ0 (mergeAt n ω) then
        ENNReal.ofReal (Real.exp (-(P.r * sT P ω (n + 1))) * P.Ru) else 0) + D (mergeAt n ω)
      else D ω, ?_, ?_⟩
  · refine Measurable.ite hcond (Measurable.add (Measurable.ite
      (measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_sT P (n + 1)))
        (hτ0.comp (measurable_mergeAt n)))
        (ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
          ((measurable_sT P (n + 1)).const_mul P.r).neg).mul_const _)) measurable_const)
      (hD.comp (measurable_mergeAt n))) hD
  · filter_upwards [ae_good P] with ω hω
    have hm := merge_good P n ω hω
    rw [payoff_hide P γ n V ω hω, hτ0eq _ hm, hDeq _ hm, hDeq ω hω]

/-- Expected discounted continuation payments dominate the stage integral of the `u`-value. -/
theorem jv_stage_le_EPay (P : Params) (Γ : Contract) (hΓ : TreeOK P Γ) (B : Set ℝ)
    (hB : B ⊆ {t | 0 < t ∧ ENNReal.ofReal t ≤ Γ.stop []}) :
    ∫⁻ t in B, ENNReal.ofReal (P.mu * P.p * Real.exp (-((P.r + P.mu) * t))) *
      ENNReal.ofReal (Jv P Γ true t) ≤ EPay P Γ := by
  refine le_trans ?_ (EPay_rec_ge P Γ hΓ)
  calc _ ≤ ∫⁻ t in {t | 0 < t ∧ ENNReal.ofReal t ≤ Γ.stop []},
        ENNReal.ofReal (P.mu * P.p * Real.exp (-((P.r + P.mu) * t))) *
          ENNReal.ofReal (Jv P Γ true t) := lintegral_mono_set hB
    _ = ∫⁻ t in stageSet (Γ.stop []),
        ENNReal.ofReal (P.mu * P.p * Real.exp (-((P.r + P.mu) * t))) *
          ENNReal.ofReal (Jv P Γ true t) := setLIntegral_congr (stage_ae_eq _)
    _ ≤ _ := by
        apply lintegral_mono
        intro t
        dsimp only
        have h1 : ENNReal.ofReal (P.mu * P.p * Real.exp (-((P.r + P.mu) * t))) =
            ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) * ENNReal.ofReal P.p := by
          rw [← ENNReal.ofReal_mul (mul_nonneg P.mu_pos.le (Real.exp_pos _).le)]; congr 1; ring
        rw [h1, mul_assoc]
        gcongr
        refine le_trans ?_ le_self_add
        gcongr
        exact ENNReal.ofReal_toReal_le


section Asm
variable (P : Params) (γ : Contract) (hT : TreeOK P γ) (n : ℕ)
include hT

theorem disc_join (z ω : Omega) (hz : ∀ k < n, 0 < (z k).1) (hω : IsGood P ω) :
    discPayment P γ sbar (join n z ω) =
      Pre P n γ z + wtL P n γ z * discPayment P (Gam P n γ z) sbar ω :=
  nfold_disc P n γ z ω hz hω (hT.1 _ (isGood_join P n z ω hz hω))

theorem payoff_hide_join (V : Set (Omega × ℝ)) (z ω : Omega) (hz : ∀ k < n, 0 < (z k).1)
    (hω : IsGood P ω) :
    payoff P γ (hideStrat P n V) (join n z ω) =
      Pre P n γ z + wtL P n γ z * hideH P (Gam P n γ z) {t | (normTrunc n z, t) ∈ V} ω := by
  have hx := isGood_join P n z ω hz hω
  have hm0 := merge_good P 0 ω hω
  have hxm := isGood_join P n z _ hz hm0
  rw [payoff_hide P γ n V _ hx, join_apply_n, normTrunc_join]
  unfold hideH
  by_cases hc : (ω 0).2 = true ∧ (normTrunc n z, dT P (ω 0)) ∈ V
  · rw [if_pos hc, if_pos (show (ω 0).2 = true ∧ dT P (ω 0) ∈ {t | (normTrunc n z, t) ∈ V} from hc),
      mergeAt_join, sT_join_succ, nfold_disc P n γ z (mergeAt 0 ω) hz hm0 (hT.1 _ hxm)]
    by_cases ha : aliveLe P n γ z
    · rw [termTime_join_of_aliveLe P n γ z _ hz hm0 ha]
      unfold hideGain
      have hw : wtL P n γ z = ENNReal.ofReal (Real.exp (-(P.r * sT P z n))) := by
        unfold wtL; rw [if_pos ha]
      have hiff : ENNReal.ofReal (sT P z n + dT P (ω 0)) ≤
          ENNReal.ofReal (sT P z n) + termTime P (Gam P n γ z) sbar (mergeAt 0 ω) ↔
          ENNReal.ofReal (dT P (ω 0)) ≤ termTime P (Gam P n γ z) sbar (mergeAt 0 ω) := by
        rw [ENNReal.ofReal_add (sT_nonneg P z n) (dT_nonneg P _),
          ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top]
      have he : ENNReal.ofReal (Real.exp (-(P.r * (sT P z n + dT P (ω 0)))) * P.Ru) =
          ENNReal.ofReal (Real.exp (-(P.r * sT P z n))) *
            ENNReal.ofReal (Real.exp (-(P.r * dT P (ω 0))) * P.Ru) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [hw]
      by_cases h1 : ENNReal.ofReal (dT P (ω 0)) ≤ termTime P (Gam P n γ z) sbar (mergeAt 0 ω)
      · rw [if_pos (hiff.mpr h1), if_pos h1, he]; ring
      · rw [if_neg (fun h => h1 (hiff.mp h)), if_neg h1]; ring
    · have hw : wtL P n γ z = 0 := by unfold wtL; rw [if_neg ha]
      rw [hw, if_neg]
      · simp
      · intro h
        apply ha
        refine (aliveLe_iff P n γ z (mergeAt 0 ω) hz hm0).mpr (le_trans ?_ h)
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (dT_nonneg P _))
  · rw [if_neg hc, if_neg (show ¬ ((ω 0).2 = true ∧ dT P (ω 0) ∈ {t | (normTrunc n z, t) ∈ V})
      from hc)]
    exact disc_join P γ hT n z ω hz hω

theorem lint_disc_join (z : Omega) (hz : ∀ k < n, 0 < (z k).1) :
    ∫⁻ ω, discPayment P γ sbar (join n z ω) ∂(law P) =
      Pre P n γ z + wtL P n γ z * EPay P (Gam P n γ z) := by
  calc ∫⁻ ω, discPayment P γ sbar (join n z ω) ∂(law P)
      = ∫⁻ ω, (Pre P n γ z + wtL P n γ z * discPayment P (Gam P n γ z) sbar ω) ∂(law P) := by
        apply lintegral_congr_ae
        filter_upwards [ae_good P] with ω hω using disc_join P γ hT n z ω hz hω
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ (wtL_ne_top P n γ z)]
        rfl

theorem lint_hide_join (V : Set (Omega × ℝ)) (z : Omega) (hz : ∀ k < n, 0 < (z k).1) :
    ∫⁻ ω, payoff P γ (hideStrat P n V) (join n z ω) ∂(law P) =
      Pre P n γ z + wtL P n γ z *
        ∫⁻ ω, hideH P (Gam P n γ z) {t | (normTrunc n z, t) ∈ V} ω ∂(law P) := by
  calc ∫⁻ ω, payoff P γ (hideStrat P n V) (join n z ω) ∂(law P)
      = ∫⁻ ω, (Pre P n γ z + wtL P n γ z *
          hideH P (Gam P n γ z) {t | (normTrunc n z, t) ∈ V} ω) ∂(law P) := by
        apply lintegral_congr_ae
        filter_upwards [ae_good P] with ω hω using payoff_hide_join P γ hT n V z ω hz hω
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ (wtL_ne_top P n γ z)]

/-- The per-prefix hide inequality. -/
theorem hide_z (V : Set (Omega × ℝ)) (hV : MeasurableSet V) (z : Omega)
    (hz : ∀ k < n, 0 < (z k).1) (hfin : aliveLe P n γ z → EPay P (Gam P n γ z) ≠ ⊤) :
    ∫⁻ ω, discPayment P γ sbar (join n z ω) ∂(law P) +
      wtL P n γ z * ∫⁻ t in {t | (normTrunc n z, t) ∈ V} ∩ stageSet ((Gam P n γ z).stop []),
        ENNReal.ofReal (P.mu * P.p * Real.exp (-((P.r + P.mu) * t))) *
          ENNReal.ofReal (P.Ru + Wnp P ((Gam P n γ z).stop []) (Jv P (Gam P n γ z) true)
            (Jv P (Gam P n γ z) false) t)
    ≤ ∫⁻ ω, payoff P γ (hideStrat P n V) (join n z ω) ∂(law P) +
      wtL P n γ z * ∫⁻ t in {t | (normTrunc n z, t) ∈ V} ∩ stageSet ((Gam P n γ z).stop []),
        ENNReal.ofReal (P.mu * P.p * Real.exp (-((P.r + P.mu) * t))) *
          ENNReal.ofReal (Jv P (Gam P n γ z) true t) := by
  rw [lint_disc_join P γ hT n z hz, lint_hide_join P γ hT n V z hz]
  by_cases ha : aliveLe P n γ z
  swap
  · have hw : wtL P n γ z = 0 := by unfold wtL; rw [if_neg ha]
    simp [hw]
  set Γ := Gam P n γ z with hΓdef
  set B : Set ℝ := {t | (normTrunc n z, t) ∈ V} with hBdef
  have hΓ : TreeOK P Γ := treeOK_gam P γ hT n z hz ha
  have hB : MeasurableSet B := measurable_prodMk_left hV
  have h0 := stage0_hide P Γ hΓ (hfin ha) B hB
  obtain ⟨D, hD, hDeq⟩ := disc_ae_eq_of_treeOK P Γ hΓ
  have hE := measurableSet_firstIn P B hB
  have hA1 : AEMeasurable (fun ω => if (ω 0).2 = true ∧ dT P (ω 0) ∈ B then
      discPayment P Γ sbar ω else 0) (law P) := by
    refine (hD.indicator hE).aemeasurable.congr ?_
    filter_upwards [ae_good P] with ω hω
    simp only [indicator, mem_setOf_eq]
    split_ifs <;> simp [hDeq ω hω]
  have hsplit : EPay P Γ =
      (∫⁻ ω, (if (ω 0).2 = true ∧ dT P (ω 0) ∈ B then discPayment P Γ sbar ω else 0) ∂(law P)) +
      ∫⁻ ω, (if (ω 0).2 = true ∧ dT P (ω 0) ∈ B then 0 else discPayment P Γ sbar ω) ∂(law P) := by
    unfold EPay
    rw [← lintegral_add_left' hA1]
    congr 1; funext ω; split_ifs <;> simp
  have hH : (∫⁻ ω, (if (ω 0).2 = true ∧ dT P (ω 0) ∈ B then
        (if ENNReal.ofReal (dT P (ω 0)) ≤ termTime P Γ sbar (mergeAt 0 ω) then
          ENNReal.ofReal (Real.exp (-(P.r * dT P (ω 0))) * P.Ru) else 0) +
          discPayment P Γ sbar (mergeAt 0 ω) else 0) ∂(law P)) +
      (∫⁻ ω, (if (ω 0).2 = true ∧ dT P (ω 0) ∈ B then 0 else discPayment P Γ sbar ω) ∂(law P))
      ≤ ∫⁻ ω, hideH P Γ B ω ∂(law P) := by
    refine le_trans (le_lintegral_add _ _) (le_of_eq ?_)
    congr 1; funext ω
    unfold hideH hideGain
    split_ifs <;> simp
  have hmain : EPay P Γ + ∫⁻ t in B ∩ stageSet (Γ.stop []),
        ENNReal.ofReal (P.mu * P.p * Real.exp (-((P.r + P.mu) * t))) *
          ENNReal.ofReal (P.Ru + Wnp P (Γ.stop []) (Jv P Γ true) (Jv P Γ false) t)
      ≤ ∫⁻ ω, hideH P Γ B ω ∂(law P) + ∫⁻ t in B ∩ stageSet (Γ.stop []),
        ENNReal.ofReal (P.mu * P.p * Real.exp (-((P.r + P.mu) * t))) *
          ENNReal.ofReal (Jv P Γ true t) := by
    have key : ∀ a1 a2 x b1 y H : ℝ≥0∞, a1 + x ≤ b1 + y → b1 + a2 ≤ H → a1 + a2 + x ≤ H + y := by
      intro a1 a2 x b1 y H h1 h2
      calc a1 + a2 + x = a2 + (a1 + x) := by ring
        _ ≤ a2 + (b1 + y) := add_le_add le_rfl h1
        _ = (b1 + a2) + y := by ring
        _ ≤ H + y := add_le_add h2 le_rfl
    rw [hsplit]
    exact key _ _ _ _ _ _ h0 hH
  rw [add_assoc, add_assoc, ← mul_add, ← mul_add]
  gcongr


/-- **Stage-`n` hide constraint from global IC.** At almost every reached stage, the post-`u`-event
value dominates `Rᵘ` plus the no-payment promise, for almost every time of the stage. -/
theorem hide_stage (hIC : IsIC P γ) (hfin : u P γ sbar < ⊤) :
    ∀ᵐ z ∂(law P), (∀ k < n, 0 < (z k).1) → aliveLe P n γ z →
      ∀ᵐ t ∂volume, t ∈ stageSet ((Gam P n γ z).stop []) →
        P.Ru + Wnp P ((Gam P n γ z).stop []) (Jv P (Gam P n γ z) true)
          (Jv P (Gam P n γ z) false) t ≤ Jv P (Gam P n γ z) true t := by
  obtain ⟨Ju, hJu, hJueq⟩ := jv_family P γ hT n true
  obtain ⟨W, hW, hWeq⟩ := wnp_family P γ hT n
  obtain ⟨S, hS, hSeq⟩ := stage_family P γ hT n
  have hA := measurableSet_aliveSet P γ hT n
  set A := {z : Omega | (∀ k < n, 0 < (z k).1) ∧ aliveLe P n γ z} with hAdef
  set V : Set (Omega × ℝ) := {q | normTrunc n q.1 ∈ A ∧ (normTrunc n q.1, q.2) ∈ S ∧
    Ju (normTrunc n q.1, q.2) < P.Ru + W (normTrunc n q.1, q.2)} with hVdef
  have hnt : Measurable (fun q : Omega × ℝ => normTrunc n q.1) :=
    (normTrunc_measurable n).comp measurable_fst
  have hnt2 : Measurable (fun q : Omega × ℝ => (normTrunc n q.1, q.2)) := hnt.prodMk measurable_snd
  have hV : MeasurableSet V :=
    (hA.preimage hnt).inter ((hS.preimage hnt2).inter
      (measurableSet_lt (hJu.comp hnt2) (measurable_const.add (hW.comp hnt2))))
  have hGnt : ∀ z, Gam P n γ (normTrunc n z) = Gam P n γ z :=
    fun z => Gam_congr P n γ _ z (prefEq_normTrunc P n z)
  -- the values along the normalized prefix
  have hvals : ∀ z, (∀ k < n, 0 < (z k).1) → aliveLe P n γ z → ∀ t, 0 < t →
      ENNReal.ofReal t ≤ (Gam P n γ z).stop [] →
      Jv P (Gam P n γ z) true t = Ju (normTrunc n z, t) ∧
      Wnp P ((Gam P n γ z).stop []) (Jv P (Gam P n γ z) true) (Jv P (Gam P n γ z) false) t =
        W (normTrunc n z, t) := by
    intro z hz ha t ht hθ
    have hz' := posPrefix_normTrunc n z hz
    have ha' : aliveLe P n γ (normTrunc n z) :=
      (aliveLe_congr P n γ _ z (prefEq_normTrunc P n z)).mpr ha
    have e1 := hJueq _ t hz' ha' ht (by rw [hGnt]; exact hθ)
    have e2 := hWeq _ t hz' ha'
    rw [hGnt] at e1 e2
    exact ⟨e1, e2⟩
  have memB : ∀ z, (∀ k < n, 0 < (z k).1) → aliveLe P n γ z → ∀ t,
      ((normTrunc n z, t) ∈ V ↔ (0 < t ∧ ENNReal.ofReal t ≤ (Gam P n γ z).stop [] ∧
        Jv P (Gam P n γ z) true t < P.Ru + Wnp P ((Gam P n γ z).stop [])
          (Jv P (Gam P n γ z) true) (Jv P (Gam P n γ z) false) t)) := by
    intro z hz ha t
    have hz' := posPrefix_normTrunc n z hz
    have ha' : aliveLe P n γ (normTrunc n z) :=
      (aliveLe_congr P n γ _ z (prefEq_normTrunc P n z)).mpr ha
    have hS' := hSeq _ t hz' ha'
    rw [hGnt] at hS'
    show (normTrunc n (normTrunc n z) ∈ A ∧ (normTrunc n (normTrunc n z), t) ∈ S ∧
      Ju (normTrunc n (normTrunc n z), t) < P.Ru + W (normTrunc n (normTrunc n z), t)) ↔ _
    rw [normTrunc_idem, hS']
    constructor
    · rintro ⟨-, ⟨ht, hθ⟩, hlt⟩
      obtain ⟨e1, e2⟩ := hvals z hz ha t ht hθ
      exact ⟨ht, hθ, by rw [e1, e2]; exact hlt⟩
    · rintro ⟨ht, hθ, hlt⟩
      obtain ⟨e1, e2⟩ := hvals z hz ha t ht hθ
      exact ⟨⟨hz', ha'⟩, ⟨ht, hθ⟩, by rw [← e1, ← e2]; exact hlt⟩
  have deadB : ∀ z, (∀ k < n, 0 < (z k).1) → ¬ aliveLe P n γ z → ∀ t, (normTrunc n z, t) ∉ V := by
    intro z hz ha t h
    have h1 : normTrunc n (normTrunc n z) ∈ A := h.1
    rw [normTrunc_idem] at h1
    exact ha ((aliveLe_congr P n γ _ z (prefEq_normTrunc P n z)).mp h1.2)
  -- IC applied to the hide deviation
  have hICσ := hIC (hideStrat P n V) (hideStrat_measurable P n V hV)
  obtain ⟨D, hD, hDeq⟩ := disc_ae_eq_of_treeOK P γ hT
  have hdiscAE : AEMeasurable (discPayment P γ sbar) (law P) :=
    hD.aemeasurable.congr (by filter_upwards [ae_good P] with ω hω using (hDeq ω hω).symm)
  have hpayAE := aemeasurable_payoff_hide P γ hT n V hV
  have hus : u P γ sbar = ∫⁻ z, ∫⁻ ω, discPayment P γ sbar (join n z ω) ∂(law P) ∂(law P) := by
    rw [u_sbar_eq]; exact lintegral_join P n _ hdiscAE
  have hu : u P γ (hideStrat P n V) =
      ∫⁻ z, ∫⁻ ω, payoff P γ (hideStrat P n V) (join n z ω) ∂(law P) ∂(law P) :=
    lintegral_join P n _ hpayAE
  have hLae : AEMeasurable (fun z => ∫⁻ ω, discPayment P γ sbar (join n z ω) ∂(law P)) (law P) :=
    (aemeasurable_comp_join P n _ hdiscAE).lintegral_prod_right'
  have hLfin : ∀ᵐ z ∂(law P), ∫⁻ ω, discPayment P γ sbar (join n z ω) ∂(law P) < ⊤ :=
    ae_lt_top' hLae (by rw [← hus]; exact hfin.ne)
  have hEfin : ∀ᵐ z ∂(law P), (∀ k < n, 0 < (z k).1) → aliveLe P n γ z →
      EPay P (Gam P n γ z) ≠ ⊤ := by
    filter_upwards [hLfin] with z hz hpos ha htop
    rw [lint_disc_join P γ hT n z hpos, htop, ENNReal.mul_top (wtL_pos P n γ z ha).ne',
      add_top] at hz
    exact lt_irrefl _ hz
  -- measurable weights
  have hwae : AEMeasurable (wtL P n γ) (law P) := by
    refine ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_sT P n).const_mul P.r).neg)).indicator hA).aemeasurable.congr ?_
    filter_upwards [ae_pos_prefix P n] with z hz
    rw [indicator_apply]
    unfold wtL
    by_cases ha : aliveLe P n γ z
    · rw [if_pos (show z ∈ A from ⟨hz, ha⟩), if_pos ha]; rfl
    · rw [if_neg (show z ∉ A from fun h => ha h.2), if_neg ha]
  set c : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (P.mu * P.p * Real.exp (-((P.r + P.mu) * t)))
    with hcdef
  have hc : Measurable c := by
    simp only [hcdef]
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      (measurable_id.const_mul _).neg))
  have hc_pos : ∀ t, 0 < c t := fun t =>
    ENNReal.ofReal_pos.mpr (mul_pos (mul_pos P.mu_pos P.p_pos) (Real.exp_pos _))
  set Vn : Set (Omega × ℝ) := (fun q : Omega × ℝ => (normTrunc n q.1, q.2)) ⁻¹' V with hVndef
  have hVn : MeasurableSet Vn := hV.preimage hnt2
  set fY : Omega × ℝ → ℝ≥0∞ :=
    Vn.indicator (fun q => c q.2 * ENNReal.ofReal (Ju (normTrunc n q.1, q.2))) with hfYdef
  set fZ : Omega × ℝ → ℝ≥0∞ := Vn.indicator (fun q => c q.2 *
    ENNReal.ofReal (P.Ru + W (normTrunc n q.1, q.2) - Ju (normTrunc n q.1, q.2))) with hfZdef
  have hfY : Measurable fY := Measurable.indicator
    ((hc.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp (hJu.comp hnt2))) hVn
  have hfZ : Measurable fZ := Measurable.indicator
    ((hc.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp
      ((measurable_const.add (hW.comp hnt2)).sub (hJu.comp hnt2)))) hVn
  set Yt : Omega → ℝ≥0∞ := fun z => ∫⁻ t, fY (z, t) with hYtdef
  set Zt : Omega → ℝ≥0∞ := fun z => ∫⁻ t, fZ (z, t) with hZtdef
  have hYt : Measurable Yt := hfY.lintegral_prod_right'
  have hZt : Measurable Zt := hfZ.lintegral_prod_right'
  -- identification of the stage integrals
  have hident : ∀ z, (∀ k < n, 0 < (z k).1) →
      wtL P n γ z * ∫⁻ t in {t | (normTrunc n z, t) ∈ V} ∩ stageSet ((Gam P n γ z).stop []),
        c t * ENNReal.ofReal (P.Ru + Wnp P ((Gam P n γ z).stop []) (Jv P (Gam P n γ z) true)
          (Jv P (Gam P n γ z) false) t) = wtL P n γ z * (Yt z + Zt z) ∧
      wtL P n γ z * ∫⁻ t in {t | (normTrunc n z, t) ∈ V} ∩ stageSet ((Gam P n γ z).stop []),
        c t * ENNReal.ofReal (Jv P (Gam P n γ z) true t) = wtL P n γ z * Yt z := by
    intro z hz
    by_cases ha : aliveLe P n γ z
    swap
    · have hw : wtL P n γ z = 0 := by unfold wtL; rw [if_neg ha]
      simp [hw]
    set B : Set ℝ := {t | (normTrunc n z, t) ∈ V} with hBdef
    have hBsub : B ⊆ {t | 0 < t ∧ ENNReal.ofReal t ≤ (Gam P n γ z).stop []} :=
      fun t ht => ⟨((memB z hz ha t).mp ht).1, ((memB z hz ha t).mp ht).2.1⟩
    have hBae : (B ∩ stageSet ((Gam P n γ z).stop []) : Set ℝ) =ᵐ[volume] (B : Set ℝ) := by
      have := ae_eq_set_inter (ae_eq_refl B) (stage_ae_eq ((Gam P n γ z).stop [])).symm
      rwa [inter_eq_left.mpr hBsub] at this
    have hBm : MeasurableSet B := measurable_prodMk_left hV
    have hsec : ∀ (g : ℝ → ℝ≥0∞), ∫⁻ t in B, g t = ∫⁻ t, B.indicator g t :=
      fun g => (lintegral_indicator hBm g).symm
    constructor
    · rw [setLIntegral_congr hBae, hsec]
      congr 1
      rw [hYtdef, hZtdef]
      rw [← lintegral_add_left (f := fun t => fY (z, t)) (hfY.comp measurable_prodMk_left)]
      congr 1; funext t
      simp only [hfYdef, hfZdef, hVndef, indicator, mem_preimage]
      by_cases h1 : (normTrunc n z, t) ∈ V
      · have h1' : t ∈ B := h1
        rw [if_pos h1', if_pos h1, if_pos h1]
        obtain ⟨ht, hθ, hlt⟩ := (memB z hz ha t).mp h1
        obtain ⟨e1, e2⟩ := hvals z hz ha t ht hθ
        rw [e2, ← mul_add, ← ENNReal.ofReal_add]
        · congr 2; ring
        · rw [← e1]; exact ENNReal.toReal_nonneg
        · rw [← e1, ← e2]; linarith
      · have h1' : t ∉ B := h1
        rw [if_neg h1', if_neg h1, if_neg h1, add_zero]
    · rw [setLIntegral_congr hBae, hsec]
      congr 1
      rw [hYtdef]
      congr 1; funext t
      simp only [hfYdef, hVndef, indicator, mem_preimage]
      by_cases h1 : (normTrunc n z, t) ∈ V
      · have h1' : t ∈ B := h1
        rw [if_pos h1', if_pos h1]
        obtain ⟨ht, hθ, -⟩ := (memB z hz ha t).mp h1
        rw [(hvals z hz ha t ht hθ).1]
      · have h1' : t ∉ B := h1
        rw [if_neg h1', if_neg h1]
  -- integrated inequality
  have hzineq : ∀ᵐ z ∂(law P),
      (∫⁻ ω, discPayment P γ sbar (join n z ω) ∂(law P)) + wtL P n γ z * (Yt z + Zt z) ≤
        (∫⁻ ω, payoff P γ (hideStrat P n V) (join n z ω) ∂(law P)) + wtL P n γ z * Yt z := by
    filter_upwards [ae_pos_prefix P n, hEfin] with z hz hfz
    have h := hide_z P γ hT n V hV z hz (hfz hz)
    rw [(hident z hz).1, (hident z hz).2] at h
    exact h
  have hYle : ∀ᵐ z ∂(law P), wtL P n γ z * Yt z ≤
      ∫⁻ ω, discPayment P γ sbar (join n z ω) ∂(law P) := by
    filter_upwards [ae_pos_prefix P n] with z hz
    rw [lint_disc_join P γ hT n z hz, ← (hident z hz).2]
    by_cases ha : aliveLe P n γ z
    · refine le_trans ?_ le_add_self
      gcongr
      refine le_trans (lintegral_mono_set inter_subset_left) ?_
      exact jv_stage_le_EPay P _ (treeOK_gam P γ hT n z hz ha) _
        (fun t ht => ⟨((memB z hz ha t).mp ht).1, ((memB z hz ha t).mp ht).2.1⟩)
    · have hw : wtL P n γ z = 0 := by unfold wtL; rw [if_neg ha]
      simp [hw]
  have hIY : ∫⁻ z, wtL P n γ z * Yt z ∂(law P) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := u P γ sbar) hfin.ne ?_
    rw [hus]; exact lintegral_mono_ae hYle
  have hwY : AEMeasurable (fun z => wtL P n γ z * Yt z) (law P) := hwae.mul hYt.aemeasurable
  have hwZ : AEMeasurable (fun z => wtL P n γ z * Zt z) (law P) := hwae.mul hZt.aemeasurable
  have htot : u P γ sbar + (∫⁻ z, wtL P n γ z * Yt z ∂(law P) +
      ∫⁻ z, wtL P n γ z * Zt z ∂(law P)) ≤ u P γ sbar + ∫⁻ z, wtL P n γ z * Yt z ∂(law P) := by
    calc u P γ sbar + (∫⁻ z, wtL P n γ z * Yt z ∂(law P) + ∫⁻ z, wtL P n γ z * Zt z ∂(law P))
        = u P γ sbar + ∫⁻ z, wtL P n γ z * (Yt z + Zt z) ∂(law P) := by
          rw [← lintegral_add_left' hwY]; simp_rw [mul_add]
      _ ≤ ∫⁻ z, ((∫⁻ ω, discPayment P γ sbar (join n z ω) ∂(law P)) +
            wtL P n γ z * (Yt z + Zt z)) ∂(law P) := by
          rw [hus]; exact le_lintegral_add _ _
      _ ≤ ∫⁻ z, ((∫⁻ ω, payoff P γ (hideStrat P n V) (join n z ω) ∂(law P)) +
            wtL P n γ z * Yt z) ∂(law P) := lintegral_mono_ae hzineq
      _ = u P γ (hideStrat P n V) + ∫⁻ z, wtL P n γ z * Yt z ∂(law P) := by
          rw [lintegral_add_right' _ hwY, hu]
      _ ≤ _ := add_le_add hICσ le_rfl
  have hIZ : ∫⁻ z, wtL P n γ z * Zt z ∂(law P) = 0 := by
    have h1 := ENNReal.le_of_add_le_add_left hfin.ne htot
    have h2 : ∫⁻ z, wtL P n γ z * Yt z ∂(law P) + ∫⁻ z, wtL P n γ z * Zt z ∂(law P) ≤
        ∫⁻ z, wtL P n γ z * Yt z ∂(law P) + 0 := by rw [add_zero]; exact h1
    exact le_antisymm (ENNReal.le_of_add_le_add_left hIY h2) bot_le
  have hZ0 : ∀ᵐ z ∂(law P), wtL P n γ z * Zt z = 0 := by
    have := (lintegral_eq_zero_iff' hwZ).mp hIZ
    filter_upwards [this] with z hz using hz
  -- conclusion
  filter_upwards [hZ0] with z hz0 hz ha
  have hZz : Zt z = 0 := by
    rcases mul_eq_zero.mp hz0 with h | h
    · exact absurd h (wtL_pos P n γ z ha).ne'
    · exact h
  have hae : ∀ᵐ t ∂volume, fZ (z, t) = 0 :=
    (lintegral_eq_zero_iff (hfZ.comp measurable_prodMk_left)).mp hZz
  have hne0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hae, hne0] with t ht ht0 hst
  by_contra hlt
  push Not at hlt
  have hpos : 0 < t := lt_of_le_of_ne hst.1 (Ne.symm ht0)
  have hmem : (normTrunc n z, t) ∈ V :=
    (memB z hz ha t).mpr ⟨hpos, hst.2.le, hlt⟩
  have hval : fZ (z, t) ≠ 0 := by
    simp only [hfZdef, hVndef, indicator, mem_preimage, if_pos hmem]
    obtain ⟨e1, e2⟩ := hvals z hz ha t hpos hst.2.le
    refine mul_ne_zero (hc_pos t).ne' ?_
    rw [← e1, ← e2]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  exact hval ht

end Asm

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


-- ===== Solutions/DMH/Prop1Final.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

theorem prop1_tenure (P : Params) (wbar ju jo : ℝ) (hwb : 0 < wbar) (hju : 0 ≤ ju)
    (hjo : 0 ≤ jo) (hj : P.r * wbar = P.mu * (P.p * ju + (1 - P.p) * jo))
    (F : ℝ → ℝ) (hF : IsSolG P wbar ju jo F) (hFw : F wbar = P.Vbar - wbar)
    (hH : ∀ x, 0 ≤ x → 0 ≤ F x + x) (w : ℝ) (hw : w ∈ Icc 0 wbar) :
    U P (tenureContract P wbar ju jo w) = F w ∧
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
  have hrev : ∫⁻ ω, revenue P (tenureContract P wbar ju jo w) sbar ω ∂(law P) =
      VR P wbar ju jo w := by
    unfold VR RevC tauT
    simp only [revenue_sbar]
  have hcost : ∫⁻ ω, effortCost P (tenureContract P wbar ju jo w) sbar ω ∂(law P) =
      VC P wbar ju jo w := by
    unfold VC CostC tauT
    simp only [effortCost_sbar]
  have hVP := prop1_agent P wbar ju jo hwb hju hjo hj w hw
  have hVR := prop1_principal P wbar ju jo hwb hju hjo hj F hF hFw hH w hw
  refine ⟨?_, hu.trans hVP⟩
  unfold U
  rw [hrev, hdisc, hcost, hVR, hVP]
  have hVC : VC P wbar ju jo w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (VC_le P _ _ _ _)
  rw [ENNReal.toReal_add hVC ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hH w hw.1),
    ENNReal.toReal_ofReal hw.1]
  ring

/-- Properties of a value function transferred from Lemma 4. -/
lemma lemma4_consequences (P : Params) (wbar ju jo : ℝ) (hwb : 0 < wbar) (hju : 0 ≤ ju)
    (hjo : 0 ≤ jo) (hj : P.r * wbar = P.mu * (P.p * ju + (1 - P.p) * jo))
    (F G : ℝ → ℝ) (hF : IsSolG P wbar ju jo F) (hFG : EqOn F G (Ici 0))
    (hconc : ConcaveOn ℝ (Ici 0) G) (hdiff : DifferentiableOn ℝ G (Ici 0))
    (hder : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin G (Ici 0) w) :
    F wbar = P.Vbar - wbar ∧ ∀ x, 0 ≤ x → 0 ≤ F x + x := by
  have hGF : EqOn G F (Ici 0) := hFG.symm
  have hconcF : ConcaveOn ℝ (Ici 0) F := hconc.congr hGF
  have hdiffF : DifferentiableOn ℝ F (Ici 0) := hdiff.congr hFG
  have hderF : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w := by
    intro w hw
    rw [derivWithin_congr hFG (hFG hw)]; exact hder w hw
  refine ⟨ana_wbar P wbar ju jo F hF hwb hju hjo hj hconcF hdiffF hderF, ?_⟩
  -- F + id is monotone on [0, ∞)
  have hmono : MonotoneOn (fun x => F x + x) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact hF.1.add continuousOn_id
    · rw [interior_Ici]
      exact ((hdiffF.mono Ioi_subset_Ici_self).add differentiableOn_id).mono le_rfl
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : (0 : ℝ) < x := hx
      have hdF : HasDerivAt F (derivWithin F (Ici 0) x) x := by
        have := (hdiffF x hx'.le).hasDerivWithinAt
        exact this.hasDerivAt (Ici_mem_nhds hx')
      have h2 : HasDerivAt (fun x => F x + x) (derivWithin F (Ici 0) x + 1) x :=
        hdF.add (hasDerivAt_id x)
      rw [h2.deriv]
      have := hderF x hx'.le
      linarith
  intro x hx
  have := hmono (Set.self_mem_Ici) hx hx
  simp only at this
  rw [hF.2.2.2, add_zero] at this
  exact this

end DoubleMoralHazard.Baseline

open DoubleMoralHazard.Baseline Set in
theorem solution_prop1 (P : Params) :
    (P.c ≤ P.mu * P.p * P.Ru → ∀ F : ℝ → ℝ, IsSol1 P F → ∀ w ∈ Icc 0 P.wbar1,
      U P (gamma1 P w) = F w ∧ u P (gamma1 P w) sbar = ENNReal.ofReal w) ∧
    (P.mu * P.p * P.Ru < P.c ∧ P.c < P.mu * P.Ru → ∀ F : ℝ → ℝ, IsSol2 P F →
      ∀ w ∈ Icc 0 P.wbar2,
      U P (gamma2 P w) = F w ∧ u P (gamma2 P w) sbar = ENNReal.ofReal w) ∧
    (P.mu * P.Ru ≤ P.c → ∀ F : ℝ → ℝ, IsSol3 P F → ∀ w ∈ Icc 0 P.wbar3,
      U P (gamma3 P w) = F w ∧ u P (gamma3 P w) sbar = ENNReal.ofReal w) := by
  have hr := P.r_pos
  have hmu := P.mu_pos
  have hp := P.p_pos
  have hp1 := P.p_lt_one
  have hR := P.Ru_pos
  have hc := P.c_pos
  refine ⟨?_, ?_, ?_⟩
  · intro hcase F hF w hw
    obtain ⟨G, _, huniq, hconc, hdiff, hder⟩ := lemma_4_case1 P hcase
    have hwb : 0 < P.wbar1 := by unfold Params.wbar1; positivity
    have hj : P.r * P.wbar1 = P.mu * (P.p * P.Ru + (1 - P.p) * 0) := by
      unfold Params.wbar1; field_simp; ring
    have hG := isSolG_of_1 P F hF
    obtain ⟨hFw, hH⟩ := lemma4_consequences P _ _ _ hwb hR.le le_rfl hj F G hG (huniq F hF)
      hconc hdiff hder
    exact prop1_tenure P _ _ _ hwb hR.le le_rfl hj F hG hFw hH w hw
  · intro hcase F hF w hw
    obtain ⟨G, _, huniq, hconc, hdiff, hder⟩ := lemma_4_case2 P hcase
    have hwb : 0 < P.wbar2 := by unfold Params.wbar2; positivity
    have hbo : 0 < P.betaO := by
      unfold Params.betaO Params.beta
      apply div_pos _ (by linarith)
      rw [sub_pos, lt_div_iff₀ hmu]; nlinarith [hcase.1]
    have hj : P.r * P.wbar2 = P.mu * (P.p * P.Ru + (1 - P.p) * P.betaO) := by
      unfold Params.wbar2 Params.betaO Params.beta
      have : (1 - P.p) ≠ 0 := by linarith
      field_simp
      ring
    have hG := isSolG_of_2 P F hF
    obtain ⟨hFw, hH⟩ := lemma4_consequences P _ _ _ hwb hR.le hbo.le hj F G hG (huniq F hF)
      hconc hdiff hder
    exact prop1_tenure P _ _ _ hwb hR.le hbo.le hj F hG hFw hH w hw
  · intro hcase F hF w hw
    obtain ⟨G, _, huniq, hconc, hdiff, hder⟩ := lemma_4_case3 P hcase
    have hwb : 0 < P.wbar3 := by unfold Params.wbar3 Params.wbar2; positivity
    have hb : 0 < P.beta := by unfold Params.beta; positivity
    have hj : P.r * P.wbar3 = P.mu * (P.p * P.beta + (1 - P.p) * P.beta) := by
      unfold Params.wbar3 Params.wbar2 Params.beta
      field_simp
      ring
    have hG := isSolG_of_3 P F hF
    obtain ⟨hFw, hH⟩ := lemma4_consequences P _ _ _ hwb hb.le hb.le hj F G hG (huniq F hF)
      hconc hdiff hder
    exact prop1_tenure P _ _ _ hwb hb.le hb.le hj F hG hFw hH w hw


-- ===== Solutions/DMH/P2Final.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set Filter
open scoped ENNReal

/-- The shirking constraint at every reached stage (statement shape used below). -/
def ShirkAll (P : Params) (γ : Contract) : Prop :=
  ∀ n : ℕ, ∀ᵐ z ∂(law P), (∀ k < n, 0 < (z k).1) → aliveLe P n γ z →
    ∀ᵐ t ∂volume, t ∈ stageSet ((Gam P n γ z).stop []) →
      P.beta + Wnp P ((Gam P n γ z).stop []) (Jv P (Gam P n γ z) true)
        (Jv P (Gam P n γ z) false) t ≤
        P.p * Jv P (Gam P n γ z) true t + (1 - P.p) * Jv P (Gam P n γ z) false t

/-- Global IC implies the local incentive constraints at every reached stage. -/
theorem locICall_of_IC' (P : Params) (γ : Contract) (hγ : γ ∈ GammaIC P)
    (hshirk : ShirkAll P γ) : LocICall P γ := by
  have hT : TreeOK P γ := treeOK_of_mem P γ hγ.1
  intro n
  filter_upwards [hide_stage P γ hT n hγ.2.1 hγ.2.2, hshirk n, ae_pos_prefix P n]
    with ω h1 h2 hpos halive
  have ha := aliveLe_of_alive P n γ ω halive
  show ∀ᵐ t ∂volume, t ∈ stageSet ((Gam P n γ ω).stop []) → _
  filter_upwards [h1 hpos ha, h2 hpos ha] with t ht1 ht2 hst
  exact ⟨ht1 hst, ht2 hst⟩

/-- Every IC contract with finite utility satisfies the verification hypotheses. -/
theorem cls_of_IC (P : Params) (γ : Contract) (hγ : γ ∈ GammaIC P) (hshirk : ShirkAll P γ) :
    Cls P γ := by
  refine ⟨treeOK_of_mem P γ hγ.1, ?_, locICall_of_IC' P γ hγ hshirk⟩
  have : EPay P γ = u P γ sbar := by rw [u_sbar_eq]; rfl
  rw [this]
  exact hγ.2.2.ne

/-- Abstract form of Proposition 2: with a value function `F` satisfying the hypotheses of the
verification argument, every IC contract delivering utility `w` gives the principal at most
`F w`. -/
theorem prop2_core (P : Params) (F : ℝ → ℝ)
    (hPhi : ∀ w Hu Ho : ℝ, 0 ≤ w → P.Ru ≤ Hu → P.beta ≤ P.p * Hu + (1 - P.p) * Ho →
      0 ≤ w + Ho → Phi P F w Hu Ho ≤ 0)
    (hconc : ConcaveOn ℝ (Ici 0) F) (hdiff : DifferentiableOn ℝ F (Ici 0))
    (hder : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w) (hF0 : F 0 = 0)
    (M : ℝ) (hM : ∀ x : ℝ, 0 ≤ x → F x + x ≤ M) (hH0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ F x + x)
    (hHmono : MonotoneOn (fun x => F x + x) (Ici 0))
    (γ : Contract) (hγ : γ ∈ GammaIC P) (hshirk : ShirkAll P γ) (w : ℝ) (hw : 0 ≤ w)
    (hu : u P γ sbar = ENNReal.ofReal w) : U P γ ≤ F w := by
  have hv := verif_main P F hPhi hconc hdiff hder hF0 M hM hH0 hHmono γ (cls_of_IC P γ hγ hshirk)
  have hE : EPay P γ = ENNReal.ofReal w := by rw [← hu, u_sbar_eq]; rfl
  have hEw : (EPay P γ).toReal = w := by rw [hE, ENNReal.toReal_ofReal hw]
  unfold Hb at hv
  rw [hEw] at hv
  have hC : ECost P γ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ECost_le P γ)
  have hR : ERev P γ ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hC, ENNReal.ofReal_ne_top⟩) hv
  have h1 : (ERev P γ).toReal ≤ (ECost P γ).toReal + (F w + w) := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hC, ENNReal.ofReal_ne_top⟩) hv
    rwa [ENNReal.toReal_add hC ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hH0 w hw)] at this
  have hU : U P γ = (ERev P γ).toReal - (EPay P γ).toReal - (ECost P γ).toReal := rfl
  rw [hU, hEw]
  linarith

/-- `F + id` is nondecreasing on `[0, ∞)` for a value function with `F' ≥ -1`. -/
lemma H_mono_of (F : ℝ → ℝ) (hcont : ContinuousOn F (Ici 0)) (hdiffF : DifferentiableOn ℝ F (Ici 0))
    (hderF : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w) :
    MonotoneOn (fun x => F x + x) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact hcont.add continuousOn_id
  · rw [interior_Ici]
    exact ((hdiffF.mono Ioi_subset_Ici_self).add differentiableOn_id).mono le_rfl
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : (0 : ℝ) < x := hx
    have hdF : HasDerivAt F (derivWithin F (Ici 0) x) x := by
      have := (hdiffF x hx'.le).hasDerivWithinAt
      exact this.hasDerivAt (Ici_mem_nhds hx')
    have h2 : HasDerivAt (fun x => F x + x) (derivWithin F (Ici 0) x + 1) x :=
      hdF.add (hasDerivAt_id x)
    rw [h2.deriv]
    have := hderF x hx'.le
    linarith

/-- Scenario-independent wrapper: from Lemma 4 data for a general tenure threshold. -/
theorem prop2_of_G (P : Params) (wbar ju jo : ℝ) (hwb : 0 < wbar) (hju : 0 ≤ ju) (hjo : 0 ≤ jo)
    (hj : P.r * wbar = P.mu * (P.p * ju + (1 - P.p) * jo))
    (F G : ℝ → ℝ) (hF : IsSolG P wbar ju jo F) (hFG : EqOn F G (Ici 0))
    (hconc : ConcaveOn ℝ (Ici 0) G) (hdiff : DifferentiableOn ℝ G (Ici 0))
    (hder : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin G (Ici 0) w)
    (hPhi : ConcaveOn ℝ (Ici 0) F → DifferentiableOn ℝ F (Ici 0) →
      (∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w) →
      ∀ w Hu Ho : ℝ, 0 ≤ w → P.Ru ≤ Hu → P.beta ≤ P.p * Hu + (1 - P.p) * Ho → 0 ≤ w + Ho →
        Phi P F w Hu Ho ≤ 0)
    (γ : Contract) (hγ : γ ∈ GammaIC P) (hshirk : ShirkAll P γ) (w : ℝ) (hw : 0 ≤ w)
    (hu : u P γ sbar = ENNReal.ofReal w) : U P γ ≤ F w := by
  have hGF : EqOn G F (Ici 0) := hFG.symm
  have hconcF : ConcaveOn ℝ (Ici 0) F := hconc.congr hGF
  have hdiffF : DifferentiableOn ℝ F (Ici 0) := hdiff.congr hFG
  have hderF : ∀ w : ℝ, 0 ≤ w → -1 ≤ derivWithin F (Ici 0) w := by
    intro w hw
    rw [derivWithin_congr hFG (hFG hw)]; exact hder w hw
  obtain ⟨hFw, hH0⟩ := lemma4_consequences P wbar ju jo hwb hju hjo hj F G hF hFG hconc hdiff hder
  have hmono := H_mono_of F hF.1 hdiffF hderF
  have hM : ∀ x : ℝ, 0 ≤ x → F x + x ≤ P.Vbar := by
    intro x hx
    rcases le_total x wbar with hxw | hxw
    · have := hmono (mem_Ici.mpr hx) (mem_Ici.mpr hwb.le) hxw
      simp only at this
      linarith
    · rw [hF.2.1 x hxw]; linarith
  exact prop2_core P F (hPhi hconcF hdiffF hderF) hconcF hdiffF hderF hF.2.2.2 P.Vbar hM hH0
    hmono γ hγ hshirk w hw hu

/-- Proposition 2, assuming the shirking constraints at every reached stage. -/
theorem prop2_of_shirk (P : Params) (hS : ∀ γ ∈ GammaIC P, ShirkAll P γ) :
    (P.c ≤ P.mu * P.p * P.Ru → ∀ F : ℝ → ℝ, IsSol1 P F → ∀ γ ∈ GammaIC P, ∀ w : ℝ, 0 ≤ w →
      u P γ sbar = ENNReal.ofReal w → U P γ ≤ F w) ∧
    (P.mu * P.p * P.Ru < P.c ∧ P.c < P.mu * P.Ru → ∀ F : ℝ → ℝ, IsSol2 P F →
      ∀ γ ∈ GammaIC P, ∀ w : ℝ, 0 ≤ w →
      u P γ sbar = ENNReal.ofReal w → U P γ ≤ F w) ∧
    (P.mu * P.Ru ≤ P.c → ∀ F : ℝ → ℝ, IsSol3 P F → ∀ γ ∈ GammaIC P, ∀ w : ℝ, 0 ≤ w →
      u P γ sbar = ENNReal.ofReal w → U P γ ≤ F w) := by
  have hr := P.r_pos
  have hmu := P.mu_pos
  have hp := P.p_pos
  have hp1 := P.p_lt_one
  have hR := P.Ru_pos
  have hc := P.c_pos
  obtain ⟨hjb1, hjb2, hjb3⟩ := hjb_bound P
  refine ⟨?_, ?_, ?_⟩
  · intro hcase F hF γ hγ w hw hu
    obtain ⟨G, _, huniq, hconc, hdiff, hder⟩ := lemma_4_case1 P hcase
    have hwb : 0 < P.wbar1 := by unfold Params.wbar1; positivity
    have hj : P.r * P.wbar1 = P.mu * (P.p * P.Ru + (1 - P.p) * 0) := by
      unfold Params.wbar1; field_simp; ring
    exact prop2_of_G P _ _ _ hwb hR.le le_rfl hj F G (isSolG_of_1 P F hF) (huniq F hF)
      hconc hdiff hder (hjb1 hcase F hF) γ hγ (hS γ hγ) w hw hu
  · intro hcase F hF γ hγ w hw hu
    obtain ⟨G, _, huniq, hconc, hdiff, hder⟩ := lemma_4_case2 P hcase
    have hwb : 0 < P.wbar2 := by unfold Params.wbar2; positivity
    have hbo : 0 < P.betaO := by
      unfold Params.betaO Params.beta
      apply div_pos _ (by linarith)
      rw [sub_pos, lt_div_iff₀ hmu]; nlinarith [hcase.1]
    have hj : P.r * P.wbar2 = P.mu * (P.p * P.Ru + (1 - P.p) * P.betaO) := by
      unfold Params.wbar2 Params.betaO Params.beta
      have : (1 - P.p) ≠ 0 := by linarith
      field_simp
      ring
    exact prop2_of_G P _ _ _ hwb hR.le hbo.le hj F G (isSolG_of_2 P F hF) (huniq F hF)
      hconc hdiff hder (hjb2 hcase F hF) γ hγ (hS γ hγ) w hw hu
  · intro hcase F hF γ hγ w hw hu
    obtain ⟨G, _, huniq, hconc, hdiff, hder⟩ := lemma_4_case3 P hcase
    have hwb : 0 < P.wbar3 := by unfold Params.wbar3 Params.wbar2; positivity
    have hb : 0 < P.beta := by unfold Params.beta; positivity
    have hj : P.r * P.wbar3 = P.mu * (P.p * P.beta + (1 - P.p) * P.beta) := by
      unfold Params.wbar3 Params.wbar2 Params.beta
      field_simp
      ring
    exact prop2_of_G P _ _ _ hwb hb.le hb.le hj F G (isSolG_of_3 P F hF) (huniq F hF)
      hconc hdiff hder (hjb3 hcase F hF) γ hγ (hS γ hγ) w hw hu

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/F4AsmShirk.lean =====

namespace DoubleMoralHazard.Baseline
open MeasureTheory Set Filter
open scoped ENNReal

open Classical

/-! ### The shirking deviation along joined paths -/

lemma sk_nextArrival_shift (P : Params) (e0 : ℝ → Bool) (a ε : ℝ) (ha : 0 ≤ a) :
    nextArrival P (fun s => e0 (s - a)) a ε = ENNReal.ofReal a + nextArrival P e0 0 ε := by
  unfold nextArrival
  have hI : ∀ t : ℝ, ∫ s in a..t, (if e0 (s - a) then (1 : ℝ) else 0) =
      ∫ s in (0 : ℝ)..(t - a), (if e0 s then (1 : ℝ) else 0) := by
    intro t
    exact (intervalIntegral.integral_comp_sub_right (fun s => if e0 s then (1 : ℝ) else 0) a).trans
      (by rw [sub_self])
  simp only [hI]
  simp_rw [ENNReal.add_iInf]
  apply le_antisymm
  · refine le_iInf₂ (fun t ht => ?_)
    refine le_trans (iInf₂_le (a + t) ⟨by linarith [ht.1], by
      rw [add_sub_cancel_left]; exact ht.2⟩) ?_
    rw [ENNReal.ofReal_add ha ht.1]
  · refine le_iInf₂ (fun t ht => ?_)
    refine le_trans (iInf₂_le (t - a) ⟨by linarith [ht.1], ht.2⟩) ?_
    rw [← ENNReal.ofReal_add ha (by linarith [ht.1]), add_sub_cancel]

lemma sk_sT_zero (P : Params) (ω : Omega) : sT P ω 0 = 0 := by simp [sT]

lemma sk_shirkSched_join (P : Params) (n : ℕ) (V : Set (Omega × ℝ)) (z ω : Omega) :
    shirkSched P n V (join n z ω) =
      fun s => shirkSched P 0 (univ ×ˢ {t | (normTrunc n z, t) ∈ V}) ω (s - sT P z n) := by
  funext s
  unfold shirkSched
  rw [normTrunc_join, sT_join_le P n z ω n le_rfl, sk_sT_zero, sub_zero]
  by_cases h : (normTrunc n z, s - sT P z n) ∈ V
  · have h' : (normTrunc 0 ω, s - sT P z n) ∈ (univ ×ˢ {t | (normTrunc n z, t) ∈ V}) :=
      mem_prod.mpr ⟨mem_univ _, h⟩
    simp only [h, h', decide_true]
  · have h' : (normTrunc 0 ω, s - sT P z n) ∉ (univ ×ˢ {t | (normTrunc n z, t) ∈ V}) :=
      fun hh => h (mem_prod.mp hh).2
    simp only [h, h', decide_false]

lemma sk_shirkTime_join (P : Params) (n : ℕ) (V : Set (Omega × ℝ)) (z ω : Omega) :
    shirkTime P n V (join n z ω) =
      ENNReal.ofReal (sT P z n) + shirkTime P 0 (univ ×ˢ {t | (normTrunc n z, t) ∈ V}) ω := by
  unfold shirkTime
  rw [sk_shirkSched_join, sT_join_le P n z ω n le_rfl, join_apply_n, sk_sT_zero]
  exact sk_nextArrival_shift P _ _ _ (sT_nonneg P z n)

lemma sk_tc_join (P : Params) (n : ℕ) (V : Set (Omega × ℝ)) (K : ℝ) (z ω : Omega)
    (hV' : MeasurableSet (univ ×ˢ {t | (normTrunc n z, t) ∈ V} : Set (Omega × ℝ)))
    (hK' : ∀ y t, (y, t) ∈ (univ ×ˢ {t | (normTrunc n z, t) ∈ V} : Set (Omega × ℝ)) → t ≤ K) :
    timeChange P n V (join n z ω) =
      join n z (timeChange P 0 (univ ×ˢ {t | (normTrunc n z, t) ∈ V}) ω) := by
  have hfin := shirkTime_ne_top P 0 _ hV' K hK' ω
  funext k
  rcases lt_trichotomy k n with h | h | h
  · simp [timeChange, join, h, Nat.ne_of_lt h]
  · subst h
    simp only [timeChange, join, lt_irrefl, if_false, if_true, Nat.sub_self]
    rw [sk_shirkTime_join, sT_join_le P k z ω k le_rfl, sk_sT_zero,
      ENNReal.toReal_add ENNReal.ofReal_ne_top hfin, ENNReal.toReal_ofReal (sT_nonneg P z k)]
    simp [join]
  · have h1 : ¬ k < n := by omega
    have h2 : k ≠ n := by omega
    have h4 : k - n ≠ 0 := by omega
    simp only [timeChange, join, if_neg h1, if_neg h2, if_neg h4]

lemma sk_employed_meas (τ : ℝ≥0∞) : MeasurableSet (employed τ) :=
  (measurableSet_le measurable_const measurable_id).inter
    (measurableSet_le ENNReal.measurable_ofReal measurable_const)

/-- Translation of the shirking-benefit integral by the stage start `a`. -/
lemma sk_shift_integral (a : ℝ) (ha : 0 ≤ a) (τ σ : ℝ≥0∞) (B : Set ℝ) (r c : ℝ) :
    ∫⁻ s in employed (ENNReal.ofReal a + τ),
      (if a < s ∧ ENNReal.ofReal s ≤ ENNReal.ofReal a + σ ∧ s - a ∈ B then
        ENNReal.ofReal (Real.exp (-(r * s)) * c) else 0)
    = ENNReal.ofReal (Real.exp (-(r * a))) * ∫⁻ s in employed τ,
      (if 0 < s ∧ ENNReal.ofReal s ≤ σ ∧ s ∈ B then
        ENNReal.ofReal (Real.exp (-(r * s)) * c) else 0) := by
  rw [← lintegral_indicator (sk_employed_meas _), ← lintegral_indicator (sk_employed_meas _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left_eq_self _ a]
  congr 1
  funext s
  by_cases hs : 0 < s
  · have e1 : (a + s ∈ employed (ENNReal.ofReal a + τ)) ↔ (s ∈ employed τ) := by
      simp only [employed, mem_setOf_eq]
      rw [ENNReal.ofReal_add ha hs.le, ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top]
      exact ⟨fun h => ⟨hs.le, h.2⟩, fun h => ⟨by linarith, h.2⟩⟩
    have e2 : (a < a + s ∧ ENNReal.ofReal (a + s) ≤ ENNReal.ofReal a + σ ∧ a + s - a ∈ B) ↔
        (0 < s ∧ ENNReal.ofReal s ≤ σ ∧ s ∈ B) := by
      rw [ENNReal.ofReal_add ha hs.le, ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top,
        add_sub_cancel_left]
      exact ⟨fun h => ⟨hs, h.2⟩, fun h => ⟨by linarith, h.2⟩⟩
    have e3 : ENNReal.ofReal (Real.exp (-(r * (a + s))) * c) =
        ENNReal.ofReal (Real.exp (-(r * a))) * ENNReal.ofReal (Real.exp (-(r * s)) * c) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [indicator_apply, indicator_apply]
    by_cases h1 : s ∈ employed τ
    · rw [if_pos (e1.mpr h1), if_pos h1]
      by_cases h2 : 0 < s ∧ ENNReal.ofReal s ≤ σ ∧ s ∈ B
      · rw [if_pos (e2.mpr h2), if_pos h2, e3]
      · rw [if_neg (fun h => h2 (e2.mp h)), if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 (e1.mp h)), if_neg h1, mul_zero]
  · rw [indicator_apply, indicator_apply]
    have h1 : ¬ (a < a + s ∧ ENNReal.ofReal (a + s) ≤ ENNReal.ofReal a + σ ∧ a + s - a ∈ B) :=
      fun h => hs (by linarith [h.1])
    have h2 : ¬ (0 < s ∧ ENNReal.ofReal s ≤ σ ∧ s ∈ B) := fun h => hs h.1
    simp only [if_neg h1, if_neg h2, ite_self, mul_zero]

lemma sk_I0_norm (P : Params) (ω : Omega) (B : Set ℝ) (σ τ : ℝ≥0∞) (f : ℝ → ℝ≥0∞) :
    (∫⁻ s in employed τ, (if sT P ω 0 < s ∧ ENNReal.ofReal s ≤ σ ∧
        (normTrunc 0 ω, s - sT P ω 0) ∈ (univ ×ˢ B : Set (Omega × ℝ)) then f s else 0)) =
      ∫⁻ s in employed τ, (if 0 < s ∧ ENNReal.ofReal s ≤ σ ∧ s ∈ B then f s else 0) := by
  congr 1; funext s
  rw [sk_sT_zero, sub_zero]
  by_cases h1 : 0 < s ∧ ENNReal.ofReal s ≤ σ ∧ s ∈ B
  · rw [if_pos h1, if_pos ⟨h1.1, h1.2.1, mem_prod.mpr ⟨mem_univ _, h1.2.2⟩⟩]
  · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1, (mem_prod.mp h.2.2).2⟩)]

/-- The shirking-side stage integral is controlled by the expected continuation payments. -/
lemma sk_Y_le (P : Params) (Γ : Contract) (hΓ : TreeOK P Γ) (B : Set ℝ) (hBm : MeasurableSet B)
    (K : ℝ) (hB : B ⊆ {t | 0 < t ∧ ENNReal.ofReal t ≤ Γ.stop []}) (hBK : B ⊆ Iic K)
    (Λ : ℝ → ℝ) (hΛ : ∀ t, 0 ≤ Λ t) :
    ∫⁻ t in B, ENNReal.ofReal (Real.exp (-(P.mu * Λ t)) * Real.exp (-(P.r * t))) *
      ENNReal.ofReal (P.mu * (P.p * Jv P Γ true t + (1 - P.p) * Jv P Γ false t))
    ≤ ENNReal.ofReal (Real.exp (P.mu * K)) * EPay P Γ := by
  have hmu := P.mu_pos
  have hp0 : 0 ≤ P.p := P.p_pos.le
  have hp1 : 0 ≤ 1 - P.p := by linarith [P.p_lt_one]
  refine le_trans (setLIntegral_mono' hBm (g := fun t => ENNReal.ofReal (Real.exp (P.mu * K)) *
      (ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) *
        (ENNReal.ofReal P.p * EPay P (shiftC Γ (t, true)) +
          ENNReal.ofReal (1 - P.p) * EPay P (shiftC Γ (t, false))))) ?_) ?_
  · intro t ht
    have hJu : 0 ≤ Jv P Γ true t := ENNReal.toReal_nonneg
    have hJo : 0 ≤ Jv P Γ false t := ENNReal.toReal_nonneg
    set J := P.p * Jv P Γ true t + (1 - P.p) * Jv P Γ false t with hJdef
    have hJ : 0 ≤ J := by positivity
    have htK : t ≤ K := hBK ht
    have h1 : Real.exp (-(P.mu * Λ t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hΛ t])
    have hA : Real.exp (-(P.mu * Λ t)) * Real.exp (-(P.r * t)) ≤
        Real.exp (P.mu * K) * Real.exp (-((P.r + P.mu) * t)) := by
      calc Real.exp (-(P.mu * Λ t)) * Real.exp (-(P.r * t)) ≤ 1 * Real.exp (-(P.r * t)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (P.mu * t) * Real.exp (-((P.r + P.mu) * t)) := by
            rw [one_mul, ← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htK hmu.le)) (Real.exp_pos _).le
    calc ENNReal.ofReal (Real.exp (-(P.mu * Λ t)) * Real.exp (-(P.r * t))) *
          ENNReal.ofReal (P.mu * J)
        = ENNReal.ofReal (Real.exp (-(P.mu * Λ t)) * Real.exp (-(P.r * t)) * (P.mu * J)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (Real.exp (P.mu * K) * (P.mu * Real.exp (-((P.r + P.mu) * t))) * J) := by
          apply ENNReal.ofReal_le_ofReal
          calc Real.exp (-(P.mu * Λ t)) * Real.exp (-(P.r * t)) * (P.mu * J)
              ≤ (Real.exp (P.mu * K) * Real.exp (-((P.r + P.mu) * t))) * (P.mu * J) :=
                mul_le_mul_of_nonneg_right hA (by positivity)
            _ = _ := by ring
      _ = ENNReal.ofReal (Real.exp (P.mu * K)) *
            (ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) * ENNReal.ofReal J) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ _ := by
          gcongr
          calc ENNReal.ofReal J ≤ ENNReal.ofReal (P.p * Jv P Γ true t) +
                ENNReal.ofReal ((1 - P.p) * Jv P Γ false t) := ENNReal.ofReal_add_le
            _ = ENNReal.ofReal P.p * ENNReal.ofReal (Jv P Γ true t) +
                ENNReal.ofReal (1 - P.p) * ENNReal.ofReal (Jv P Γ false t) := by
                rw [ENNReal.ofReal_mul hp0, ENNReal.ofReal_mul hp1]
            _ ≤ _ := by
                gcongr
                · exact ENNReal.ofReal_toReal_le
                · exact ENNReal.ofReal_toReal_le
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    refine le_trans ?_ (EPay_rec_ge P Γ hΓ)
    calc _ ≤ ∫⁻ t in {t | 0 < t ∧ ENNReal.ofReal t ≤ Γ.stop []},
          ENNReal.ofReal (P.mu * Real.exp (-((P.r + P.mu) * t))) *
            (ENNReal.ofReal P.p * EPay P (shiftC Γ (t, true)) +
              ENNReal.ofReal (1 - P.p) * EPay P (shiftC Γ (t, false))) := lintegral_mono_set hB
      _ = _ := setLIntegral_congr (stage_ae_eq _)

section AsmS
variable (P : Params) (γ : Contract) (hT : TreeOK P γ) (n : ℕ)
include hT

theorem payoff_shirk_join (V : Set (Omega × ℝ)) (hV : MeasurableSet V) (K : ℝ)
    (hK : ∀ y t, (y, t) ∈ V → t ≤ K) (z ω : Omega) (hz : ∀ k < n, 0 < (z k).1)
    (hω : IsGood P ω) :
    payoff P γ (shirkStrat P n V) (join n z ω) =
      Pre P n γ z + wtL P n γ z *
        payoff P (Gam P n γ z) (shirkStrat P 0 (univ ×ˢ {t | (normTrunc n z, t) ∈ V})) ω := by
  have hB : MeasurableSet {t | (normTrunc n z, t) ∈ V} := measurable_prodMk_left hV
  have hV' : MeasurableSet (univ ×ˢ {t | (normTrunc n z, t) ∈ V} : Set (Omega × ℝ)) :=
    MeasurableSet.univ.prod hB
  have hK' : ∀ y t, (y, t) ∈ (univ ×ˢ {t | (normTrunc n z, t) ∈ V} : Set (Omega × ℝ)) → t ≤ K :=
    fun y t h => hK _ _ (mem_prod.mp h).2
  have hx := isGood_join P n z ω hz hω
  have hω2 := tc_good P 0 _ hV' K hK' ω hω
  rw [payoff_shirk P γ n V hV K hK _ hx, payoff_shirk P (Gam P n γ z) 0 _ hV' K hK' ω hω,
    sk_tc_join P n V K z ω hV' hK', disc_join P γ hT n z _ hz hω2, sk_shirkTime_join,
    normTrunc_join, sT_join_le P n z ω n le_rfl, mul_add, ← add_assoc]
  congr 1
  have h2 := sk_I0_norm P ω {t | (normTrunc n z, t) ∈ V}
    (shirkTime P 0 (univ ×ˢ {t | (normTrunc n z, t) ∈ V}) ω)
    (termTime P (Gam P n γ z) sbar (timeChange P 0 (univ ×ˢ {t | (normTrunc n z, t) ∈ V}) ω))
    (fun s => ENNReal.ofReal (Real.exp (-(P.r * s)) * P.c))
  by_cases ha : aliveLe P n γ z
  · rw [termTime_join_of_aliveLe P n γ z _ hz hω2 ha]
    have hw : wtL P n γ z = ENNReal.ofReal (Real.exp (-(P.r * sT P z n))) := by
      unfold wtL; rw [if_pos ha]
    rw [hw]
    have h1 := sk_shift_integral (sT P z n) (sT_nonneg P z n)
      (termTime P (Gam P n γ z) sbar (timeChange P 0 (univ ×ˢ {t | (normTrunc n z, t) ∈ V}) ω))
      (shirkTime P 0 (univ ×ˢ {t | (normTrunc n z, t) ∈ V}) ω) {t | (normTrunc n z, t) ∈ V}
      P.r P.c
    convert h1.trans (congrArg _ h2.symm) using 4
    all_goals first | exact Iff.rfl | rfl | (split_ifs <;> rfl) | skip
  · have hw : wtL P n γ z = 0 := by unfold wtL; rw [if_neg ha]
    rw [hw, zero_mul, ← lintegral_indicator (sk_employed_meas _)]
    have hlt : termTime P γ sbar (join n z _) < ENNReal.ofReal (sT P z n) :=
      not_le.mp (fun h => ha ((aliveLe_iff P n γ z _ hz hω2).mpr h))
    convert lintegral_zero with s
    rw [indicator_apply_eq_zero]
    intro hs
    refine if_neg (fun h => ?_)
    have : ENNReal.ofReal s < ENNReal.ofReal (sT P z n) := lt_of_le_of_lt hs.2 hlt
    have := (ENNReal.ofReal_lt_ofReal_iff'.mp this).1
    linarith [h.1]

theorem lint_shirk_join (V : Set (Omega × ℝ)) (hV : MeasurableSet V) (K : ℝ)
    (hK : ∀ y t, (y, t) ∈ V → t ≤ K) (z : Omega) (hz : ∀ k < n, 0 < (z k).1) :
    ∫⁻ ω, payoff P γ (shirkStrat P n V) (join n z ω) ∂(law P) =
      Pre P n γ z + wtL P n γ z *
        ∫⁻ ω, payoff P (Gam P n γ z) (shirkStrat P 0 (univ ×ˢ {t | (normTrunc n z, t) ∈ V})) ω
          ∂(law P) := by
  calc ∫⁻ ω, payoff P γ (shirkStrat P n V) (join n z ω) ∂(law P)
      = ∫⁻ ω, (Pre P n γ z + wtL P n γ z * payoff P (Gam P n γ z)
          (shirkStrat P 0 (univ ×ˢ {t | (normTrunc n z, t) ∈ V})) ω) ∂(law P) := by
        apply lintegral_congr_ae
        filter_upwards [ae_good P] with ω hω using
          payoff_shirk_join P γ hT n V hV K hK z ω hz hω
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ (wtL_ne_top P n γ z)]

/-- The per-prefix shirk inequality. -/
theorem shirk_z (V : Set (Omega × ℝ)) (hV : MeasurableSet V) (K : ℝ)
    (hK : ∀ y t, (y, t) ∈ V → t ≤ K) (z : Omega)
    (hz : ∀ k < n, 0 < (z k).1) (hfin : aliveLe P n γ z → EPay P (Gam P n γ z) ≠ ⊤) :
    ∫⁻ ω, discPayment P γ sbar (join n z ω) ∂(law P) +
      wtL P n γ z * ∫⁻ t in {t | (normTrunc n z, t) ∈ V} ∩ stageSet ((Gam P n γ z).stop []),
        ENNReal.ofReal (Real.exp (-(P.mu *
          (volume (Icc 0 t \ {t | (normTrunc n z, t) ∈ V})).toReal)) * Real.exp (-(P.r * t))) *
          ENNReal.ofReal (P.c + P.mu * Wnp P ((Gam P n γ z).stop []) (Jv P (Gam P n γ z) true)
            (Jv P (Gam P n γ z) false) t)
    ≤ ∫⁻ ω, payoff P γ (shirkStrat P n V) (join n z ω) ∂(law P) +
      wtL P n γ z * ∫⁻ t in {t | (normTrunc n z, t) ∈ V} ∩ stageSet ((Gam P n γ z).stop []),
        ENNReal.ofReal (Real.exp (-(P.mu *
          (volume (Icc 0 t \ {t | (normTrunc n z, t) ∈ V})).toReal)) * Real.exp (-(P.r * t))) *
          ENNReal.ofReal (P.mu * (P.p * Jv P (Gam P n γ z) true t +
            (1 - P.p) * Jv P (Gam P n γ z) false t)) := by
  rw [lint_disc_join P γ hT n z hz, lint_shirk_join P γ hT n V hV K hK z hz]
  by_cases ha : aliveLe P n γ z
  swap
  · have hw : wtL P n γ z = 0 := by unfold wtL; rw [if_neg ha]
    simp [hw]
  have hΓ : TreeOK P (Gam P n γ z) := treeOK_gam P γ hT n z hz ha
  have hB : MeasurableSet {t | (normTrunc n z, t) ∈ V} := measurable_prodMk_left hV
  have h0 := stage0_shirk P (Gam P n γ z) hΓ (hfin ha) _ hB K (fun t ht => hK _ _ ht)
  rw [add_assoc, add_assoc, ← mul_add, ← mul_add]
  exact add_le_add le_rfl (mul_le_mul' le_rfl h0)

theorem aemeasurable_payoff_shirk (V : Set (Omega × ℝ)) (hV : MeasurableSet V) (K : ℝ)
    (hK : ∀ y t, (y, t) ∈ V → t ≤ K) :
    AEMeasurable (payoff P γ (shirkStrat P n V)) (law P) := by
  obtain ⟨D, hD, hDeq⟩ := disc_ae_eq_of_treeOK P γ hT
  obtain ⟨-, ⟨τ0, hτ0, hτ0eq⟩, -⟩ := hT
  have htc := measurable_tc P n V hV
  have hsh := measurable_shirkTime P n V hV
  set Fb : Omega × ℝ → ℝ≥0∞ :=
    {q : Omega × ℝ | 0 ≤ q.2 ∧ ENNReal.ofReal q.2 ≤ τ0 (timeChange P n V q.1)}.indicator
      (fun q => if sT P q.1 n < q.2 ∧ ENNReal.ofReal q.2 ≤ shirkTime P n V q.1 ∧
          (normTrunc n q.1, q.2 - sT P q.1 n) ∈ V then
        ENNReal.ofReal (Real.exp (-(P.r * q.2)) * P.c) else 0) with hFbdef
  have hsT : Measurable (fun q : Omega × ℝ => sT P q.1 n) := (measurable_sT P n).comp measurable_fst
  have hFb : Measurable Fb := by
    refine Measurable.indicator (Measurable.ite ?_ ?_ measurable_const) ?_
    · refine (measurableSet_lt hsT measurable_snd).inter ((measurableSet_le
        (ENNReal.measurable_ofReal.comp measurable_snd) (hsh.comp measurable_fst)).inter ?_)
      exact (((normTrunc_measurable n).comp measurable_fst).prodMk
        (measurable_snd.sub hsT)) hV
    · exact ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
        (measurable_snd.const_mul P.r).neg).mul_const _)
    · exact (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le
        (ENNReal.measurable_ofReal.comp measurable_snd) ((hτ0.comp htc).comp measurable_fst))
  refine ⟨fun ω => D (timeChange P n V ω) + ∫⁻ s, Fb (ω, s),
    (hD.comp htc).add hFb.lintegral_prod_right', ?_⟩
  filter_upwards [ae_good P] with ω hω
  have hg := tc_good P n V hV K hK ω hω
  rw [payoff_shirk P γ n V hV K hK ω hω, hDeq _ hg, hτ0eq _ hg,
    ← lintegral_indicator (sk_employed_meas _)]
  rfl


/-- Stage-`n` shirk constraint, restricted to times `t ≤ K`. -/
theorem shirk_stage_K (hIC : IsIC P γ) (hfin : u P γ sbar < ⊤) (K : ℕ) :
    ∀ᵐ z ∂(law P), (∀ k < n, 0 < (z k).1) → aliveLe P n γ z →
      ∀ᵐ t ∂volume, t ∈ stageSet ((Gam P n γ z).stop []) → t ≤ K →
        P.c + P.mu * Wnp P ((Gam P n γ z).stop []) (Jv P (Gam P n γ z) true)
          (Jv P (Gam P n γ z) false) t ≤
          P.mu * (P.p * Jv P (Gam P n γ z) true t + (1 - P.p) * Jv P (Gam P n γ z) false t) := by
  have hmu := P.mu_pos
  have hp0 : 0 ≤ P.p := P.p_pos.le
  have hp1 : 0 ≤ 1 - P.p := by linarith [P.p_lt_one]
  obtain ⟨Ju, hJu, hJueq⟩ := jv_family P γ hT n true
  obtain ⟨Jo, hJo, hJoeq⟩ := jv_family P γ hT n false
  obtain ⟨W, hW, hWeq⟩ := wnp_family P γ hT n
  obtain ⟨S, hS, hSeq⟩ := stage_family P γ hT n
  have hA := measurableSet_aliveSet P γ hT n
  set A := {z : Omega | (∀ k < n, 0 < (z k).1) ∧ aliveLe P n γ z} with hAdef
  set Jb : Omega × ℝ → ℝ := fun q => P.mu * (P.p * Ju q + (1 - P.p) * Jo q) with hJbdef
  have hJb : Measurable Jb := by
    simp only [hJbdef]
    exact measurable_const.mul ((measurable_const.mul hJu).add (measurable_const.mul hJo))
  set V : Set (Omega × ℝ) := {q | normTrunc n q.1 ∈ A ∧ (normTrunc n q.1, q.2) ∈ S ∧
    q.2 ≤ (K : ℝ) ∧ Jb (normTrunc n q.1, q.2) < P.c + P.mu * W (normTrunc n q.1, q.2)} with hVdef
  have hnt : Measurable (fun q : Omega × ℝ => normTrunc n q.1) :=
    (normTrunc_measurable n).comp measurable_fst
  have hnt2 : Measurable (fun q : Omega × ℝ => (normTrunc n q.1, q.2)) := hnt.prodMk measurable_snd
  have hV : MeasurableSet V :=
    (hA.preimage hnt).inter ((hS.preimage hnt2).inter
      ((measurableSet_le measurable_snd measurable_const).inter
        (measurableSet_lt (hJb.comp hnt2) (measurable_const.add
          (measurable_const.mul (hW.comp hnt2))))))
  have hKV : ∀ y t, (y, t) ∈ V → t ≤ (K : ℝ) := fun y t h => h.2.2.1
  have hGnt : ∀ z, Gam P n γ (normTrunc n z) = Gam P n γ z :=
    fun z => Gam_congr P n γ _ z (prefEq_normTrunc P n z)
  have hvals : ∀ z, (∀ k < n, 0 < (z k).1) → aliveLe P n γ z → ∀ t, 0 < t →
      ENNReal.ofReal t ≤ (Gam P n γ z).stop [] →
      Jv P (Gam P n γ z) true t = Ju (normTrunc n z, t) ∧
      Jv P (Gam P n γ z) false t = Jo (normTrunc n z, t) ∧
      Wnp P ((Gam P n γ z).stop []) (Jv P (Gam P n γ z) true) (Jv P (Gam P n γ z) false) t =
        W (normTrunc n z, t) := by
    intro z hz ha t ht hθ
    have hz' := posPrefix_normTrunc n z hz
    have ha' : aliveLe P n γ (normTrunc n z) :=
      (aliveLe_congr P n γ _ z (prefEq_normTrunc P n z)).mpr ha
    have e1 := hJueq _ t hz' ha' ht (by rw [hGnt]; exact hθ)
    have e3 := hJoeq _ t hz' ha' ht (by rw [hGnt]; exact hθ)
    have e2 := hWeq _ t hz' ha'
    rw [hGnt] at e1 e2 e3
    exact ⟨e1, e3, e2⟩
  have hJbv : ∀ z, (∀ k < n, 0 < (z k).1) → aliveLe P n γ z → ∀ t, 0 < t →
      ENNReal.ofReal t ≤ (Gam P n γ z).stop [] →
      P.mu * (P.p * Jv P (Gam P n γ z) true t + (1 - P.p) * Jv P (Gam P n γ z) false t) =
        Jb (normTrunc n z, t) := by
    intro z hz ha t ht hθ
    obtain ⟨e1, e3, -⟩ := hvals z hz ha t ht hθ
    rw [e1, e3]
  have memB : ∀ z, (∀ k < n, 0 < (z k).1) → aliveLe P n γ z → ∀ t,
      ((normTrunc n z, t) ∈ V ↔ (0 < t ∧ ENNReal.ofReal t ≤ (Gam P n γ z).stop [] ∧ t ≤ (K : ℝ) ∧
        P.mu * (P.p * Jv P (Gam P n γ z) true t + (1 - P.p) * Jv P (Gam P n γ z) false t) <
          P.c + P.mu * Wnp P ((Gam P n γ z).stop [])
            (Jv P (Gam P n γ z) true) (Jv P (Gam P n γ z) false) t)) := by
    intro z hz ha t
    have hz' := posPrefix_normTrunc n z hz
    have ha' : aliveLe P n γ (normTrunc n z) :=
      (aliveLe_congr P n γ _ z (prefEq_normTrunc P n z)).mpr ha
    have hS' := hSeq _ t hz' ha'
    rw [hGnt] at hS'
    show (normTrunc n (normTrunc n z) ∈ A ∧ (normTrunc n (normTrunc n z), t) ∈ S ∧
      t ≤ (K : ℝ) ∧ Jb (normTrunc n (normTrunc n z), t) <
        P.c + P.mu * W (normTrunc n (normTrunc n z), t)) ↔ _
    rw [normTrunc_idem, hS']
    constructor
    · rintro ⟨-, ⟨ht, hθ⟩, htK, hlt⟩
      obtain ⟨-, -, e2⟩ := hvals z hz ha t ht hθ
      exact ⟨ht, hθ, htK, by rw [hJbv z hz ha t ht hθ, e2]; exact hlt⟩
    · rintro ⟨ht, hθ, htK, hlt⟩
      obtain ⟨-, -, e2⟩ := hvals z hz ha t ht hθ
      exact ⟨⟨hz', ha'⟩, ⟨ht, hθ⟩, htK, by rw [← hJbv z hz ha t ht hθ, ← e2]; exact hlt⟩
  -- IC applied to the shirk deviation
  have hICσ := hIC (shirkStrat P n V) (shirkStrat_measurable P n V hV K hKV)
  obtain ⟨D, hD, hDeq⟩ := disc_ae_eq_of_treeOK P γ hT
  have hdiscAE : AEMeasurable (discPayment P γ sbar) (law P) :=
    hD.aemeasurable.congr (by filter_upwards [ae_good P] with ω hω using (hDeq ω hω).symm)
  have hpayAE := aemeasurable_payoff_shirk P γ hT n V hV K hKV
  have hus : u P γ sbar = ∫⁻ z, ∫⁻ ω, discPayment P γ sbar (join n z ω) ∂(law P) ∂(law P) := by
    rw [u_sbar_eq]; exact lintegral_join P n _ hdiscAE
  have hu : u P γ (shirkStrat P n V) =
      ∫⁻ z, ∫⁻ ω, payoff P γ (shirkStrat P n V) (join n z ω) ∂(law P) ∂(law P) :=
    lintegral_join P n _ hpayAE
  have hLae : AEMeasurable (fun z => ∫⁻ ω, discPayment P γ sbar (join n z ω) ∂(law P)) (law P) :=
    (aemeasurable_comp_join P n _ hdiscAE).lintegral_prod_right'
  have hLfin : ∀ᵐ z ∂(law P), ∫⁻ ω, discPayment P γ sbar (join n z ω) ∂(law P) < ⊤ :=
    ae_lt_top' hLae (by rw [← hus]; exact hfin.ne)
  have hEfin : ∀ᵐ z ∂(law P), (∀ k < n, 0 < (z k).1) → aliveLe P n γ z →
      EPay P (Gam P n γ z) ≠ ⊤ := by
    filter_upwards [hLfin] with z hz hpos ha htop
    rw [lint_disc_join P γ hT n z hpos, htop, ENNReal.mul_top (wtL_pos P n γ z ha).ne',
      add_top] at hz
    exact lt_irrefl _ hz
  have hwae : AEMeasurable (wtL P n γ) (law P) := by
    refine ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_sT P n).const_mul P.r).neg)).indicator hA).aemeasurable.congr ?_
    filter_upwards [ae_pos_prefix P n] with z hz
    rw [indicator_apply]
    unfold wtL
    by_cases ha : aliveLe P n γ z
    · rw [if_pos (show z ∈ A from ⟨hz, ha⟩), if_pos ha]; rfl
    · rw [if_neg (show z ∉ A from fun h => ha h.2), if_neg ha]
  -- the survival weight
  set Lset : Set ((Omega × ℝ) × ℝ) :=
    {p | 0 ≤ p.2 ∧ p.2 ≤ p.1.2 ∧ (normTrunc n p.1.1, p.2) ∉ V} with hLsetdef
  have hLset : MeasurableSet Lset :=
    (measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_fst.snd).inter
        (hV.preimage (((normTrunc_measurable n).comp measurable_fst.fst).prodMk
          measurable_snd)).compl)
  set Λ : Omega × ℝ → ℝ≥0∞ := fun q => ∫⁻ s, Lset.indicator 1 (q, s) with hΛdef
  have hΛ : Measurable Λ := (measurable_one.indicator hLset).lintegral_prod_right'
  have hΛeq : ∀ z t, Λ (z, t) = volume (Icc 0 t \ {s | (normTrunc n z, s) ∈ V}) := by
    intro z t
    have hm : MeasurableSet (Icc 0 t \ {s | (normTrunc n z, s) ∈ V}) :=
      measurableSet_Icc.diff (measurable_prodMk_left hV)
    show (∫⁻ s, Lset.indicator 1 ((z, t), s)) = _
    rw [← lintegral_indicator_one hm]
    refine lintegral_congr fun s => ?_
    simp only [indicator, hLsetdef, mem_setOf_eq, mem_diff, mem_Icc, Pi.one_apply, and_assoc]
  set φ : Omega × ℝ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (Real.exp (-(P.mu * (Λ q).toReal)) * Real.exp (-(P.r * q.2))) with hφdef
  have hφ : Measurable φ := by
    simp only [hφdef]
    exact ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp
      (measurable_const.mul (ENNReal.measurable_toReal.comp hΛ)).neg).mul
      (Real.measurable_exp.comp (measurable_snd.const_mul _).neg))
  have hφ_pos : ∀ q, 0 < φ q := fun q =>
    ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) (Real.exp_pos _))
  set Vn : Set (Omega × ℝ) := (fun q : Omega × ℝ => (normTrunc n q.1, q.2)) ⁻¹' V with hVndef
  have hVn : MeasurableSet Vn := hV.preimage hnt2
  set fY : Omega × ℝ → ℝ≥0∞ :=
    Vn.indicator (fun q => φ q * ENNReal.ofReal (Jb (normTrunc n q.1, q.2))) with hfYdef
  set fZ : Omega × ℝ → ℝ≥0∞ := Vn.indicator (fun q => φ q *
    ENNReal.ofReal (P.c + P.mu * W (normTrunc n q.1, q.2) - Jb (normTrunc n q.1, q.2)))
    with hfZdef
  have hfY : Measurable fY := Measurable.indicator
    (hφ.mul (ENNReal.measurable_ofReal.comp (hJb.comp hnt2))) hVn
  have hfZ : Measurable fZ := Measurable.indicator
    (hφ.mul (ENNReal.measurable_ofReal.comp
      ((measurable_const.add (measurable_const.mul (hW.comp hnt2))).sub (hJb.comp hnt2)))) hVn
  set Yt : Omega → ℝ≥0∞ := fun z => ∫⁻ t, fY (z, t) with hYtdef
  set Zt : Omega → ℝ≥0∞ := fun z => ∫⁻ t, fZ (z, t) with hZtdef
  have hYt : Measurable Yt := hfY.lintegral_prod_right'
  have hZt : Measurable Zt := hfZ.lintegral_prod_right'
  have hφeq : ∀ z t, φ (z, t) = ENNReal.ofReal (Real.exp (-(P.mu *
      (volume (Icc 0 t \ {t | (normTrunc n z, t) ∈ V})).toReal)) * Real.exp (-(P.r * t))) := by
    intro z t; simp only [hφdef, hΛeq]
  -- identification of the stage integrals
  have hident : ∀ z, (∀ k < n, 0 < (z k).1) →
      wtL P n γ z * ∫⁻ t in {t | (normTrunc n z, t) ∈ V} ∩ stageSet ((Gam P n γ z).stop []),
        ENNReal.ofReal (Real.exp (-(P.mu *
          (volume (Icc 0 t \ {t | (normTrunc n z, t) ∈ V})).toReal)) * Real.exp (-(P.r * t))) *
          ENNReal.ofReal (P.c + P.mu * Wnp P ((Gam P n γ z).stop []) (Jv P (Gam P n γ z) true)
            (Jv P (Gam P n γ z) false) t) = wtL P n γ z * (Yt z + Zt z) ∧
      wtL P n γ z * ∫⁻ t in {t | (normTrunc n z, t) ∈ V} ∩ stageSet ((Gam P n γ z).stop []),
        ENNReal.ofReal (Real.exp (-(P.mu *
          (volume (Icc 0 t \ {t | (normTrunc n z, t) ∈ V})).toReal)) * Real.exp (-(P.r * t))) *
          ENNReal.ofReal (P.mu * (P.p * Jv P (Gam P n γ z) true t +
            (1 - P.p) * Jv P (Gam P n γ z) false t)) = wtL P n γ z * Yt z := by
    intro z hz
    by_cases ha : aliveLe P n γ z
    swap
    · have hw : wtL P n γ z = 0 := by unfold wtL; rw [if_neg ha]
      simp [hw]
    set B : Set ℝ := {t | (normTrunc n z, t) ∈ V} with hBdef
    have hBsub : B ⊆ {t | 0 < t ∧ ENNReal.ofReal t ≤ (Gam P n γ z).stop []} :=
      fun t ht => ⟨((memB z hz ha t).mp ht).1, ((memB z hz ha t).mp ht).2.1⟩
    have hBae : (B ∩ stageSet ((Gam P n γ z).stop []) : Set ℝ) =ᵐ[volume] (B : Set ℝ) := by
      have := ae_eq_set_inter (ae_eq_refl B) (stage_ae_eq ((Gam P n γ z).stop [])).symm
      rwa [inter_eq_left.mpr hBsub] at this
    have hBm : MeasurableSet B := measurable_prodMk_left hV
    have hsec : ∀ (g : ℝ → ℝ≥0∞), ∫⁻ t in B, g t = ∫⁻ t, B.indicator g t :=
      fun g => (lintegral_indicator hBm g).symm
    constructor
    · rw [setLIntegral_congr hBae, hsec]
      congr 1
      rw [hYtdef, hZtdef]
      rw [← lintegral_add_left (f := fun t => fY (z, t)) (hfY.comp measurable_prodMk_left)]
      congr 1; funext t
      simp only [hfYdef, hfZdef, hVndef, indicator, mem_preimage]
      by_cases h1 : (normTrunc n z, t) ∈ V
      · have h1' : t ∈ B := h1
        rw [if_pos h1', if_pos h1, if_pos h1, hφeq]
        obtain ⟨ht, hθ, -, hlt⟩ := (memB z hz ha t).mp h1
        obtain ⟨e1, e3, e2⟩ := hvals z hz ha t ht hθ
        have hJ0 : 0 ≤ Jb (normTrunc n z, t) := by
          rw [← hJbv z hz ha t ht hθ, e1, e3]
          have : 0 ≤ Ju (normTrunc n z, t) := by rw [← e1]; exact ENNReal.toReal_nonneg
          have : 0 ≤ Jo (normTrunc n z, t) := by rw [← e3]; exact ENNReal.toReal_nonneg
          positivity
        rw [e2, ← mul_add, ← ENNReal.ofReal_add hJ0]
        · congr 2; ring
        · rw [← hJbv z hz ha t ht hθ, ← e2]; linarith
      · have h1' : t ∉ B := h1
        rw [if_neg h1', if_neg h1, if_neg h1, add_zero]
    · rw [setLIntegral_congr hBae, hsec]
      congr 1
      rw [hYtdef]
      congr 1; funext t
      simp only [hfYdef, hVndef, indicator, mem_preimage]
      by_cases h1 : (normTrunc n z, t) ∈ V
      · have h1' : t ∈ B := h1
        rw [if_pos h1', if_pos h1, hφeq]
        obtain ⟨ht, hθ, -⟩ := (memB z hz ha t).mp h1
        rw [hJbv z hz ha t ht hθ]
      · have h1' : t ∉ B := h1
        rw [if_neg h1', if_neg h1]
  -- integrated inequality
  have hzineq : ∀ᵐ z ∂(law P),
      (∫⁻ ω, discPayment P γ sbar (join n z ω) ∂(law P)) + wtL P n γ z * (Yt z + Zt z) ≤
        (∫⁻ ω, payoff P γ (shirkStrat P n V) (join n z ω) ∂(law P)) + wtL P n γ z * Yt z := by
    filter_upwards [ae_pos_prefix P n, hEfin] with z hz hfz
    have h := shirk_z P γ hT n V hV K hKV z hz (hfz hz)
    rw [(hident z hz).1, (hident z hz).2] at h
    exact h
  have hYle : ∀ᵐ z ∂(law P), wtL P n γ z * Yt z ≤
      ENNReal.ofReal (Real.exp (P.mu * K)) * ∫⁻ ω, discPayment P γ sbar (join n z ω) ∂(law P) := by
    filter_upwards [ae_pos_prefix P n] with z hz
    rw [lint_disc_join P γ hT n z hz, ← (hident z hz).2]
    by_cases ha : aliveLe P n γ z
    · have hBm : MeasurableSet {t | (normTrunc n z, t) ∈ V} := measurable_prodMk_left hV
      have hY := sk_Y_le P _ (treeOK_gam P γ hT n z hz ha) _ hBm K
        (fun t ht => ⟨((memB z hz ha t).mp ht).1, ((memB z hz ha t).mp ht).2.1⟩)
        (fun t ht => ((memB z hz ha t).mp ht).2.2.1)
        (fun t => (volume (Icc 0 t \ {t | (normTrunc n z, t) ∈ V})).toReal)
        (fun t => ENNReal.toReal_nonneg)
      calc wtL P n γ z * _ ≤ wtL P n γ z * (ENNReal.ofReal (Real.exp (P.mu * K)) *
            EPay P (Gam P n γ z)) := by
            gcongr
            exact le_trans (lintegral_mono_set inter_subset_left) hY
        _ = ENNReal.ofReal (Real.exp (P.mu * K)) * (wtL P n γ z * EPay P (Gam P n γ z)) := by ring
        _ ≤ _ := by gcongr; exact le_add_self
    · have hw : wtL P n γ z = 0 := by unfold wtL; rw [if_neg ha]
      simp [hw]
  have hIY : ∫⁻ z, wtL P n γ z * Yt z ∂(law P) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.exp (P.mu * K)) * u P γ sbar)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) ?_
    rw [hus, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae hYle
  have hwY : AEMeasurable (fun z => wtL P n γ z * Yt z) (law P) := hwae.mul hYt.aemeasurable
  have hwZ : AEMeasurable (fun z => wtL P n γ z * Zt z) (law P) := hwae.mul hZt.aemeasurable
  have htot : u P γ sbar + (∫⁻ z, wtL P n γ z * Yt z ∂(law P) +
      ∫⁻ z, wtL P n γ z * Zt z ∂(law P)) ≤ u P γ sbar + ∫⁻ z, wtL P n γ z * Yt z ∂(law P) := by
    calc u P γ sbar + (∫⁻ z, wtL P n γ z * Yt z ∂(law P) + ∫⁻ z, wtL P n γ z * Zt z ∂(law P))
        = u P γ sbar + ∫⁻ z, wtL P n γ z * (Yt z + Zt z) ∂(law P) := by
          rw [← lintegral_add_left' hwY]; simp_rw [mul_add]
      _ ≤ ∫⁻ z, ((∫⁻ ω, discPayment P γ sbar (join n z ω) ∂(law P)) +
            wtL P n γ z * (Yt z + Zt z)) ∂(law P) := by
          rw [hus]; exact le_lintegral_add _ _
      _ ≤ ∫⁻ z, ((∫⁻ ω, payoff P γ (shirkStrat P n V) (join n z ω) ∂(law P)) +
            wtL P n γ z * Yt z) ∂(law P) := lintegral_mono_ae hzineq
      _ = u P γ (shirkStrat P n V) + ∫⁻ z, wtL P n γ z * Yt z ∂(law P) := by
          rw [lintegral_add_right' _ hwY, hu]
      _ ≤ _ := add_le_add hICσ le_rfl
  have hIZ : ∫⁻ z, wtL P n γ z * Zt z ∂(law P) = 0 := by
    have h1 := ENNReal.le_of_add_le_add_left hfin.ne htot
    have h2 : ∫⁻ z, wtL P n γ z * Yt z ∂(law P) + ∫⁻ z, wtL P n γ z * Zt z ∂(law P) ≤
        ∫⁻ z, wtL P n γ z * Yt z ∂(law P) + 0 := by rw [add_zero]; exact h1
    exact le_antisymm (ENNReal.le_of_add_le_add_left hIY h2) bot_le
  have hZ0 : ∀ᵐ z ∂(law P), wtL P n γ z * Zt z = 0 := by
    have := (lintegral_eq_zero_iff' hwZ).mp hIZ
    filter_upwards [this] with z hz using hz
  -- conclusion
  filter_upwards [hZ0] with z hz0 hz ha
  have hZz : Zt z = 0 := by
    rcases mul_eq_zero.mp hz0 with h | h
    · exact absurd h (wtL_pos P n γ z ha).ne'
    · exact h
  have hae : ∀ᵐ t ∂volume, fZ (z, t) = 0 :=
    (lintegral_eq_zero_iff (hfZ.comp measurable_prodMk_left)).mp hZz
  have hne0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hae, hne0] with t ht ht0 hst htK
  by_contra hlt
  push Not at hlt
  have hpos : 0 < t := lt_of_le_of_ne hst.1 (Ne.symm ht0)
  have hmem : (normTrunc n z, t) ∈ V :=
    (memB z hz ha t).mpr ⟨hpos, hst.2.le, htK, hlt⟩
  have hval : fZ (z, t) ≠ 0 := by
    simp only [hfZdef, hVndef, indicator, mem_preimage, if_pos hmem]
    obtain ⟨-, -, e2⟩ := hvals z hz ha t hpos hst.2.le
    refine mul_ne_zero (hφ_pos _).ne' ?_
    rw [← hJbv z hz ha t hpos hst.2.le, ← e2]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  exact hval ht

/-- **Stage-`n` shirk constraint from global IC.** -/
theorem shirk_stage (hIC : IsIC P γ) (hfin : u P γ sbar < ⊤) :
    ∀ᵐ z ∂(law P), (∀ k < n, 0 < (z k).1) → aliveLe P n γ z →
      ∀ᵐ t ∂volume, t ∈ stageSet ((Gam P n γ z).stop []) →
        P.beta + Wnp P ((Gam P n γ z).stop []) (Jv P (Gam P n γ z) true)
          (Jv P (Gam P n γ z) false) t ≤
          P.p * Jv P (Gam P n γ z) true t + (1 - P.p) * Jv P (Gam P n γ z) false t := by
  have hmu := P.mu_pos
  have hall := ae_all_iff.mpr (fun K : ℕ => shirk_stage_K P γ hT n hIC hfin K)
  filter_upwards [hall] with z hz hpos ha
  have ht := ae_all_iff.mpr (fun K : ℕ => hz K hpos ha)
  filter_upwards [ht] with t htK hst
  have h := htK ⌈t⌉₊ hst (Nat.le_ceil t)
  unfold Params.beta
  rw [div_add' _ _ _ hmu.ne', div_le_iff₀ hmu]
  linarith

end AsmS

end DoubleMoralHazard.Baseline


-- ===== Solutions/DMH/P2Sol.lean =====

open DoubleMoralHazard.Baseline in
theorem solution (P : Params) :
    (P.c ≤ P.mu * P.p * P.Ru → ∀ F : ℝ → ℝ, IsSol1 P F → ∀ γ ∈ GammaIC P, ∀ w : ℝ, 0 ≤ w →
      u P γ sbar = ENNReal.ofReal w → U P γ ≤ F w) ∧
    (P.mu * P.p * P.Ru < P.c ∧ P.c < P.mu * P.Ru → ∀ F : ℝ → ℝ, IsSol2 P F →
      ∀ γ ∈ GammaIC P, ∀ w : ℝ, 0 ≤ w →
      u P γ sbar = ENNReal.ofReal w → U P γ ≤ F w) ∧
    (P.mu * P.Ru ≤ P.c → ∀ F : ℝ → ℝ, IsSol3 P F → ∀ γ ∈ GammaIC P, ∀ w : ℝ, 0 ≤ w →
      u P γ sbar = ENNReal.ofReal w → U P γ ≤ F w) :=
  prop2_of_shirk P (fun γ hγ n => shirk_stage P γ (treeOK_of_mem P γ hγ.1) n hγ.2.1 hγ.2.2)
