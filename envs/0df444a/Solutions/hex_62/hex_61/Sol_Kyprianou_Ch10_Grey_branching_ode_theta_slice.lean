-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_ode_theta_slice
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T04:45:09.631377+00:00
-- url     : https://prove2.me/submissions/82ca9d42-d2d6-40dd-a561-44507c28ec39

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_dc.hex_85.Thm_Kyprianou_Ch10_Grey_branching_psi_sign_structure
import Theorems.hex_ab.hex_61.Thm_Kyprianou_Ch10_Grey_branching_time_map
import Theorems.hex_20.hex_75.Thm_Kyprianou_Ch10_Grey_branching_ode_root_slice
import Theorems.hex_07.hex_79.Thm_Kyprianou_Ch10_Grey_branching_ode_interior_slice
import Theorems.hex_73.hex_88.Thm_Kyprianou_Ch10_Grey_branching_ode_endpoint_branch
import Theorems.hex_06.hex_e7.Thm_Kyprianou_Ch10_Grey_branching_ode_endpoint_branch_tail
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- Step B4b (final assembly) of the keystone cumulant-ODE build: the full
θ-slice for `Kyprianou.Ch10.Round8.theorem10_1_cumulant_ode_solution`.

Case split on `θ` and on `f(θ) = psi T θ`:
- `f(θ) = 0`: the constant slice (B4b-A root_slice).
- `θ > 0`, `f(θ) ≠ 0`: the interior maximal branch (interior_slice, which
  discharges its own surjectivity from B3 + B2 and applies B4a / its tail).
- `θ = 0`, killing `= 0`: then `f(0) = -killing = 0`, so the constant slice
  again (B4b-A with `θ = 0`).
- `θ = 0`, killing `> 0`: the endpoint branch. Let `b` be the infimum of the
  roots above `0` (when one exists). Then `f < 0` on `(0, b)` by the
  intermediate value theorem from `f(0) = -killing < 0`, `Φ₀(w) = ∫₀^w dq/f(q)`
  is continuous on `[0, w₁]` (FTC at `0`, B3(1) away from `0`) and
  `Φ₀(w) → -∞` as `w ↑ b` — at a root `b` by B3(2R), and with no root above by
  the B2 linear lower bound comparison with `1/(A + Bq)` (logarithmic
  divergence, as in the interior node). Surjectivity of `Φ₀` onto `(-∞, 0]`
  then follows by IVT, and the endpoint branch (finite `b`) or its tail
  variant (no root above) gives the slice. -/
theorem solution (T : Mechanism.Parameters) :
    ∀ (θ : ℝ≥0), ∃ v : ℝ → ℝ, v 0 = θ ∧ (∀ t, 0 ≤ t → 0 ≤ v t) ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => v s)
        (-(Mechanism.psi T (Real.toNNReal (v t)))) (Ici 0) t) := by
  classical
  intro θ
  have hB2 := Kyprianou.Ch10.Grey.branching_psi_sign_structure T
  have hB3 := Kyprianou.Ch10.Grey.branching_time_map T
  have hRoot := Kyprianou.Ch10.Grey.branching_ode_root_slice T
  have hInt := Kyprianou.Ch10.Grey.branching_ode_interior_slice T
  have hEnd := Kyprianou.Ch10.Grey.branching_ode_endpoint_branch T
  have hEndT := Kyprianou.Ch10.Grey.branching_ode_endpoint_branch_tail T
  obtain ⟨_, hcontpsi, hconv⟩ :=
    Kyprianou.Ch10.Grey.branching_psi_continuous_convex T
  have htoNN : Continuous Real.toNNReal := by
    rw [show Real.toNNReal = fun x : ℝ => ⟨max x 0, le_max_right x 0⟩ from rfl]
    exact Continuous.subtype_mk (continuous_id.max continuous_const)
      (fun x => le_max_right x 0)
  have hcont : Continuous (fun q : ℝ => Mechanism.psi T (Real.toNNReal q)) :=
    hcontpsi.comp htoNN
  have hpsi0 : Mechanism.psi T 0 = -(T.killing : ℝ) := by
    simp [Mechanism.psi, Mechanism.jumpIntegrand]
  have hf0 : Mechanism.psi T (Real.toNNReal 0) = -(T.killing : ℝ) := by
    rw [Real.toNNReal_zero]; exact hpsi0
  by_cases hfθ : Mechanism.psi T θ = 0
  · exact hRoot θ hfθ
  · by_cases hθ0 : (θ : ℝ) = 0
    · -- θ = 0 with killing > 0: the endpoint branch.
      have hf0ne : Mechanism.psi T (Real.toNNReal 0) ≠ 0 := by
        rw [show Real.toNNReal (0 : ℝ) = θ by rw [← hθ0, Real.toNNReal_coe]]
        exact hfθ
      have hkillpos : 0 < (T.killing : ℝ) := by
        by_contra hc
        push Not at hc
        have hkeq : (T.killing : ℝ) = 0 := le_antisymm hc (NNReal.coe_nonneg _)
        rw [hf0, hkeq, neg_zero] at hf0ne
        exact hf0ne rfl
      have hf0neg : Mechanism.psi T (Real.toNNReal 0) < 0 := by
        rw [hf0]; exact neg_lt_zero.mpr hkillpos
      -- A ball around 0 on which f never vanishes.
      have h1 : ∀ᶠ q in 𝓝 (0 : ℝ), Mechanism.psi T (Real.toNNReal q) ≠ 0 :=
        (hcont.tendsto 0).eventually (isOpen_ne.mem_nhds hf0ne)
      obtain ⟨δ, hδpos, hδball⟩ : ∃ δ : ℝ, 0 < δ ∧
          ∀ q ∈ Ioo (-δ) δ, Mechanism.psi T (Real.toNNReal q) ≠ 0 := by
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h1
        exact ⟨ε, hε, fun q hq => hball (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]
          exact abs_lt.mpr ⟨hq.1, hq.2⟩)⟩
      -- The time map anchored at 0.
      set Φ₀ : ℝ → ℝ := fun w => ∫ q in 0..w,
        (Mechanism.psi T (Real.toNNReal q))⁻¹ with hΦ_def
      have hΦ0 : Φ₀ 0 = 0 := by
        simp only [hΦ_def]
        exact intervalIntegral.integral_same
      -- Integrability on [0, w] for w ≤ δ/2 (1/f is continuous there).
      have hInt0small : ∀ w : ℝ, 0 ≤ w → w ≤ δ / 2 →
          IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
            volume 0 w := by
        intro w hw hwδ
        have hcontI : ContinuousOn (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
            (Icc 0 w) := by
          apply (hcont.continuousOn).inv₀
          intro q hq
          exact hδball q ⟨by linarith [hq.1, hδpos],
            by linarith [hq.2, hwδ, hδpos]⟩
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hw]
        exact hcontI
      -- Integrability on [0, w] in general, given nonvanishing on [δ/2, w].
      have hInt0 : ∀ w : ℝ, 0 ≤ w →
          (∀ q ∈ Icc (δ / 2) w, Mechanism.psi T (Real.toNNReal q) ≠ 0) →
          IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
            volume 0 w := by
        intro w hw hne'
        by_cases hwδ : w ≤ δ / 2
        · exact hInt0small w hw hwδ
        · have hInt1 : IntervalIntegrable
              (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume 0 (δ / 2) :=
            hInt0small (δ / 2) (by linarith [hδpos]) le_rfl
          have hInt2 : IntervalIntegrable
              (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume (δ / 2) w := by
            apply ContinuousOn.intervalIntegrable
            rw [Set.uIcc_of_le (by linarith : δ / 2 ≤ w)]
            exact (hB3.1 (δ / 2) w (by linarith [hδpos]) (by linarith) hne').1
          exact IntervalIntegrable.trans hInt1 hInt2
      -- Φ₀ has derivative 1/f(0) at 0 (FTC applied to ∫₋₁^·).
      have hΦ0deriv : HasDerivAt Φ₀ (Mechanism.psi T (Real.toNNReal 0))⁻¹ 0 := by
        have hδne : ∀ q ∈ Icc (-1) (δ / 2),
            Mechanism.psi T (Real.toNNReal q) ≠ 0 := by
          intro q hq
          rcases lt_or_ge q 0 with hq0 | hq0
          · rw [show Real.toNNReal q = Real.toNNReal 0 by
              rw [Real.toNNReal_of_nonpos hq0.le, Real.toNNReal_zero]]
            exact hf0ne
          · exact hδball q ⟨by linarith [hq0, hδpos],
              by linarith [hq.2, hδpos]⟩
        have hcont_g : ContinuousOn (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
            (Icc (-1) (δ / 2)) :=
          (hcont.continuousOn).inv₀ hδne
        have hInt_neg1_0 : IntervalIntegrable
            (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume (-1) 0 := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
          exact hcont_g.mono (Icc_subset_Icc le_rfl (by linarith [hδpos]))
        have h0mem : (0 : ℝ) ∈ Icc (-1) (δ / 2) := ⟨by norm_num, by linarith [hδpos]⟩
        have hFTC : HasDerivAt
            (fun u => ∫ q in (-1)..u, (Mechanism.psi T (Real.toNNReal q))⁻¹)
            (Mechanism.psi T (Real.toNNReal 0))⁻¹ 0 :=
          intervalIntegral.integral_hasDerivAt_right hInt_neg1_0
            (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
              (hcont_g.mono Ioo_subset_Icc_self) 0 ⟨by norm_num, by linarith [hδpos]⟩)
            (hcont_g.continuousAt (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0)
              (by linarith [hδpos])))
        have h2 := hFTC.sub_const (∫ q in (-1)..0, (Mechanism.psi T (Real.toNNReal q))⁻¹)
        apply h2.congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
          (show (0 : ℝ) < δ / 2 by linarith [hδpos])] with u hu
        show Φ₀ u = (∫ q in (-1)..u, (Mechanism.psi T (Real.toNNReal q))⁻¹)
          - ∫ q in (-1)..0, (Mechanism.psi T (Real.toNNReal q))⁻¹
        have hInt0u : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
            volume 0 u :=
          (hcont_g.mono (Set.uIcc_subset_Icc ⟨by norm_num, by linarith [hδpos]⟩
            ⟨hu.1.le, hu.2.le⟩)).intervalIntegrable
        have hadd := intervalIntegral.integral_add_adjacent_intervals hInt_neg1_0 hInt0u
        simp only [hΦ_def]
        rw [← hadd]
        ring
      -- Roots above 0 and the maximal nonvanishing interval (0, b).
      set Sright : Set ℝ := {q : ℝ | 0 < q ∧
        Mechanism.psi T (Real.toNNReal q) = 0} with hSright_def
      have hSright_bdd : BddBelow Sright := ⟨0, fun q hq => hq.1.le⟩
      set b : ℝ := if Sright.Nonempty then sInf Sright else 1 with hb_def
      have hbθ : Sright.Nonempty → 0 < b := by
        intro hne
        rw [hb_def, if_pos hne]
        apply lt_of_lt_of_le hδpos (le_csInf hne ?_)
        intro q hq
        by_contra hcon
        push Not at hcon
        exact hδball q ⟨by linarith [hq.1, hδpos], hcon⟩ hq.2
      have hb_le : ∀ q : ℝ, 0 < q →
          Mechanism.psi T (Real.toNNReal q) = 0 → b ≤ q := by
        intro q hq hfq
        by_cases hne : Sright.Nonempty
        · rw [hb_def, if_pos hne]
          exact csInf_le hSright_bdd ⟨hq, hfq⟩
        · exfalso; exact hne ⟨q, hq, hfq⟩
      have hbne : ∀ q ∈ Ioo 0 b,
          Mechanism.psi T (Real.toNNReal q) ≠ 0 := by
        intro q hq hfq
        exact (not_le.mpr hq.2) (hb_le q hq.1 hfq)
      have hb_root : Sright.Nonempty →
          Mechanism.psi T (Real.toNNReal b) = 0 := by
        intro hne
        have hZ : IsClosed {q : ℝ | Mechanism.psi T (Real.toNNReal q) = 0} :=
          isClosed_singleton.preimage hcont
        have hmem : b ∈ closure Sright := by
          rw [hb_def, if_pos hne]
          exact csInf_mem_closure hne hSright_bdd
        have hsub : closure Sright ⊆
            {q : ℝ | Mechanism.psi T (Real.toNNReal q) = 0} := by
          rw [IsClosed.closure_subset_iff hZ]
          intro q hq; exact hq.2
        exact hsub hmem
      have hneIoi_of : ¬ Sright.Nonempty → ∀ q ∈ Ioi 0,
          Mechanism.psi T (Real.toNNReal q) ≠ 0 := by
        intro hnr q hq hfq
        exact hnr ⟨q, hq, hfq⟩
      -- Sign of f at q > 0, from f(0) < 0 by IVT, given no root in (0, q).
      have hneg0_aux : ∀ q : ℝ, 0 < q →
          Mechanism.psi T (Real.toNNReal q) ≠ 0 →
          (∀ r ∈ Ioo 0 q, Mechanism.psi T (Real.toNNReal r) ≠ 0) →
          Mechanism.psi T (Real.toNNReal q) < 0 := by
        intro q hq hfq hnr
        by_contra hcon
        push Not at hcon
        rcases lt_or_eq_of_le hcon with hfq2 | hfq2
        · have hmem : (0 : ℝ) ∈ Icc (Mechanism.psi T (Real.toNNReal 0))
              (Mechanism.psi T (Real.toNNReal q)) := ⟨hf0neg.le, hfq2.le⟩
          obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hq.le hcont.continuousOn hmem
          have hr0 : 0 < r := by
            by_contra hc
            push Not at hc
            have hreq : r = 0 := le_antisymm hc hr.1
            rw [hreq] at hfr
            exact hf0ne hfr
          have hrq : r < q := by
            by_contra hc
            push Not at hc
            have hreq : r = q := le_antisymm hr.2 hc
            rw [hreq] at hfr
            exact absurd hfr (ne_of_gt hfq2)
          exact hnr r ⟨hr0, hrq⟩ hfr
        · exact hfq hfq2.symm
      -- Anchor shift at a positive left end, given integrability from 0.
      have hanchor0 : ∀ (a' b' w : ℝ), 0 < a' → a' ≤ b' →
          IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
            volume 0 a' →
          (∀ q ∈ Icc a' b', Mechanism.psi T (Real.toNNReal q) ≠ 0) →
          w ∈ Icc a' b' →
          Φ₀ w = (∫ q in a'..w, (Mechanism.psi T (Real.toNNReal q))⁻¹)
            - ∫ q in a'..0, (Mechanism.psi T (Real.toNNReal q))⁻¹ := by
        intro a' b' w ha'pos ha'b' hInt0' hne' hw
        have hB3a := hB3.1 a' b' ha'pos ha'b' hne'
        have hInt2 : IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
            volume a' w := by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le (show a' ≤ w by linarith [hw.1])]
          exact hB3a.1.mono (Icc_subset_Icc le_rfl hw.2)
        have hadd := intervalIntegral.integral_add_adjacent_intervals hInt0' hInt2
        simp only [hΦ_def]
        rw [← hadd, intervalIntegral.integral_symm]
        ring
      by_cases hR : Sright.Nonempty
      · -- A root exists above 0: finite endpoint branch on (0, b).
        have hb0 : 0 < b := hbθ hR
        have hfb : Mechanism.psi T (Real.toNNReal b) = 0 := hb_root hR
        have hneg0 : ∀ q ∈ Ioo 0 b,
            Mechanism.psi T (Real.toNNReal q) < 0 := by
          intro q hq
          exact hneg0_aux q hq.1 (hbne q hq)
            (fun r hr => hbne r ⟨hr.1, lt_trans hr.2 hq.2⟩)
        -- Φ₀ has derivative 1/f at w ∈ (0, b), given integrability from 0.
        have hΦderiv0 : ∀ (a' w : ℝ), 0 < a' → a' < w → w < b →
            IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
              volume 0 a' →
            HasDerivAt Φ₀ (Mechanism.psi T (Real.toNNReal w))⁻¹ w := by
          intro a' w ha' haw hwb hInt0'
          set b' := (w + b) / 2 with hb'_def
          have hb' : w < b' ∧ b' < b := ⟨by linarith, by linarith⟩
          have hne' : ∀ q ∈ Icc a' b',
              Mechanism.psi T (Real.toNNReal q) ≠ 0 := by
            intro q hq
            exact hbne q ⟨by linarith [hq.1, ha'], by linarith [hq.2, hb'.2]⟩
          have hB3a := hB3.1 a' b' ha' (by linarith [haw, hb'.1]) hne'
          have hderiv_a : HasDerivAt
              (fun u => ∫ q in a'..u, (Mechanism.psi T (Real.toNNReal q))⁻¹)
              (Mechanism.psi T (Real.toNNReal w))⁻¹ w :=
            hB3a.2.1 w ⟨by linarith [haw], by linarith [hb'.1]⟩
          have hEq : (fun u => (∫ q in a'..u, (Mechanism.psi T (Real.toNNReal q))⁻¹)
                - ∫ q in a'..0, (Mechanism.psi T (Real.toNNReal q))⁻¹)
              =ᶠ[𝓝 w] Φ₀ := by
            filter_upwards [Ioo_mem_nhds haw hb'.1] with u hu
            exact (hanchor0 a' b' u ha' (by linarith [haw, hb'.1]) hInt0' hne'
              ⟨hu.1.le, hu.2.le⟩).symm
          have h2 := hderiv_a.sub_const
            (∫ q in a'..0, (Mechanism.psi T (Real.toNNReal q))⁻¹)
          exact h2.congr_of_eventuallyEq hEq.symm
        -- Φ₀ is continuous on [0, w] for w < b.
        have hΦcont : ∀ w : ℝ, w < b → ContinuousOn Φ₀ (Icc 0 w) := by
          intro w hw x hx
          rcases eq_or_lt_of_le hx.1 with hx0 | hx0
          · subst hx0
            exact hΦ0deriv.continuousAt.continuousWithinAt
          · exact (hΦderiv0 (x / 2) x (by linarith) (by linarith)
              (by linarith [hx.2, hw])
              (hInt0 (x / 2) (by linarith [hx0]) (fun q hq => hbne q
                ⟨by linarith [hq.1], by linarith [hq.2, hx.2, hw]⟩))).continuousAt.continuousWithinAt
        -- Right divergence from B3(2R) at the root b, via a midpoint c.
        have hdivR_aux : ∀ (c : ℝ), c ∈ Ioo 0 b →
            Tendsto (fun v => |∫ q in c..v,
                (Mechanism.psi T (Real.toNNReal q))⁻¹|) (𝓝[<] b) atTop →
            ∀ K : ℝ, ∃ w1 ∈ Ioo 0 b, Φ₀ w1 < K := by
          intro c hcmem hdiv K
          have hev := hdiv.eventually (Ioi_mem_atTop
            (|K| + |(∫ q in 0..c, (Mechanism.psi T (Real.toNNReal q))⁻¹)| + 1))
          have hIoo : ∀ᶠ v in 𝓝[<] b, v ∈ Ioo c b := Ioo_mem_nhdsLT hcmem.2
          obtain ⟨w1, hw1big, hw1mem⟩ := (hev.and hIoo).exists
          have hInt1 : IntervalIntegrable
              (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume 0 c :=
            hInt0 c (by linarith [hcmem.1]) (fun q hq => hbne q
              ⟨by linarith [hq.1, hcmem.1], by linarith [hq.2, hcmem.2]⟩)
          have hInt2 : IntervalIntegrable
              (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume c w1 := by
            have hB3a := hB3.1 c w1 (by linarith [hcmem.1, hb0])
              (by linarith [hw1mem.1]) (fun q hq => hbne q
                ⟨by linarith [hq.1, hcmem.1], by linarith [hq.2, hw1mem.2]⟩)
            apply ContinuousOn.intervalIntegrable
            rw [Set.uIcc_of_le (by linarith [hw1mem.1] : c ≤ w1)]
            exact hB3a.1
          have hnonpos : (∫ q in c..w1,
              (Mechanism.psi T (Real.toNNReal q))⁻¹) ≤ 0 := by
            rw [← neg_nonneg, ← intervalIntegral.integral_neg]
            apply intervalIntegral.integral_nonneg (by linarith [hw1mem.1] : c ≤ w1)
            intro q hq
            exact neg_nonneg.mpr (inv_nonpos.mpr (hneg0 q
              ⟨by linarith [hq.1, hcmem.1], by linarith [hq.2, hw1mem.2]⟩).le)
          have hadd : (∫ q in 0..w1, (Mechanism.psi T (Real.toNNReal q))⁻¹)
              = (∫ q in 0..c, (Mechanism.psi T (Real.toNNReal q))⁻¹)
                + ∫ q in c..w1, (Mechanism.psi T (Real.toNNReal q))⁻¹ :=
            (intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2).symm
          have hΦw1 : Φ₀ w1 = (∫ q in 0..c, (Mechanism.psi T (Real.toNNReal q))⁻¹)
              + ∫ q in c..w1, (Mechanism.psi T (Real.toNNReal q))⁻¹ := by
            simp only [hΦ_def]
            exact hadd
          rw [abs_of_nonpos hnonpos] at hw1big
          refine ⟨w1, ⟨by linarith [hw1mem.1, hcmem.1], hw1mem.2⟩, ?_⟩
          rw [hΦw1]
          have hC : (∫ q in 0..c, (Mechanism.psi T (Real.toNNReal q))⁻¹)
              ≤ |(∫ q in 0..c, (Mechanism.psi T (Real.toNNReal q))⁻¹)| :=
            le_abs_self _
          have hK : -|K| ≤ K := neg_abs_le _
          linarith [hw1big, hC, hK]
        have hdivR : ∀ K : ℝ, ∃ w1 ∈ Ioo 0 b, Φ₀ w1 < K := by
          intro K
          have h2R := hB3.2.2.2.1 b (b / 2) (by linarith [hb0]) (by linarith [hb0])
            hfb (fun q hq => hbne q ⟨by linarith [hq.1, hb0], by linarith [hq.2]⟩)
          exact hdivR_aux (b - (b / 2) / 2)
            ⟨by linarith [hb0], by linarith [hb0]⟩ h2R K
        have hsurj : ∀ t : ℝ, 0 ≤ t → ∃ w ∈ Ico 0 b,
            (∫ q in 0..w, (Mechanism.psi T (Real.toNNReal q))⁻¹) = -t := by
          intro t ht
          by_cases ht0 : t = 0
          · refine ⟨0, ⟨le_refl 0, hb0⟩, ?_⟩
            subst ht0; simp
          · obtain ⟨w1, hw1mem, hw1lt⟩ := hdivR (-t)
            have hcontI : ContinuousOn Φ₀ (Icc 0 w1) := hΦcont w1 hw1mem.2
            have hmem : (-t) ∈ Icc (Φ₀ w1) (Φ₀ 0) :=
              ⟨hw1lt.le, by rw [hΦ0]; linarith⟩
            obtain ⟨w, hw, hΦw⟩ :=
              intermediate_value_Icc' hw1mem.1.le hcontI hmem
            exact ⟨w, ⟨hw.1, lt_of_le_of_lt hw.2 hw1mem.2⟩,
              by simp only [hΦ_def] at hΦw; exact hΦw⟩
        obtain ⟨v, hv0, hvMem, hderiv⟩ := hEnd b hb0 hbne hsurj
        exact ⟨v, by rw [hv0]; exact hθ0.symm, fun t ht => (hvMem t ht).1, hderiv⟩
      · -- No root above 0: unbounded endpoint branch on (0, ∞).
        have hneIoi : ∀ q ∈ Ioi 0,
            Mechanism.psi T (Real.toNNReal q) ≠ 0 := hneIoi_of hR
        have hneg0 : ∀ q ∈ Ioi 0,
            Mechanism.psi T (Real.toNNReal q) < 0 := by
          intro q hq
          exact hneg0_aux q hq (hneIoi q hq) (fun r hr => hneIoi r hr.1)
        -- Φ₀ has derivative 1/f at w > 0, given integrability from 0.
        have hΦderiv0 : ∀ (a' w : ℝ), 0 < a' → a' < w →
            IntervalIntegrable (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹)
              volume 0 a' →
            HasDerivAt Φ₀ (Mechanism.psi T (Real.toNNReal w))⁻¹ w := by
          intro a' w ha' haw hInt0'
          set b' := w + 1 with hb'_def
          have hb' : w < b' := by linarith
          have hne' : ∀ q ∈ Icc a' b',
              Mechanism.psi T (Real.toNNReal q) ≠ 0 := by
            intro q hq
            exact hneIoi q (lt_of_lt_of_le ha' hq.1)
          have hB3a := hB3.1 a' b' ha' (by linarith [haw, hb']) hne'
          have hderiv_a : HasDerivAt
              (fun u => ∫ q in a'..u, (Mechanism.psi T (Real.toNNReal q))⁻¹)
              (Mechanism.psi T (Real.toNNReal w))⁻¹ w :=
            hB3a.2.1 w ⟨by linarith [haw], by linarith [hb']⟩
          have hEq : (fun u => (∫ q in a'..u, (Mechanism.psi T (Real.toNNReal q))⁻¹)
                - ∫ q in a'..0, (Mechanism.psi T (Real.toNNReal q))⁻¹)
              =ᶠ[𝓝 w] Φ₀ := by
            filter_upwards [Ioo_mem_nhds haw hb'] with u hu
            exact (hanchor0 a' b' u ha' (by linarith [haw, hb']) hInt0' hne'
              ⟨hu.1.le, hu.2.le⟩).symm
          have h2 := hderiv_a.sub_const
            (∫ q in a'..0, (Mechanism.psi T (Real.toNNReal q))⁻¹)
          exact h2.congr_of_eventuallyEq hEq.symm
        -- Φ₀ is continuous on [0, w] for every w > 0.
        have hΦcont : ∀ w : ℝ, 0 < w → ContinuousOn Φ₀ (Icc 0 w) := by
          intro w hw x hx
          rcases eq_or_lt_of_le hx.1 with hx0 | hx0
          · subst hx0
            exact hΦ0deriv.continuousAt.continuousWithinAt
          · exact (hΦderiv0 (x / 2) x (by linarith) (by linarith)
              (hInt0 (x / 2) (by linarith [hx0]) (fun q hq => hneIoi q
                (lt_of_lt_of_le (half_pos hδpos) hq.1)))).continuousAt.continuousWithinAt
        -- Right divergence (no root above): B2 linear lower bound, log comparison.
        have hdivR_tail : ∀ K : ℝ, ∃ w1 ∈ Ioi 0, Φ₀ w1 < K := by
          intro K
          set A : ℝ := (T.killing : ℝ) + (T.jumps (Ici (1 : ℝ≥0))).toReal with hA_def
          set B : ℝ := |T.drift| with hB_def
          have hA0 : 0 ≤ A := by
            rw [hA_def]
            exact add_nonneg (NNReal.coe_nonneg _) ENNReal.toReal_nonneg
          have hB0 : 0 ≤ B := abs_nonneg _
          have hApos : 0 < A := by
            rw [hA_def]
            have hν : 0 ≤ (T.jumps (Ici (1 : ℝ≥0))).toReal := ENNReal.toReal_nonneg
            linarith [hkillpos, hν]
          have hAB1 : 0 < A + B * 1 := by
            have hle : 0 ≤ B * 1 := mul_nonneg hB0 (by norm_num)
            linarith [hApos, hle]
          have hAB1ne : A + B * 1 ≠ 0 := hAB1.ne'
          set c1 : ℝ := 1 / (A + B * 1) with hc1_def
          have hc1pos : 0 < c1 := by
            rw [hc1_def]
            exact div_pos one_pos hAB1
          have hpt : ∀ q : ℝ, 1 ≤ q →
              (Mechanism.psi T (Real.toNNReal q))⁻¹ ≤
                -(1 / ((A + B * 1) * q)) := by
            intro q hq
            have hq0 : 0 ≤ q := le_trans (by norm_num) hq
            have hfq : Mechanism.psi T (Real.toNNReal q) < 0 :=
              hneg0 q (lt_of_lt_of_le one_pos hq)
            have hlb := hB2.2.2.2.2 q hq0
            have habs : |Mechanism.psi T (Real.toNNReal q)| ≤ A + B * q := by
              rw [abs_of_neg hfq, hA_def, hB_def]
              linarith [hlb]
            have hqpos : 0 < q := lt_of_lt_of_le one_pos hq
            have hle2 : A + B * q ≤ (A + B * 1) * (q / 1) := by
              have h1 : A ≤ A * (q / 1) := by
                have hqq : (1 : ℝ) ≤ q / 1 := by
                  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1)]; linarith [hq]
                calc A = A * 1 := (mul_one _).symm
                  _ ≤ A * (q / 1) := mul_le_mul_of_nonneg_left hqq hA0
              have h2 : B * q = B * 1 * (q / 1) := by
                rw [mul_assoc, mul_div_cancel₀ _ (by norm_num : (1 : ℝ) ≠ 0)]
              rw [h2, add_mul]
              exact add_le_add h1 le_rfl
            have h3 : 1 / ((A + B * 1) * q)
                ≤ |Mechanism.psi T (Real.toNNReal q)|⁻¹ := by
              have e : 1 / ((A + B * 1) * q)
                  = 1 / ((A + B * 1) * (q / 1)) := by
                rw [mul_div_assoc', one_div_div]
              rw [e, inv_eq_one_div]
              exact one_div_le_one_div_of_le (abs_pos.mpr (ne_of_lt hfq))
                (le_trans habs hle2)
            have h4 : (Mechanism.psi T (Real.toNNReal q))⁻¹
                = -|Mechanism.psi T (Real.toNNReal q)|⁻¹ := by
              rw [abs_of_neg hfq, inv_neg, neg_neg]
            rw [h4]
            exact neg_le_neg h3
          have hlogint : ∀ Q : ℝ, 1 ≤ Q →
              (∫ q in 1..Q, 1 / ((A + B * 1) * q))
                = c1 * (Real.log Q - Real.log 1) := by
            intro Q hQ
            have hQpos : 0 < Q := lt_of_lt_of_le one_pos hQ
            have hlog : (∫ q in 1..Q, (q : ℝ)⁻¹) = Real.log Q - Real.log 1 := by
              have h0 : (0 : ℝ) ∉ Set.uIcc 1 Q := by
                rw [Set.uIcc_of_le hQ]
                intro h
                rw [Set.mem_Icc] at h
                linarith [h.1]
              simp only [← one_div, integral_one_div h0,
                Real.log_div (ne_of_gt hQpos) (by norm_num : (1 : ℝ) ≠ 0)]
            calc (∫ q in 1..Q, 1 / ((A + B * 1) * q))
                = (1 / (A + B * 1)) * ∫ q in 1..Q, (q : ℝ)⁻¹ := by
                  rw [← intervalIntegral.integral_const_mul]
                  apply intervalIntegral.integral_congr
                  intro q hq
                  have hqpos : (0 : ℝ) < q := by
                    rw [Set.mem_uIcc] at hq
                    rcases hq with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith [h1, hQ]
                  show 1 / ((A + B * 1) * q) = 1 / (A + B * 1) * q⁻¹
                  rw [one_div, one_div, mul_inv]
              _ = c1 * (Real.log Q - Real.log 1) := by
                  rw [hlog, hc1_def]
          have hInt01 : IntervalIntegrable
              (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume 0 1 :=
            hInt0 1 (by norm_num) (fun q hq => hneIoi q
              (lt_of_lt_of_le (half_pos hδpos) hq.1))
          set Q : ℝ := 1 * Real.exp ((|(∫ q in 0..1,
            (Mechanism.psi T (Real.toNNReal q))⁻¹)| + |K| + 1) / c1) with hQ_def
          have hexp : 0 < Real.exp ((|(∫ q in 0..1,
              (Mechanism.psi T (Real.toNNReal q))⁻¹)| + |K| + 1) / c1) :=
            Real.exp_pos _
          have hQ1lt : 1 < Q := by
            have harg : (0 : ℝ) < (|(∫ q in 0..1,
                (Mechanism.psi T (Real.toNNReal q))⁻¹)| + |K| + 1) / c1 :=
              div_pos (by positivity) hc1pos
            have hexp1 : (1 : ℝ) < Real.exp ((|(∫ q in 0..1,
                (Mechanism.psi T (Real.toNNReal q))⁻¹)| + |K| + 1) / c1) :=
              Real.one_lt_exp_iff.mpr harg
            rw [hQ_def]
            calc (1 : ℝ) = 1 * 1 := (mul_one _).symm
              _ < 1 * Real.exp _ := mul_lt_mul_of_pos_left hexp1 one_pos
          have hQgt : 0 < Q := lt_of_lt_of_le one_pos hQ1lt.le
          have hQge : 1 ≤ Q := hQ1lt.le
          have hIntQ : IntervalIntegrable
              (fun q => (Mechanism.psi T (Real.toNNReal q))⁻¹) volume 1 Q := by
            have hB3a := hB3.1 1 Q one_pos hQge (fun q hq =>
              hneIoi q (lt_of_lt_of_le one_pos hq.1))
            apply ContinuousOn.intervalIntegrable
            rw [Set.uIcc_of_le hQge]
            exact hB3a.1
          have hΦQ : Φ₀ Q = (∫ q in 0..1,
              (Mechanism.psi T (Real.toNNReal q))⁻¹)
              + ∫ q in 1..Q, (Mechanism.psi T (Real.toNNReal q))⁻¹ := by
            simp only [hΦ_def]
            exact (intervalIntegral.integral_add_adjacent_intervals hInt01 hIntQ).symm
          have hbound : (∫ q in 1..Q, (Mechanism.psi T (Real.toNNReal q))⁻¹)
              ≤ -(c1 * (Real.log Q - Real.log 1)) := by
            have hmono : (∫ q in 1..Q, (Mechanism.psi T (Real.toNNReal q))⁻¹)
                ≤ ∫ q in 1..Q, -(1 / ((A + B * 1) * q)) := by
              refine intervalIntegral.integral_mono_on hQge hIntQ ?_ ?_
              · have hc : ContinuousOn (fun q : ℝ => 1 / ((A + B * 1) * q))
                    (Icc 1 Q) := by
                  apply ContinuousOn.div continuousOn_const
                  · exact continuousOn_const.mul continuousOn_id
                  · intro q hq
                    exact mul_ne_zero hAB1ne (ne_of_gt (by linarith [hq.1]))
                have hneg : ContinuousOn (fun q : ℝ => -(1 / ((A + B * 1) * q)))
                    (Icc 1 Q) := hc.neg
                apply ContinuousOn.intervalIntegrable
                rw [Set.uIcc_of_le hQge]
                exact hneg
              · intro q hq
                exact hpt q (by linarith [hq.1])
            have hnegint : (∫ q in 1..Q, -(1 / ((A + B * 1) * q)))
                = -(c1 * (Real.log Q - Real.log 1)) := by
              rw [intervalIntegral.integral_neg, hlogint Q hQge]
            rw [hnegint] at hmono
            exact hmono
          have hlogQ : Real.log Q - Real.log 1
              = (|(∫ q in 0..1, (Mechanism.psi T (Real.toNNReal q))⁻¹)|
                + |K| + 1) / c1 := by
            rw [hQ_def, Real.log_mul (by norm_num : (1 : ℝ) ≠ 0) (ne_of_gt hexp),
              Real.log_exp, Real.log_one, zero_add, sub_zero]
          refine ⟨Q, hQgt, ?_⟩
          rw [hΦQ]
          rw [hlogQ] at hbound
          have hmul : c1 * ((|(∫ q in 0..1,
              (Mechanism.psi T (Real.toNNReal q))⁻¹)| + |K| + 1) / c1)
              = |(∫ q in 0..1, (Mechanism.psi T (Real.toNNReal q))⁻¹)|
                + |K| + 1 :=
            mul_div_cancel₀ _ hc1pos.ne'
          have hC0 : (∫ q in 0..1, (Mechanism.psi T (Real.toNNReal q))⁻¹)
              ≤ |(∫ q in 0..1, (Mechanism.psi T (Real.toNNReal q))⁻¹)| :=
            le_abs_self _
          have hK : -|K| ≤ K := neg_abs_le _
          linarith [hbound, hmul, hC0, hK]
        have hsurj : ∀ t : ℝ, 0 ≤ t → ∃ w ∈ Ici 0,
            (∫ q in 0..w, (Mechanism.psi T (Real.toNNReal q))⁻¹) = -t := by
          intro t ht
          by_cases ht0 : t = 0
          · refine ⟨0, Set.mem_Ici.mpr le_rfl, ?_⟩
            subst ht0; simp
          · obtain ⟨w1, hw1mem, hw1lt⟩ := hdivR_tail (-t)
            have hcontI : ContinuousOn Φ₀ (Icc 0 w1) := hΦcont w1 hw1mem
            have hmem : (-t) ∈ Icc (Φ₀ w1) (Φ₀ 0) :=
              ⟨hw1lt.le, by rw [hΦ0]; linarith⟩
            obtain ⟨w, hw, hΦw⟩ :=
              intermediate_value_Icc' hw1mem.le hcontI hmem
            exact ⟨w, hw.1,
              by simp only [hΦ_def] at hΦw; exact hΦw⟩
        obtain ⟨v, hv0, hvMem, hderiv⟩ := hEndT hneIoi hsurj
        exact ⟨v, by rw [hv0]; exact hθ0.symm, hvMem, hderiv⟩
    · -- θ > 0 with f(θ) ≠ 0: the interior maximal branch.
      have hθpos : 0 < (θ : ℝ) := lt_of_le_of_ne' θ.coe_nonneg hθ0
      exact hInt θ hθpos hfθ
