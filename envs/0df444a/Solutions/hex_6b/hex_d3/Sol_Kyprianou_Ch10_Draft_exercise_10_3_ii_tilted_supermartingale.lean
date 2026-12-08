-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_supermartingale
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T08:28:25.263647+00:00
-- url     : https://prove2.me/submissions/17923924-286d-41e5-af7b-cc79aa31ad39

/-
M3 — Ch10 closers, leaf (4) follow-up: Missing Lemma 3.
Target: `Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_supermartingale`
(6bd3210b, Open). `theorem solution` (no namespace) below.

Falsify-first: PASS (falsify_m3.py — Feller psi = u^2/2, rho = 0, exact
Laplace transform): E_y[g(Y_t)] <= g(y) for g(z) = z/(1+z), 36/36 grid
points, worst gap 7.5e-5 at (y=10, t=0.01); t = 0 sanity exact;
tangent-line inequality 0 failures; slack identity exact to 1e-41.
Part (ii) falsify re-run PASS (same numbers as falsify_partii.py).

Proof architecture (supermartingale route; no strong Markov needed):
  Step 1 (monotone class from L1): for every measurable `psi`,
    ∫⁻_{ω∈A} psi(Y_{s+t} ω) ∂C.tilted
      = ∫⁻_{ω∈A} (∫⁻_m psi(m) ∂QTmeas(Y_s ω)) ∂C.tilted,
    by `Measurable.ennreal_induction` from L1's set form
    (05d8cf47, Proved) + the kernel measurability donor
    `actual_population_transition_kernel` (Proved).
  Step 2 (pointwise kernel inequality): QT_t f(y) <= f(y) for
    f(m) = 1/(1+m.toReal), by the tangent-line inequality for the
    concave g(z) = z/(1+z) + the critical first moment E_y[Y_t] = y
    (donor `actual_population_first_moment`, Proved, at rho = 0).
    The ofReal step is safe because the tangent line's right-hand side
    is >= y^2/(1+y)^2 >= 0 for z >= 0, so `ofReal_integral_eq_lintegral_ofReal`
    applies.
  Step 3: Step 1 + Step 2 + `setLIntegral_mono`.

Failed routes carried (do not retry): F16–F18 (skeleton / stopping-time /
Borel–Cantelli — the VERDICT.md skeleton does not close from L1+L2 alone);
F19 (M3 publish attempt 1, unclosed paren — fixed at publish).
Local check: R1 attempted (see RUN_LOG.md); server rounds are the
effective check per precedent (box starves under Gate B).
-/

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_2b.hex_e8.Def_Kyprianou_Ch10_TiltedTransitionKernel
import Theorems.hex_05.hex_d8.Thm_Kyprianou_Ch10_Draft_exercise_10_3_ii_tilted_markov_repaired
import Theorems.hex_8e.hex_83.Thm_Kyprianou_Ch10_Grey_actual_population_first_moment
import Theorems.hex_53.hex_fd.Thm_Kyprianou_Ch10_Grey_actual_population_transition_kernel

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The escape test function, as a real-valued `ℝ≥0∞` quantity. -/
private noncomputable def escapeFun (m : Mass) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (1 + m.toReal))

private theorem escapeFun_measurable : Measurable escapeFun := by
  unfold escapeFun
  exact ENNReal.measurable_ofReal.comp
    ((measurable_const).div
      ((measurable_const).add ENNReal.measurable_toReal))

/-- The extended transition kernel is finite (hence s-finite), from the
Proved donor `actual_population_transition_kernel`. (Copied from L1's
proof, lemma1/solution.lean.) -/
private theorem extendedTransition_finiteKernel {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (t : Time) :
    ProbabilityTheory.IsFiniteKernel
      (⟨extendedTransition Y t,
        Kyprianou.Ch10.Grey.actual_population_transition_kernel Y hB t⟩
        : ProbabilityTheory.Kernel Mass Mass) := by
  refine ⟨1, ENNReal.one_lt_top, fun y => ?_⟩
  by_cases hy : y = ⊤
  · subst hy
    show (extendedTransition Y t (⊤ : Mass)) Set.univ ≤ 1
    rw [Kyprianou.Ch10.extendedTransition_top]
    simp
  · show (extendedTransition Y t y) Set.univ ≤ 1
    have h2 : extendedTransition Y t y = transition Y t y.toNNReal := by
      show (if y = ⊤ then Measure.dirac (⊤ : Mass) else transition Y t y.toNNReal) = _
      rw [if_neg hy]
    rw [h2]
    show ((Y.law y.toNNReal).map (Y.process t)) Set.univ ≤ 1
    haveI := Y.probability y.toNNReal
    haveI hprob : IsProbabilityMeasure ((Y.law y.toNNReal).map (Y.process t)) :=
      MeasureTheory.Measure.isProbabilityMeasure_map
        (Y.measurable_coordinate t).aemeasurable
    exact le_of_eq measure_univ

/-- The size-biased kernel is measurable in its starting mass.
(Copied from L1's proof.) -/
private theorem tiltedTransition_measurable {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (t : Time) (B : Set Mass)
    (hBset : MeasurableSet B) :
    Measurable (fun y : Mass => Kyprianou.Ch10.tiltedTransition Y t y B) := by
  have hFin := extendedTransition_finiteKernel Y hB t
  have hraw : Measurable (fun y : Mass =>
      ∫⁻ m in B, ENNReal.ofReal (m.toReal / y.toReal) ∂ extendedTransition Y t y) := by
    haveI := hFin
    have hf : Measurable (Function.uncurry fun y m : Mass =>
        ENNReal.ofReal (m.toReal / y.toReal)) := by
      have h1 : Measurable (fun p : Mass × Mass => (p.2.toReal / p.1.toReal : ℝ)) :=
        (ENNReal.measurable_toReal.comp measurable_snd).div
          (ENNReal.measurable_toReal.comp measurable_fst)
      exact ENNReal.measurable_ofReal.comp h1
    exact Measurable.setLIntegral_kernel_prod_right (κ :=
      (⟨extendedTransition Y t,
        Kyprianou.Ch10.Grey.actual_population_transition_kernel Y hB t⟩
        : ProbabilityTheory.Kernel Mass Mass)) hf hBset
  show Measurable (fun y : Mass =>
    if y = 0 then (Measure.dirac (0 : Mass)) B
    else if y = ⊤ then (Measure.dirac (⊤ : Mass)) B
    else ∫⁻ m in B, ENNReal.ofReal (m.toReal / y.toReal) ∂ extendedTransition Y t y)
  exact Measurable.ite (measurableSet_singleton (0 : Mass)) measurable_const
    (Measurable.ite (measurableSet_singleton (⊤ : Mass)) measurable_const hraw)

/-- The size-biased kernel as a genuine `Measure`, for the monotone-class
step. At `0` / `⊤` it is absorbing (dirac); at finite nonzero `y` it is
the original transition law weighted by `m / y`. -/
private noncomputable def qtMeas {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (t : Time) (y : Mass) : Measure Mass :=
  if y = 0 then Measure.dirac (0 : Mass)
  else if y = ⊤ then Measure.dirac (⊤ : Mass)
  else (extendedTransition Y t y).withDensity (fun m => ENNReal.ofReal (m.toReal / y.toReal))

private theorem qtMeas_apply {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (t : Time) (y : Mass) (B : Set Mass) (hBset : MeasurableSet B) :
    qtMeas Y t y B = Kyprianou.Ch10.tiltedTransition Y t y B := by
  by_cases h0 : y = 0
  · subst h0
    simp [qtMeas, Kyprianou.Ch10.tiltedTransition]
  · by_cases hT : y = ⊤
    · subst hT
      simp [qtMeas, Kyprianou.Ch10.tiltedTransition]
    · unfold qtMeas
      rw [if_neg h0, if_neg hT, MeasureTheory.withDensity_apply _ hBset]
      unfold Kyprianou.Ch10.tiltedTransition
      rw [if_neg h0, if_neg hT]

/-- Tangent-line inequality for the concave `g(z) = z / (1 + z)`: the graph
lies below its tangent at `y`. Slack is exactly `(z - y)^2 / ((1+y)^2 (1+z))`.
(Falsify: falsify_m3.py — 0 failures on the grid; slack identity exact to 1e-41.) -/
private theorem tangent_le {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    z / (1 + z) ≤ y / (1 + y) + (z - y) / (1 + y) ^ 2 := by
  have h1 : (0:ℝ) < 1 + y := by linarith
  have h2 : (0:ℝ) < 1 + z := by linarith
  have h1' : (1:ℝ) + y ≠ 0 := ne_of_gt h1
  have h2' : (1:ℝ) + z ≠ 0 := ne_of_gt h2
  have hkey : y / (1 + y) + (z - y) / (1 + y) ^ 2 - z / (1 + z)
      = (z - y) ^ 2 / ((1 + y) ^ 2 * (1 + z)) := by
    field_simp
    ring
  have hnonneg : (0:ℝ) ≤ (z - y) ^ 2 / ((1 + y) ^ 2 * (1 + z)) := by
    positivity
  linarith [hkey, hnonneg]

/-- The qtMeas-integral is measurable in the starting mass, for every
measurable test function. Boundary cases are handled by dirac, so the
hard part is the finite case (withDensity form + kernel measurability). -/
private theorem qtMeas_lintegral_measurable {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (t : Time)
    (φ : Mass → ℝ≥0∞) (hφ : Measurable φ) :
    Measurable (fun y : Mass => ∫⁻ m, φ m ∂ qtMeas Y t y) := by
  have hFin := extendedTransition_finiteKernel Y hB t
  have hfdens : ∀ y : Mass, Measurable (fun m : Mass => ENNReal.ofReal (m.toReal / y.toReal)) :=
    fun y => ENNReal.measurable_ofReal.comp (ENNReal.measurable_toReal.div_const _)
  have hmain : Measurable (fun y : Mass =>
      ∫⁻ m, φ m ∂ (extendedTransition Y t y).withDensity
        (fun m => ENNReal.ofReal (m.toReal / y.toReal))) := by
    haveI := hFin
    have hf : Measurable (Function.uncurry fun y m : Mass =>
        (ENNReal.ofReal (m.toReal / y.toReal)) * φ m) := by
      have h1 : Measurable (fun p : Mass × Mass => (p.2.toReal / p.1.toReal : ℝ)) :=
        (ENNReal.measurable_toReal.comp measurable_snd).div
          (ENNReal.measurable_toReal.comp measurable_fst)
      exact (ENNReal.measurable_ofReal.comp h1).mul (hφ.comp measurable_snd)
    have h2 : Measurable (fun y : Mass =>
        ∫⁻ m, (ENNReal.ofReal (m.toReal / y.toReal)) * φ m
          ∂ extendedTransition Y t y) :=
      Measurable.lintegral_kernel_prod_right (κ :=
        (⟨extendedTransition Y t,
          Kyprianou.Ch10.Grey.actual_population_transition_kernel Y hB t⟩
          : ProbabilityTheory.Kernel Mass Mass)) hf
    have hEq : (fun y : Mass => ∫⁻ m, φ m ∂ (extendedTransition Y t y).withDensity (fun m => ENNReal.ofReal (m.toReal / y.toReal)))
        = (fun y : Mass => ∫⁻ m, (ENNReal.ofReal (m.toReal / y.toReal)) * φ m ∂ extendedTransition Y t y) := by
      funext y
      rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ (hfdens y) hφ]
      rfl
    rw [hEq]
    exact h2
  have hfun_eq : (fun y : Mass => ∫⁻ m, φ m ∂ qtMeas Y t y)
      = fun y : Mass => if y = 0 then ∫⁻ m, φ m ∂ Measure.dirac (0 : Mass)
          else if y = ⊤ then ∫⁻ m, φ m ∂ Measure.dirac (⊤ : Mass)
          else ∫⁻ m, φ m ∂ (extendedTransition Y t y).withDensity
            (fun m => ENNReal.ofReal (m.toReal / y.toReal)) := by
    funext y
    by_cases h0 : y = 0
    · subst h0
      simp [qtMeas]
    · by_cases hT : y = ⊤
      · subst hT
        simp [qtMeas]
      · rw [if_neg h0, if_neg hT]
        unfold qtMeas
        rw [if_neg h0, if_neg hT]
  rw [hfun_eq]
  exact Measurable.ite (measurableSet_singleton (0 : Mass)) measurable_const
    (Measurable.ite (measurableSet_singleton (⊤ : Mass)) measurable_const hmain)


/-- M3 (Missing Lemma 3): the escape function is a supermartingale density
under the tilted law, in integrated form. `theorem solution`, no namespace.
Binder structure mirrors the published statement verbatim (L1's header
pattern); `rho = 0` is the implication before `x`, as published. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hCad : HasCadlagPaths Y)
    (hCons : ConservativePopulation Y) (hT : HasIdentifiedMechanism Y T)
    (hSlope : HasRightSlope (Mechanism.psi T) (rho : EReal)) (hrho : 0 ≤ rho)
    (hk : T.killing = 0)
    (hDeriv : Tendsto
      (fun θ : Time =>
        deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
      atTop atTop)
    (hTail : ∃ a : Time, 0 < a ∧
      (∫⁻ s in Set.Ici (a : ℝ),
        (if 0 < Mechanism.psi T (Real.toNNReal s) then
          ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
         else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤)
    (hρ0 : rho = 0) (x : Time) (hx : 0 < x)
    (C : Conditioning.CandidateLaw Ω)
    (hCnd : Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y rho x C) :
    ∀ (s t : Time) (A : Set Ω), MeasurableSet[naturalPast Y s] A →
      (∫⁻ ω in A, ENNReal.ofReal (1 / (1 + (Y.process (s + t) ω).toReal)) ∂ C.tilted) ≤
      (∫⁻ ω in A, ENNReal.ofReal (1 / (1 + (Y.process s ω).toReal)) ∂ C.tilted) := by
  intro s t A hA
  -- The path map is measurable; hence naturalPast sets are ambient-measurable.
  -- (Copied from L1's proof, lemma1/solution.lean.)
  have hπmeas : ∀ u : Time,
      Measurable (fun ω : Ω => fun v : {v : Time // v ≤ u} => Y.process v.1 ω) :=
    fun u => measurable_pi_lambda _ (fun v => Y.measurable_coordinate v.1)
  have hAmb : ∀ {u : Time} {E : Set Ω}, MeasurableSet[naturalPast Y u] E → MeasurableSet E := by
    intro u E hE
    unfold naturalPast at hE
    obtain ⟨E', hE', hEq⟩ := MeasurableSpace.measurableSet_comap.mp hE
    rw [← hEq]
    exact (hπmeas u) hE'
  have hAamb : MeasurableSet A := hAmb hA
  -- L1 (05d8cf47, Proved) at this (s, t, A).
  have hL1 : ∀ B : Set Mass, MeasurableSet B →
      C.tilted (A ∩ {ω | Y.process (s + t) ω ∈ B}) =
        ∫⁻ ω in A, Kyprianou.Ch10.tiltedTransition Y t (Y.process s ω) B ∂ C.tilted :=
    fun B hBset => Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_markov_repaired
      Y T rho hB hM hCad hCons hT hSlope hrho hk hDeriv hTail hρ0 x hx C hCnd s t A hA B hBset
  -- Step 1: the kernel/monotone-class form of L1, for a general test function.
  have hStep1 : ∀ ψ : Mass → ℝ≥0∞, Measurable ψ →
      (∫⁻ ω in A, ψ (Y.process (s + t) ω) ∂ C.tilted)
        = ∫⁻ ω in A, (∫⁻ m, ψ m ∂ qtMeas Y t (Y.process s ω)) ∂ C.tilted := by
    intro ψ hψ
    refine Measurable.ennreal_induction ?_ ?_ ?_ hψ
    · -- indicator case: from L1 + const_mul
      intro c B hBset
      have hpre : MeasurableSet (Y.process (s + t) ⁻¹' B) :=
        (Y.measurable_coordinate (s + t)) hBset
      have hK : ∀ ω : Ω, (∫⁻ m, (Set.indicator B fun _ => c) m
            ∂ qtMeas Y t (Y.process s ω))
          = c * Kyprianou.Ch10.tiltedTransition Y t (Y.process s ω) B := by
        intro ω
        calc (∫⁻ m, (Set.indicator B fun _ => c) m ∂ qtMeas Y t (Y.process s ω))
            = ∫⁻ m in B, c ∂ qtMeas Y t (Y.process s ω) :=
              MeasureTheory.lintegral_indicator hBset _
          _ = c * qtMeas Y t (Y.process s ω) B := MeasureTheory.setLIntegral_const B c
          _ = c * Kyprianou.Ch10.tiltedTransition Y t (Y.process s ω) B := by
              rw [qtMeas_apply Y t (Y.process s ω) B hBset]
      calc (∫⁻ ω in A, (Set.indicator B fun _ => c) (Y.process (s + t) ω) ∂ C.tilted)
          = ∫⁻ ω in (Y.process (s + t) ⁻¹' B) ∩ A, c ∂ C.tilted := by
            rw [show (fun ω : Ω => (Set.indicator B fun _ => c) (Y.process (s + t) ω))
                = fun ω : Ω => Set.indicator (Y.process (s + t) ⁻¹' B) (fun _ => c) ω from rfl,
              MeasureTheory.setLIntegral_indicator hpre]
        _ = c * C.tilted ((Y.process (s + t) ⁻¹' B) ∩ A) :=
            MeasureTheory.setLIntegral_const _ c
        _ = c * C.tilted (A ∩ {ω | Y.process (s + t) ω ∈ B}) := by
            have hset : (Y.process (s + t) ⁻¹' B) ∩ A
                = A ∩ {ω | Y.process (s + t) ω ∈ B} :=
              Set.inter_comm _ _
            rw [hset]
        _ = c * (∫⁻ ω in A, Kyprianou.Ch10.tiltedTransition Y t (Y.process s ω) B
              ∂ C.tilted) := by
            rw [hL1 B hBset]
        _ = ∫⁻ ω in A, c * Kyprianou.Ch10.tiltedTransition Y t (Y.process s ω) B
              ∂ C.tilted :=
            (MeasureTheory.lintegral_const_mul c ((tiltedTransition_measurable Y hB t B hBset).comp (Y.measurable_coordinate s))).symm
        _ = ∫⁻ ω in A, (∫⁻ m, (Set.indicator B fun _ => c) m
              ∂ qtMeas Y t (Y.process s ω)) ∂ C.tilted := by
            apply MeasureTheory.setLIntegral_congr_fun hAamb
            intro ω _
            exact (hK ω).symm
    · -- add case
      intro f g _hf_disj hf hg ihf ihg
      have hCf : Measurable (fun ω : Ω => ∫⁻ m, f m ∂ qtMeas Y t (Y.process s ω)) :=
        (qtMeas_lintegral_measurable Y hB t f hf).comp (Y.measurable_coordinate s)
      have h1 : (fun ω : Ω => (f + g) (Y.process (s + t) ω))
          = fun ω : Ω => f (Y.process (s + t) ω) + g (Y.process (s + t) ω) := rfl
      have hsplitL : (∫⁻ ω in A, f (Y.process (s + t) ω) + g (Y.process (s + t) ω) ∂ C.tilted)
          = (∫⁻ ω in A, f (Y.process (s + t) ω) ∂ C.tilted)
            + (∫⁻ ω in A, g (Y.process (s + t) ω) ∂ C.tilted) :=
        MeasureTheory.lintegral_add_left (hf.comp (Y.measurable_coordinate (s + t))) _
      have h2 : (fun ω : Ω => (∫⁻ m, (f + g) m ∂ qtMeas Y t (Y.process s ω)))
          = fun ω : Ω => (∫⁻ m, f m ∂ qtMeas Y t (Y.process s ω))
            + (∫⁻ m, g m ∂ qtMeas Y t (Y.process s ω)) := by
        funext ω
        exact MeasureTheory.lintegral_add_left hf g
      have hsplitR : (∫⁻ ω in A, (∫⁻ m, f m ∂ qtMeas Y t (Y.process s ω))
            + (∫⁻ m, g m ∂ qtMeas Y t (Y.process s ω)) ∂ C.tilted)
          = (∫⁻ ω in A, (∫⁻ m, f m ∂ qtMeas Y t (Y.process s ω)) ∂ C.tilted)
            + (∫⁻ ω in A, (∫⁻ m, g m ∂ qtMeas Y t (Y.process s ω)) ∂ C.tilted) :=
        MeasureTheory.lintegral_add_left hCf _
      rw [h1, hsplitL, h2, hsplitR, ihf, ihg]
    · -- iSup case
      intro f hfm hfmono ihf
      have h1 : (fun ω : Ω => (fun x => ⨆ n, f n x) (Y.process (s + t) ω))
          = fun ω : Ω => ⨆ n, f n (Y.process (s + t) ω) := rfl
      have hfmC : ∀ n : ℕ, Measurable (fun ω : Ω => f n (Y.process (s + t) ω)) :=
        fun n => (hfm n).comp (Y.measurable_coordinate (s + t))
      rw [h1, MeasureTheory.lintegral_iSup hfmC
        (fun m n hmn ω => hfmono hmn _)]
      have h2 : (fun ω : Ω => (∫⁻ m, (fun x => ⨆ n, f n x) m ∂ qtMeas Y t (Y.process s ω)))
          = fun ω : Ω => ⨆ n, (∫⁻ m, f n m ∂ qtMeas Y t (Y.process s ω)) := by
        funext ω
        exact MeasureTheory.lintegral_iSup hfm hfmono
      have hfmQ : ∀ n : ℕ, Measurable (fun ω : Ω => ∫⁻ m, f n m ∂ qtMeas Y t (Y.process s ω)) :=
        fun n => (qtMeas_lintegral_measurable Y hB t (f n) (hfm n)).comp (Y.measurable_coordinate s)
      rw [h2, MeasureTheory.lintegral_iSup hfmQ
        (fun m n hmn ω => MeasureTheory.lintegral_mono (hfmono hmn))]
      exact iSup_congr ihf
  -- Step 2: the pointwise kernel inequality.
  have hStep2 : ∀ y : Mass, (∫⁻ m, escapeFun m ∂ qtMeas Y t y) ≤ escapeFun y := by
    intro y
    by_cases h0 : y = 0
    · subst h0
      have hqt : qtMeas Y t (0 : Mass) = Measure.dirac (0 : Mass) := by simp [qtMeas]
      rw [hqt, MeasureTheory.lintegral_dirac]
    · by_cases hTy : y = ⊤
      · subst hTy
        have hqt : qtMeas Y t (⊤ : Mass) = Measure.dirac (⊤ : Mass) := by simp [qtMeas]
        rw [hqt, MeasureTheory.lintegral_dirac]
      · have hyR : (0:ℝ) < y.toReal := ENNReal.toReal_pos h0 hTy
        have hyRne : y.toReal ≠ 0 := ne_of_gt hyR
        have h1m : (1:ℝ) + y.toReal ≠ 0 := ne_of_gt (by positivity : (0:ℝ) < 1 + y.toReal)
        have hyNN : (0 : Time) < y.toNNReal := by
          rw [← NNReal.coe_pos]
          have hcoe : ((y.toNNReal : Time) : ℝ) = y.toReal := ENNReal.coe_toNNReal_eq_toReal y
          rw [hcoe]
          exact hyR
        have hFM := Kyprianou.Ch10.Grey.actual_population_first_moment
          Y T hT hk rho hSlope hrho y.toNNReal t hyNN
        have hIntZ : Integrable (fun w => (Y.process t w).toReal) (Y.law y.toNNReal) := hFM.1
        have hmean0 : (∫ w, (Y.process t w).toReal ∂ Y.law y.toNNReal) = y.toReal := by
          rw [hFM.2, hρ0]
          have hcoe : ((y.toNNReal : Time) : ℝ) = y.toReal := ENNReal.coe_toNNReal_eq_toReal y
          rw [hcoe]
          simp
        -- withDensity form of the kernel integral
        have hfdens : Measurable (fun m : Mass => ENNReal.ofReal (m.toReal / y.toReal)) :=
          ENNReal.measurable_ofReal.comp (ENNReal.measurable_toReal.div_const _)
        have hwith : (∫⁻ m, escapeFun m ∂ qtMeas Y t y)
            = ∫⁻ m, (ENNReal.ofReal (m.toReal / y.toReal) * escapeFun m)
                ∂ extendedTransition Y t y := by
          unfold qtMeas
          rw [if_neg h0, if_neg hTy,
            MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ hfdens escapeFun_measurable]
          rfl
        -- product identity: ofReal(m/y) * escapeFun m = ofReal (g(m)/y)
        have hprod : ∀ m : Mass, ENNReal.ofReal (m.toReal / y.toReal) * escapeFun m
            = ENNReal.ofReal ((m.toReal / (1 + m.toReal)) / y.toReal) := by
          intro m
          show ENNReal.ofReal (m.toReal / y.toReal) *
              ENNReal.ofReal (1 / (1 + m.toReal))
            = ENNReal.ofReal ((m.toReal / (1 + m.toReal)) / y.toReal)
          rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ m.toReal / y.toReal)]
          congr 1
          rw [div_mul_div_comm, mul_one, div_div, mul_comm y.toReal (1 + m.toReal)]
        -- map to the original law
        have hmeasf : Measurable (fun m : Mass =>
            ENNReal.ofReal ((m.toReal / (1 + m.toReal)) / y.toReal)) :=
          ENNReal.measurable_ofReal.comp
            ((ENNReal.measurable_toReal.div ((measurable_const).add ENNReal.measurable_toReal)).div_const _)
        have hmaplaw : (∫⁻ m, ENNReal.ofReal ((m.toReal / (1 + m.toReal)) / y.toReal)
              ∂ (extendedTransition Y t y))
            = ∫⁻ ω, ENNReal.ofReal (((Y.process t ω).toReal / (1 + (Y.process t ω).toReal)) / y.toReal)
                ∂ Y.law y.toNNReal := by
          have hext : extendedTransition Y t y = (Y.law y.toNNReal).map (Y.process t) := by
            show (if y = ⊤ then Measure.dirac (⊤ : Mass) else transition Y t y.toNNReal) = _
            rw [if_neg hTy]
            rfl
          rw [hext, MeasureTheory.lintegral_map hmeasf (Y.measurable_coordinate t)]
        -- the Bochner computation of the tangent-line integral
        have hBoch : (∫⁻ ω, ENNReal.ofReal (((y.toReal / (1 + y.toReal)) + ((Y.process t ω).toReal - y.toReal) / (1 + y.toReal)^2) / y.toReal) ∂ Y.law y.toNNReal)
            = ENNReal.ofReal ((y.toReal / (1 + y.toReal)) / y.toReal) := by
          have hAB : ∀ ω : Ω, ENNReal.ofReal (((y.toReal / (1 + y.toReal)) + ((Y.process t ω).toReal - y.toReal) / (1 + y.toReal)^2) / y.toReal)
              = ENNReal.ofReal ((1 / (1 + y.toReal) - 1 / (1 + y.toReal)^2) + (1 / (y.toReal * (1 + y.toReal)^2)) * (Y.process t ω).toReal) := by
            intro ω
            congr 1
            field_simp
            ring
          haveI := Y.probability y.toNNReal
          rw [MeasureTheory.lintegral_congr hAB]
          have hInt : Integrable (fun ω : Ω => (1 / (1 + y.toReal) - 1 / (1 + y.toReal)^2) + (1 / (y.toReal * (1 + y.toReal)^2)) * (Y.process t ω).toReal) (Y.law y.toNNReal) :=
            (integrable_const _).add (hIntZ.const_mul _)
          have hnn : (fun _ : Ω => (0:ℝ)) ≤ᵐ[Y.law y.toNNReal] (fun ω : Ω => (1 / (1 + y.toReal) - 1 / (1 + y.toReal)^2) + (1 / (y.toReal * (1 + y.toReal)^2)) * (Y.process t ω).toReal) :=
            Filter.Eventually.of_forall (fun ω => by
              show (0:ℝ) ≤ (1 / (1 + y.toReal) - 1 / (1 + y.toReal)^2) + (1 / (y.toReal * (1 + y.toReal)^2)) * (Y.process t ω).toReal
              have hA : (1:ℝ) / (1 + y.toReal) - 1 / (1 + y.toReal)^2
                  = y.toReal / (1 + y.toReal)^2 := by
                field_simp
                ring
              rw [hA]
              positivity)
          rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt hnn]
          have hI : (∫ ω, ((1 / (1 + y.toReal) - 1 / (1 + y.toReal)^2) + (1 / (y.toReal * (1 + y.toReal)^2)) * (Y.process t ω).toReal) ∂ Y.law y.toNNReal)
              = (y.toReal / (1 + y.toReal)) / y.toReal := by
            haveI := Y.probability y.toNNReal
            have hμ1 : (Y.law y.toNNReal).real Set.univ = 1 := by
              rw [Measure.real_def, measure_univ]
              exact ENNReal.toReal_one
            have hsplit : (∫ ω, ((1 / (1 + y.toReal) - 1 / (1 + y.toReal)^2) + (1 / (y.toReal * (1 + y.toReal)^2)) * (Y.process t ω).toReal) ∂ Y.law y.toNNReal)
                = (∫ ω, (1 / (1 + y.toReal) - 1 / (1 + y.toReal)^2) ∂ Y.law y.toNNReal)
                  + (∫ ω, (1 / (y.toReal * (1 + y.toReal)^2)) * (Y.process t ω).toReal ∂ Y.law y.toNNReal) :=
              MeasureTheory.integral_add (integrable_const _) (hIntZ.const_mul _)
            rw [hsplit, MeasureTheory.integral_const, MeasureTheory.integral_const_mul, hmean0, hμ1, one_smul]
            field_simp
            ring
          rw [hI]
        calc (∫⁻ m, escapeFun m ∂ qtMeas Y t y)
            = ∫⁻ m, (ENNReal.ofReal (m.toReal / y.toReal) * escapeFun m)
                ∂ extendedTransition Y t y := hwith
          _ = ∫⁻ m, ENNReal.ofReal ((m.toReal / (1 + m.toReal)) / y.toReal)
                ∂ (extendedTransition Y t y) := MeasureTheory.lintegral_congr hprod
          _ = ∫⁻ ω, ENNReal.ofReal (((Y.process t ω).toReal / (1 + (Y.process t ω).toReal)) / y.toReal)
                ∂ Y.law y.toNNReal := hmaplaw
          _ ≤ ∫⁻ ω, ENNReal.ofReal (((y.toReal / (1 + y.toReal)) + ((Y.process t ω).toReal - y.toReal) / (1 + y.toReal)^2) / y.toReal)
                ∂ Y.law y.toNNReal := by
              apply MeasureTheory.lintegral_mono
              intro ω
              apply ENNReal.ofReal_le_ofReal
              rw [div_le_div_iff₀ hyR hyR]
              exact mul_le_mul_of_nonneg_right
                (tangent_le (le_of_lt hyR) ENNReal.toReal_nonneg) (le_of_lt hyR)
          _ = ENNReal.ofReal ((y.toReal / (1 + y.toReal)) / y.toReal) := hBoch
          _ = escapeFun y := by
              show ENNReal.ofReal ((y.toReal / (1 + y.toReal)) / y.toReal)
                = ENNReal.ofReal (1 / (1 + y.toReal))
              congr 1
              rw [div_div, mul_comm (1 + y.toReal) y.toReal, ← div_div, div_self hyRne]
  -- Step 3: assemble Step 1 (at the escape function) + Step 2 + monotonicity.
  calc (∫⁻ ω in A, ENNReal.ofReal (1 / (1 + (Y.process (s + t) ω).toReal)) ∂ C.tilted)
      = ∫⁻ ω in A, (∫⁻ m, escapeFun m ∂ qtMeas Y t (Y.process s ω)) ∂ C.tilted :=
        hStep1 escapeFun escapeFun_measurable
    _ ≤ ∫⁻ ω in A, escapeFun (Y.process s ω) ∂ C.tilted := by
        apply MeasureTheory.setLIntegral_mono
          (escapeFun_measurable.comp (Y.measurable_coordinate s))
        intro ω _
        exact hStep2 (Y.process s ω)
    _ = ∫⁻ ω in A, ENNReal.ofReal (1 / (1 + (Y.process s ω).toReal)) ∂ C.tilted := rfl
