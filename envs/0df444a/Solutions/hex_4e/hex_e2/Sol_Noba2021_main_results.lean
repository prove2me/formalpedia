-- Prove2me | solution 1 for Noba2021.main_results
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:09:00.243843+00:00
-- url     : https://prove2.me/submissions/b7806aac-f3c7-4ef7-a305-15d468cccdc6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_bb.hex_f0.Thm_Noba2021_finite_first_moment
import Theorems.hex_dd.hex_72.Thm_Noba2021_exit_continuity
import Theorems.hex_04.hex_de.Thm_Noba2021_generator_integrable
import Theorems.hex_7e.hex_34.Thm_Noba2021_generator_continuous
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_0b.hex_38.Thm_Noba2021_finite_extrema
import Theorems.hex_34.hex_48.Thm_Noba2021_lemma3_2
import Theorems.hex_cd.hex_84.Thm_Noba2021_lemma3_3
import Theorems.hex_28.hex_38.Thm_Noba2021_remark3_4
import Theorems.hex_5d.hex_23.Thm_Noba2021_candidate_properties
import Theorems.hex_df.hex_de.Thm_Noba2021_barrier_perturbation
import Theorems.hex_f6.hex_4e.Thm_Noba2021_lemma4_2
import Theorems.hex_b5.hex_62.Thm_Noba2021_lemma4_3
import Theorems.hex_f8.hex_36.Thm_Noba2021_lemma4_1
import Theorems.hex_da.hex_f0.Thm_Noba2021_reserve_perturbation
import Theorems.hex_02.hex_49.Thm_Noba2021_lemma5_3
import Theorems.hex_62.hex_c4.Thm_Noba2021_lemma5_4
import Theorems.hex_09.hex_05.Thm_Noba2021_lemma5_5
import Theorems.hex_28.hex_45.Thm_Noba2021_lemma5_6
import Theorems.hex_87.hex_e1.Thm_Noba2021_lemma5_7
import Theorems.hex_5a.hex_d0.Thm_Noba2021_lemma5_8
import Theorems.hex_10.hex_96.Thm_Noba2021_verification_finite
import Theorems.hex_fc.hex_43.Thm_Noba2021_proposition5_2
import Theorems.hex_f2.hex_e4.Thm_Noba2021_theorem5_1
import Theorems.hex_27.hex_a1.Thm_Noba2021_section6
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false


theorem solution :
(∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F),
    ((Integrable (M.X 1) P ↔ (∫⁻ z in {z : ℝ | 1 ≤ |z|}, ENNReal.ofReal |z| ∂M.ν) < ⊤) ∧
    (BV M ↔ ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t => M.X t ω) univ))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (a : ℝ) (ha : 0 < a),
    (Monotone (phiUp M q a) ∧ Antitone (phiDown M q a) ∧
    (∀ᵐ x ∂volume.restrict (Icc 0 a), ContinuousWithinAt (phiUp M q a) (Icc 0 a) x ∧ ContinuousWithinAt (phiDown M q a) (Icc 0 a) x) ∧
    (¬ BV M → ContinuousOn (phiUp M q a) (Icc 0 a) ∧ ContinuousOn (phiDown M q a) (Icc 0 a)))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (f d e : ℝ → ℝ) (h : Cline1 f d) (h2 : ¬ BV M → Cline2 f d e),
    (∀ x > 0, Integrable (jumpIntegrand f d x) M.ν)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (f d e : ℝ → ℝ) (h : Cline1 f d) (h2 : ¬ BV M → Cline2 f d e),
    ((BV M → ContinuousOn (fun x => ∫ z, f (x+z)-f x ∂M.ν) (Ioi 0)) ∧
    (¬ BV M → ContinuousOn (fun x => ∫ z, jumpIntegrand f d x z ∂M.ν) (Ioi 0)))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (a x : ℝ) (ha : Eligible M a),
    (IsBarrier M a x (barrier M a x) ∧
    ∀ π : Policy Ω, IsBarrier M a x π →
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, π.L t ω = (barrier M a x).L t ω ∧ π.R t ω = (barrier M a x).R t ω)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M),
    (∀ T : ℝ≥0, Integrable (fun ω => LevyExtrema.SBA.runSup (fun t => |M.X t ω|) T) P)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (a x : ℝ) (ha : 0 < a),
    (Admissible M q x (barrier M a x) ∧ dividendNPV P q (barrier M a x) < ⊤ ∧ injectionNPV P q (barrier M a x) < ⊤)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (x : ℝ) (hbv : BV M),
    (Admissible M q x (barrier M 0 x) ∧ dividendNPV P q (barrier M 0 x) < ⊤ ∧ injectionNPV P q (barrier M 0 x) < ⊤)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (q : ℝ) (hq : 0 < q) (a x : ℝ) (ha : Eligible M a),
    (((∫⁻ z in Iic (-1 : ℝ), ENNReal.ofReal (-z) ∂M.ν) = ⊤ → injectionNPV P q (barrier M a x) = ⊤) ∧
    ((∫⁻ z in Ici (1 : ℝ), ENNReal.ofReal z ∂M.ν) = ⊤ → dividendNPV P q (barrier M a x) = ⊤))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β),
    (let a := candidate M q β;
    let S := {b : ℝ | 0 < b ∧ β * nu M q b ≤ 1};
    S.Nonempty ∧ BddBelow S ∧ 0 ≤ a ∧ Eligible M a ∧
    (∀ b > 0, b < a → 1 < β * nu M q b) ∧
    (∀ b > a, β * nu M q b ≤ 1) ∧
    AntitoneOn (nu M q) (Ioi 0) ∧ Tendsto (nu M q) atTop (𝓝 0) ∧
    (¬ BV M → 0 < a ∧ β * nu M q a = 1))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (a b x : ℝ) (ha : Eligible M a) (hab : a < b),
    (let π := barrier M a x;
    let ρ := barrier M b x;
    ∀ᵐ ω ∂P,
      Monotone (fun t => π.L t ω - ρ.L t ω) ∧
      Monotone (fun t => π.R t ω - ρ.R t ω) ∧
      ∀ t : ℝ≥0, 0 ≤ reserve M x ρ t ω - reserve M x π t ω ∧
        reserve M x ρ t ω - reserve M x π t ω ≤ b-a)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (x a : ℝ) (ha : 0 < a),
    (let den := 1 - nu M q a * nuX M q 0 a;
    0 < den ∧
    Tendsto (fun ε : ℝ => (VL M q x (a+ε)-VL M q x a)/ε) (𝓝[>] 0) (𝓝 (-nuX M q x a / den)) ∧
    Tendsto (fun ε : ℝ => (VR M q x (a+ε)-VR M q x a)/ε) (𝓝[>] 0) (𝓝 (-nuX M q x a * nu M q a / den)))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (x : ℝ) (hbv : BV M),
    (Tendsto (VL M q x) (𝓝[>] 0) (𝓝 (VL M q x 0)) ∧
    Tendsto (VR M q x) (𝓝[>] 0) (𝓝 (VR M q x 0)))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β),
    (∀ x : ℝ, ∀ a : ℝ, Eligible M a → v M q β a x ≤ v M q β (candidate M q β) x)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (a x ε : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (he : 0 ≤ ε) (hxe : x+ε ≤ a),
    (let π := barrier M a x;
    let ρ := barrier M a (x+ε);
    ∀ᵐ ω ∂P,
      Monotone (fun t => ρ.L t ω - π.L t ω) ∧ Monotone (fun t => π.R t ω - ρ.R t ω) ∧
      ∀ t : ℝ≥0, ρ.L t ω - π.L t ω ∈ Icc 0 ε ∧ π.R t ω - ρ.R t ω ∈ Icc 0 ε ∧
        reserve M (x+ε) ρ t ω - reserve M x π t ω ∈ Icc 0 ε)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (β a : ℝ) (ha : 0 < a),
    (∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 a, x ≤ y →
      v M q β a y - v M q β a x =
        ∫ u in x..y, phiUp M q a u + β * phiDown M q a u)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (β a : ℝ) (ha : Eligible M a),
    (Continuous (v M q β a) ∧
    (∀ x ≥ a, v M q β a x = v M q β a a + x-a) ∧
    (∀ x ≤ 0, v M q β a x = v M q β a 0 + β*x))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β),
    (let a := candidate M q β;
    Slopes (v M q β a) β ∧ ConcaveOn ℝ (Ioi 0) (v M q β a) ∧
    (¬ BV M → HasDerivAt (v M q β a) 1 a))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β),
    (∃ d e : ℝ → ℝ, Cline1 (v M q β (candidate M q β)) d ∧
    (¬ BV M → Cline2 (v M q β (candidate M q β)) d e) ∧
    (∀ x > 0, 1 ≤ d x ∧ d x ≤ β) ∧
    (∀ x ≥ candidate M q β, d x = 1 ∧ e x = 0))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β),
    (let a := candidate M q β;
    let w := v M q β a;
    ∃ d e : ℝ → ℝ, Cline1 w d ∧ (¬ BV M → Cline2 w d e) ∧
      (∀ x > 0, 1 ≤ d x ∧ d x ≤ β) ∧
      (∀ x ≥ a, d x = 1 ∧ e x = 0) ∧
      (∀ x ∈ Ioo 0 a, Integrable (jumpIntegrand w d x) M.ν ∧ generator M w d e x - q*w x = 0))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β),
    (let a := candidate M q β;
    let w := v M q β a;
    ∃ d e : ℝ → ℝ, Cline1 w d ∧ (¬ BV M → Cline2 w d e) ∧
      (∀ x > 0, 1 ≤ d x ∧ d x ≤ β ∧ Integrable (jumpIntegrand w d x) M.ν) ∧
      (∀ x ≥ a, d x = 1 ∧ e x = 0) ∧
      (∀ x ∈ Ioo 0 a, generator M w d e x - q*w x = 0) ∧
      (∀ x > 0, a ≤ x → generator M w d e x - q*w x ≤ 0))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (β : ℝ) (hβ : 1 < β) (w d e : ℝ → ℝ) (h : Cline1 w d) (h2 : ¬ BV M → Cline2 w d e) (hs : Slopes w β) (hg : ∀ x > 0, Integrable (jumpIntegrand w d x) M.ν ∧ generator M w d e x - q*w x ≤ 0) (x : ℝ) (π : Policy Ω) (hp : Admissible M q x π) (T : ℝ≥0),
    (let L := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-q*t)) ∂(pathMeasure (fun s => π.L s ω)) ∂P;
    let R := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-q*t)) ∂(pathMeasure (fun s => π.R s ω)) ∂P;
    (L : EReal) - (β : EReal)*(R : EReal) + ((Real.exp (-q*(T : ℝ))*w 0 : ℝ) : EReal) ≤ (w x : EReal))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (β : ℝ) (hβ : 1 < β) (w d e : ℝ → ℝ) (h : Cline1 w d) (h2 : ¬ BV M → Cline2 w d e) (hs : Slopes w β) (hg : ∀ x > 0, Integrable (jumpIntegrand w d x) M.ν ∧ generator M w d e x - q*w x ≤ 0),
    (∀ x ≥ 0, optimalValue M q β x ≤ (w x : EReal))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β),
    (let a := candidate M q β;
    Eligible M a ∧ ∀ x : ℝ,
      Admissible M q x (barrier M a x) ∧
      value P q β (barrier M a x) = (v M q β a x : EReal) ∧
      optimalValue M q β x = value P q β (barrier M a x))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hbv : ¬ BV M) (hfinite : M.ν (Ioi 0) < ⊤ ∨ M.ν (Iio 0) < ⊤),
    (∀ a > 0, ContDiffOn ℝ 1 (phiUp M q a) (Ioo 0 a) ∧ ContDiffOn ℝ 1 (phiDown M q a) (Ioo 0 a) ∧ ExitRegular M q)) := by
  exact ⟨@Noba2021.finite_first_moment,
    @Noba2021.exit_continuity,
    @Noba2021.generator_integrable,
    @Noba2021.generator_continuous,
    @Noba2021.reflection_exists,
    @Noba2021.finite_extrema,
    @Noba2021.lemma3_2,
    @Noba2021.lemma3_3,
    @Noba2021.remark3_4,
    @Noba2021.candidate_properties,
    @Noba2021.barrier_perturbation,
    @Noba2021.lemma4_2,
    @Noba2021.lemma4_3,
    @Noba2021.lemma4_1,
    @Noba2021.reserve_perturbation,
    @Noba2021.lemma5_3,
    @Noba2021.lemma5_4,
    @Noba2021.lemma5_5,
    @Noba2021.lemma5_6,
    @Noba2021.lemma5_7,
    @Noba2021.lemma5_8,
    @Noba2021.verification_finite,
    @Noba2021.proposition5_2,
    @Noba2021.theorem5_1,
    @Noba2021.section6⟩
