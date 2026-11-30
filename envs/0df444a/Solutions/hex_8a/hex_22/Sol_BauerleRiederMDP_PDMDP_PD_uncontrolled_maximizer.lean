-- Prove2me | solution 1 for BauerleRiederMDP.PDMDP.PD.uncontrolled_maximizer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:53:59.322073+00:00
-- url     : https://prove2.me/submissions/69b4501e-07f8-4c9a-aa67-eec3eb6f3a3c

import Mathlib
import Definitions.hex_0f.hex_5b.Def_BauerleRiederMDP_PDMDP_Model_ConvexLinearConcave
import Definitions.hex_6c.hex_de.Def_BauerleRiederMDP_PDMDP_JumpModel_ContinuityCompactness
import Definitions.hex_c8.hex_dd.Def_BauerleRiederMDP_PDMDP_JumpModel_IsUpperBounding
import Definitions.hex_e2.hex_7f.Def_BauerleRiederMDP_PDMDP_JumpModel_Vinf
import Definitions.hex_0c.hex_b1.Def_BauerleRiederMDP_PDMDP_JumpModel_relaxedStage
import Definitions.hex_bd.hex_66.Def_BauerleRiederMDP_PDMDP_Model
import Definitions.hex_d3.hex_07.Def_BauerleRiederMDP_PDMDP_JumpModel_UncontrolledFlow
open MeasureTheory ProbabilityTheory Filter Topology
open MDPFinance.PDMDP (erealIntegral IBbPlus)
namespace BauerleRiederMDP.PDMDP.PD
structure StageBounds {S Act : Type*} [MeasurableSpace S] (D : StageModel S Act) (b : S → ℝ)
    (cr α : ℝ) : Prop where
  b_meas : Measurable b
  b_nonneg : ∀ x, 0 ≤ b x
  cr_nonneg : 0 ≤ cr
  α_nonneg : 0 ≤ α
  α_lt : α < 1
  rew_le : ∀ x a, D.rew x a ≤ ((cr * b x : ℝ) : EReal)
  kern_b : ∀ x a, ∫⁻ z, ENNReal.ofReal (b z) ∂(D.kern x a) ≤ ENNReal.ofReal (α * b x)
  kern_finite : ∀ x a, IsFiniteMeasure (D.kern x a)
noncomputable def _root_.BauerleRiederMDP.PDMDP.DecisionRule.toRelaxed {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (f : DecisionRule S U) : RelaxedDecisionRule S U :=
  ⟨Kernel.deterministic f.1 f.2, inferInstance⟩
theorem _root_.BauerleRiederMDP.PDMDP.DecisionRule.toRelaxed_control {S U : Type*} [MeasurableSpace S] [MeasurableSpace U]
    (f : DecisionRule S U) (x : S) : f.toRelaxed.control x = (f.control x).toRelaxed := by
  apply Subtype.ext
  ext t s hs
  simp [RelaxedDecisionRule.control, DecisionRule.toRelaxed, ControlFn.toRelaxed,
    DecisionRule.control, Kernel.comap_apply, Kernel.deterministic_apply]
section stage
variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [MeasurableSpace U]
theorem stage_J_eq (M : JumpModel E U) :
    ∀ (n : ℕ) (π : ℕ → E → ControlFn U) (x : E),
      M.stage.J n π x = M.relaxedStage.J n (fun k y => (π k y).toRelaxed) x
  | 0, _, _ => rfl
  | n + 1, π, x => by
    simp only [StageModel.J, StageModel.L]
    have : (M.stage.J n fun k => π (k + 1)) = M.relaxedStage.J n (fun k y => (π (k + 1) y).toRelaxed) :=
      funext fun y => stage_J_eq M n _ y
    rw [this]
    rfl
theorem stage_Jinf_eq (M : JumpModel E U) (π : ℕ → E → ControlFn U) (x : E) :
    M.stage.Jinf π x = M.relaxedStage.Jinf (fun k y => (π k y).toRelaxed) x := by
  simp only [StageModel.Jinf]
  congr 1
  funext n
  exact stage_J_eq M n π x
theorem stage_L_eq (M : JumpModel E U) (v : E → EReal) (x : E) (α : ControlFn U) :
    M.stage.L v x α = M.relaxedStage.L v x α.toRelaxed := rfl
end stage
end BauerleRiederMDP.PDMDP.PD

open MeasureTheory ProbabilityTheory Filter Topology
open MDPFinance.PDMDP (erealIntegral IBbPlus)
open scoped ENNReal
namespace BauerleRiederMDP.PDMDP.PD.Oc
theorem erealIntegral_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (v : X → EReal) :
    erealIntegral μ v = (↑(∫⁻ x, (v x ⊔ 0).toENNReal ∂μ) : EReal) -
      (↑(∫⁻ x, ((-v x) ⊔ 0).toENNReal ∂μ) : EReal) := rfl
theorem pos_coe_real (a : ℝ) : ((a : EReal) ⊔ 0).toENNReal = ENNReal.ofReal a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right (by exact_mod_cast h)]; simp [ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left (by exact_mod_cast h)]; rfl
theorem neg_coe_real (a : ℝ) : ((-(a : EReal)) ⊔ 0).toENNReal = ENNReal.ofReal (-a) := by
  rw [← EReal.coe_neg]; exact pos_coe_real _
theorem ereal_sub_eq_of_add_eq {a b c d : ℝ≥0∞} (h : a + b = c + d) (hc : c ≠ ⊤) (hac : a ≤ c) :
    (a : EReal) - d = c - b := by
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hc hac
  by_cases hb : b = ⊤
  · have hd : d = ⊤ := by
      subst hb
      rw [add_top] at h
      exact (ENNReal.add_eq_top.1 h.symm).resolve_left hc
    subst hb hd
    simp [EReal.coe_ennreal_top, EReal.sub_top]
  · have hd : d ≠ ⊤ := by
      intro hd; subst hd; rw [add_top] at h
      exact (ENNReal.add_eq_top.1 h).elim ha hb
    lift a to NNReal using ha
    lift b to NNReal using hb
    lift c to NNReal using hc
    lift d to NNReal using hd
    have h' : (a : ℝ) + b = c + d := by exact_mod_cast h
    simp only [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub]
    rw [EReal.coe_eq_coe_iff]
    linarith
theorem erealIntegral_sub {X : Type*} [MeasurableSpace X] (μ : Measure X) (P N : X → ℝ≥0∞)
    (hP : Measurable P) (hN : Measurable N) (hPfin : ∫⁻ x, P x ∂μ ≠ ⊤) :
    erealIntegral μ (fun x => (P x : EReal) - (N x : EReal)) =
      (↑(∫⁻ x, P x ∂μ) : EReal) - (↑(∫⁻ x, N x ∂μ) : EReal) := by
  rw [erealIntegral_def]
  have hfin : ∀ᵐ x ∂μ, P x < ⊤ := ae_lt_top hP hPfin
  have hpt : ∀ x, P x < ⊤ →
      (((P x : EReal) - N x) ⊔ 0).toENNReal + N x =
        P x + ((-((P x : EReal) - N x)) ⊔ 0).toENNReal := by
    intro x hx
    by_cases hN : N x = ⊤
    · rw [hN]; simp [EReal.coe_ennreal_top, EReal.sub_top]
    · lift P x to NNReal using hx.ne with p
      lift N x to NNReal using hN with n
      simp only [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, ← EReal.coe_neg, pos_coe_real]
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal]
      have hp : (0 : ℝ) ≤ p := p.2
      have hn : (0 : ℝ) ≤ n := n.2
      rcases le_total (p : ℝ) n with h | h
      · rw [ENNReal.ofReal_of_nonpos (by linarith : (p : ℝ) - n ≤ 0), zero_add,
          ← ENNReal.ofReal_add hp (by linarith : 0 ≤ -((p : ℝ) - n))]
        congr 1; ring
      · rw [ENNReal.ofReal_of_nonpos (by linarith : -((p : ℝ) - n) ≤ 0), add_zero,
          ← ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ p - n) hn]
        congr 1; ring
  have hint : ∫⁻ x, (((P x : EReal) - N x) ⊔ 0).toENNReal ∂μ + ∫⁻ x, N x ∂μ =
      ∫⁻ x, P x ∂μ + ∫⁻ x, ((-((P x : EReal) - N x)) ⊔ 0).toENNReal ∂μ := by
    rw [← lintegral_add_right _ hN, ← lintegral_add_left hP]
    exact lintegral_congr_ae (hfin.mono fun x hx => hpt x hx)
  refine ereal_sub_eq_of_add_eq hint hPfin (lintegral_mono fun x => ?_)
  calc (((P x : EReal) - N x) ⊔ 0).toENNReal ≤ ((P x : EReal)).toENNReal := by
        apply EReal.toENNReal_le_toENNReal
        refine max_le ?_ (by positivity)
        have : (0 : EReal) ≤ N x := by positivity
        calc (P x : EReal) - N x ≤ (P x : EReal) - 0 := EReal.sub_le_sub le_rfl this
          _ = P x := by simp
    _ = P x := EReal.toENNReal_coe
theorem ereal_sub_add_sub {a b c d : ℝ≥0∞} (ha : a ≠ ⊤) (hc : c ≠ ⊤) :
    ((a : EReal) - b) + ((c : EReal) - d) = ((a + c : ℝ≥0∞) : EReal) - ((b + d : ℝ≥0∞) : EReal) := by
  by_cases hb : b = ⊤
  · subst hb
    lift a to NNReal using ha
    simp [EReal.coe_ennreal_top, EReal.sub_top, EReal.coe_nnreal_eq_coe_real]
  by_cases hd : d = ⊤
  · subst hd
    lift a to NNReal using ha
    lift c to NNReal using hc
    lift b to NNReal using hb
    simp [EReal.coe_ennreal_top, EReal.sub_top, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub]
  lift a to NNReal using ha
  lift b to NNReal using hb
  lift c to NNReal using hc
  lift d to NNReal using hd
  simp only [← ENNReal.coe_add, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, ← EReal.coe_add,
    NNReal.coe_add, EReal.coe_eq_coe_iff]
  ring
theorem ereal_mul_sub {l : ℝ} (hl : 0 < l) {a b : ℝ≥0∞} (ha : a ≠ ⊤) :
    (l : EReal) * ((a : EReal) - b) =
      ((ENNReal.ofReal l * a : ℝ≥0∞) : EReal) - ((ENNReal.ofReal l * b : ℝ≥0∞) : EReal) := by
  lift a to NNReal using ha
  by_cases hb : b = ⊤
  · subst hb
    rw [ENNReal.mul_top (by simpa using hl)]
    simp [EReal.coe_ennreal_top, EReal.sub_top, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub,
      EReal.coe_mul_bot_of_pos hl]
  lift b to NNReal using hb
  rw [← ENNReal.ofReal_coe_nnreal (p := a), ← ENNReal.ofReal_coe_nnreal (p := b),
    ← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_mul hl.le]
  rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    EReal.coe_ennreal_ofReal]
  have h1 : (0 : ℝ) ≤ a := a.2
  have h2 : (0 : ℝ) ≤ b := b.2
  rw [max_eq_left h1, max_eq_left h2, max_eq_left (by positivity), max_eq_left (by positivity),
    ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
  ring
theorem erealIntegral_le_pos {X : Type*} [MeasurableSpace X] (μ : Measure X) (v : X → EReal) :
    erealIntegral μ v ≤ (↑(∫⁻ x, (v x ⊔ 0).toENNReal ∂μ) : EReal) := by
  rw [erealIntegral_def]
  have : (0 : EReal) ≤ (↑(∫⁻ x, ((-v x) ⊔ 0).toENNReal ∂μ) : EReal) := by positivity
  calc _ ≤ (↑(∫⁻ x, (v x ⊔ 0).toENNReal ∂μ) : EReal) - 0 := EReal.sub_le_sub le_rfl this
    _ = _ := by simp
theorem coe_real_eq_sub (a : ℝ) :
    (a : EReal) = ((ENNReal.ofReal a : ℝ≥0∞) : EReal) - ((ENNReal.ofReal (-a) : ℝ≥0∞) : EReal) := by
  rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
theorem pos_le_ofReal {a : EReal} {r : ℝ} (h : a ≤ (r : EReal)) :
    (a ⊔ 0).toENNReal ≤ ENNReal.ofReal r := by
  rw [← pos_coe_real]
  exact EReal.toENNReal_le_toENNReal (max_le_max h le_rfl)
theorem measurable_pos {X : Type*} [MeasurableSpace X] {v : X → EReal} (hv : Measurable v) :
    Measurable fun x => (v x ⊔ 0).toENNReal :=
  (hv.max measurable_const).ereal_toENNReal
theorem measurable_neg' {X : Type*} [MeasurableSpace X] {v : X → EReal} (hv : Measurable v) :
    Measurable fun x => ((-v x) ⊔ 0).toENNReal :=
  (hv.neg.max measurable_const).ereal_toENNReal
end BauerleRiederMDP.PDMDP.PD.Oc
namespace BauerleRiederMDP.PDMDP.PD
variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace U]
noncomputable def Gv (M : JumpModel E U) (v : E → EReal) (p : E × U) : EReal :=
  ((M.r p : ℝ) : EReal) + (M.lam : EReal) * erealIntegral (M.Q p) v
theorem jumpObjective_eq_Gv (M : JumpModel E U) (x : E) (u : U) :
    M.jumpObjective x u = Gv M M.JinfRelaxed (x, u) := rfl
noncomputable def timeMeas (M : JumpModel E U) : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun t =>
    ENNReal.ofReal (Real.exp (-(M.β + M.lam) * t))
namespace Oc
instance isFiniteMeasure_timeMeas (M : JumpModel E U) : IsFiniteMeasure (timeMeas M) := by
  unfold timeMeas
  exact isFiniteMeasure_withDensity_ofReal
    (exp_neg_integrableOn_Ioi 0 (add_pos_of_nonneg_of_pos M.β_nonneg M.lam_pos)).hasFiniteIntegral
theorem occupation_eq (M : JumpModel E U) (x : E) (α : RelaxedControl U) :
    M.occupation x α = (timeMeas M ⊗ₘ α.1).map fun p => (M.flow α x p.1, p.2) := rfl
theorem measurable_flowPair (M : JumpModel E U) (x : E) (α : RelaxedControl U) :
    Measurable fun p : ℝ × U => (M.flow α x p.1, p.2) :=
  ((M.flow_continuous α x).measurable.comp measurable_fst).prodMk measurable_snd
theorem lintegral_occupation (M : JumpModel E U) (x : E) (α : RelaxedControl U)
    {f : E × U → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(M.occupation x α) =
      ∫⁻ t, ∫⁻ u, f (M.flow α x t, u) ∂(α.1 t) ∂(timeMeas M) := by
  haveI := α.2
  rw [occupation_eq, lintegral_map hf (measurable_flowPair M x α),
    Measure.lintegral_compProd (f := fun p : ℝ × U => f (M.flow α x p.1, p.2))
      (hf.comp (measurable_flowPair M x α))]
theorem lintegral_timeMeas (M : JumpModel E U) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, f t ∂(timeMeas M) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(M.β + M.lam) * t)) * f t := by
  unfold timeMeas
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  rfl
theorem lintegral_b_flow_le (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (α : RelaxedControl U),
      ∫⁻ t, ENNReal.ofReal (b (M.flow α x t)) ∂(timeMeas M) ≤ ENNReal.ofReal (C * b x) := by
  obtain ⟨hbm, hb0, cr, cQ, cφ, hcr, hcQ, hcφ, hr, hQ, hφ⟩ := hb
  refine ⟨cφ / M.lam, div_nonneg hcφ M.lam_pos.le, fun x α => ?_⟩
  have hm : Measurable fun t => ENNReal.ofReal (b (M.flow α x t)) :=
    (hbm.comp (M.flow_continuous α x).measurable).ennreal_ofReal
  rw [lintegral_timeMeas M hm]
  have h := hφ x α
  have e : (fun t => ENNReal.ofReal (Real.exp (-(M.lam + M.β) * t) * b (M.flow α x t))) =
      fun t => ENNReal.ofReal (Real.exp (-(M.β + M.lam) * t)) * ENNReal.ofReal (b (M.flow α x t)) := by
    funext t
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, add_comm M.lam M.β]
  rw [e] at h
  have hl : ENNReal.ofReal M.lam ≠ 0 := by simpa using M.lam_pos
  rw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos M.lam_pos, ENNReal.le_div_iff_mul_le
    (Or.inl hl) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h
theorem lintegral_b_occ_le (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (α : RelaxedControl U),
      ∫⁻ p, ENNReal.ofReal (b p.1) ∂(M.occupation x α) ≤ ENNReal.ofReal (C * b x) := by
  obtain ⟨C, hC, h⟩ := lintegral_b_flow_le M b hb
  refine ⟨C, hC, fun x α => ?_⟩
  haveI := α.2
  rw [lintegral_occupation M x α (f := fun p => ENNReal.ofReal (b p.1))
    (hb.1.comp measurable_fst).ennreal_ofReal]
  simpa using h x α
theorem lintegral_b_bind_le (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (α : RelaxedControl U),
      ∫⁻ z, ENNReal.ofReal (b z) ∂((M.occupation x α).bind M.Q) ≤ ENNReal.ofReal (C * b x) := by
  obtain ⟨C, hC, h⟩ := lintegral_b_occ_le M b hb
  obtain ⟨hbm, hb0, cr, cQ, cφ, hcr, hcQ, hcφ, hr, hQ, hφ⟩ := hb
  refine ⟨cQ * C, mul_nonneg hcQ hC, fun x α => ?_⟩
  rw [Measure.lintegral_bind M.Q.measurable.aemeasurable hbm.ennreal_ofReal.aemeasurable]
  calc ∫⁻ p, ∫⁻ z, ENNReal.ofReal (b z) ∂(M.Q p) ∂(M.occupation x α)
      ≤ ∫⁻ p, ENNReal.ofReal cQ * ENNReal.ofReal (b p.1) ∂(M.occupation x α) := by
        refine lintegral_mono fun p => ?_
        rw [← ENNReal.ofReal_mul hcQ]
        exact hQ p.1 p.2
    _ = ENNReal.ofReal cQ * ∫⁻ p, ENNReal.ofReal (b p.1) ∂(M.occupation x α) :=
        lintegral_const_mul _ (hbm.comp measurable_fst).ennreal_ofReal
    _ ≤ ENNReal.ofReal cQ * ENNReal.ofReal (C * b x) := by gcongr; exact h x α
    _ = ENNReal.ofReal (cQ * C * b x) := by rw [← ENNReal.ofReal_mul hcQ, mul_assoc]
end Oc
theorem stageBounds_relaxed (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b)
    (hα : M.relaxedStage.alphaB b < 1) : ∃ cr α : ℝ, StageBounds M.relaxedStage b cr α := by
  obtain ⟨C, hC, hocc⟩ := Oc.lintegral_b_occ_le M b hb
  obtain ⟨hbm, hb0, cr, cQ, cφ, hcr, hcQ, hcφ, hr, hQ, hφ⟩ := hb
  set A := M.relaxedStage.alphaB b with hAdef
  have hAtop : A ≠ ⊤ := ne_top_of_lt (hα.trans ENNReal.one_lt_top)
  refine ⟨cr * C, A.toReal, ⟨hbm, hb0, mul_nonneg hcr hC, ENNReal.toReal_nonneg, ?_, ?_, ?_, ?_⟩⟩
  · have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hα
    simpa using this
  · intro x a
    refine (Oc.erealIntegral_le_pos _ _).trans ?_
    have h1 : ∫⁻ p, (((M.r p : ℝ) : EReal) ⊔ 0).toENNReal ∂(M.occupation x a) ≤
        ENNReal.ofReal (cr * C * b x) := by
      simp only [Oc.pos_coe_real]
      calc ∫⁻ p, ENNReal.ofReal (M.r p) ∂(M.occupation x a)
          ≤ ∫⁻ p, ENNReal.ofReal cr * ENNReal.ofReal (b p.1) ∂(M.occupation x a) :=
            lintegral_mono fun p => by
              rw [← ENNReal.ofReal_mul hcr]
              exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (hr p.1 p.2))
        _ = ENNReal.ofReal cr * ∫⁻ p, ENNReal.ofReal (b p.1) ∂(M.occupation x a) :=
            lintegral_const_mul _ (hbm.comp measurable_fst).ennreal_ofReal
        _ ≤ ENNReal.ofReal cr * ENNReal.ofReal (C * b x) := by gcongr; exact hocc x a
        _ = _ := by rw [← ENNReal.ofReal_mul hcr, mul_assoc]
    calc _ ≤ ((ENNReal.ofReal (cr * C * b x) : ℝ≥0∞) : EReal) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.2 h1
      _ = _ := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left (by have := hb0 x; positivity)]
  · intro x a
    have hq : (∫⁻ z, ENNReal.ofReal (b z) ∂(M.relaxedStage.kern x a)) / ENNReal.ofReal (b x) ≤ A :=
      le_iSup₂ (f := fun x a => (∫⁻ z, ENNReal.ofReal (b z) ∂(M.relaxedStage.kern x a)) /
        ENNReal.ofReal (b x)) x a
    rw [ENNReal.div_le_iff_le_mul (Or.inr hAtop) (Or.inl ENNReal.ofReal_ne_top)] at hq
    refine hq.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hAtop]
  · intro x a
    haveI := a.2
    have hfin : IsFiniteMeasure (M.occupation x a) := by
      rw [Oc.occupation_eq]; infer_instance
    refine ⟨?_⟩
    show (ENNReal.ofReal M.lam • (M.occupation x a).bind M.Q) Set.univ < ⊤
    rw [Measure.smul_apply, Measure.bind_apply MeasurableSet.univ M.Q.measurable.aemeasurable]
    simp only [measure_univ, lintegral_const, one_mul, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
theorem Gv_le (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b) (v : E → EReal)
    (cv : ℝ) (hcv : 0 ≤ cv) (hvle : ∀ x, v x ≤ ((cv * b x : ℝ) : EReal)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ p, Gv M v p ≤ ((c * b p.1 : ℝ) : EReal) := by
  obtain ⟨hbm, hb0, cr, cQ, cφ, hcr, hcQ, hcφ, hr, hQ, hφ⟩ := hb
  refine ⟨cr + M.lam * (cv * cQ), by have := M.lam_pos; positivity, fun p => ?_⟩
  have h1 : ((M.r p : ℝ) : EReal) ≤ ((cr * b p.1 : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.2 ((le_max_left _ _).trans (hr p.1 p.2))
  have h2 : erealIntegral (M.Q p) v ≤ ((cv * cQ * b p.1 : ℝ) : EReal) := by
    refine (Oc.erealIntegral_le_pos _ _).trans ?_
    have : ∫⁻ z, (v z ⊔ 0).toENNReal ∂(M.Q p) ≤ ENNReal.ofReal (cv * cQ * b p.1) := by
      calc _ ≤ ∫⁻ z, ENNReal.ofReal cv * ENNReal.ofReal (b z) ∂(M.Q p) :=
            lintegral_mono fun z => by
              rw [← ENNReal.ofReal_mul hcv]; exact Oc.pos_le_ofReal (hvle z)
        _ = ENNReal.ofReal cv * ∫⁻ z, ENNReal.ofReal (b z) ∂(M.Q p) :=
            lintegral_const_mul _ hbm.ennreal_ofReal
        _ ≤ ENNReal.ofReal cv * ENNReal.ofReal (cQ * b p.1) := by gcongr; exact hQ p.1 p.2
        _ = _ := by rw [← ENNReal.ofReal_mul hcv, mul_assoc]
    calc _ ≤ ((ENNReal.ofReal (cv * cQ * b p.1) : ℝ≥0∞) : EReal) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.2 this
      _ = _ := by rw [EReal.coe_ennreal_ofReal, max_eq_left (by have := hb0 p.1; positivity)]
  have h3 : (M.lam : EReal) * erealIntegral (M.Q p) v ≤
      ((M.lam * (cv * cQ * b p.1) : ℝ) : EReal) := by
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left h2 (by exact_mod_cast M.lam_pos.le)
  calc Gv M v p ≤ ((cr * b p.1 : ℝ) : EReal) + ((M.lam * (cv * cQ * b p.1) : ℝ) : EReal) :=
        add_le_add h1 h3
    _ = _ := by rw [← EReal.coe_add]; congr 1; ring
theorem measurable_Gv (M : JumpModel E U) (v : E → EReal) (hv : Measurable v) :
    Measurable (Gv M v) := by
  have hI : Measurable fun p => erealIntegral (M.Q p) v := by
    simp only [MDPFinance.PDMDP.erealIntegral]
    exact (measurable_coe_ennreal_ereal.comp ((Oc.measurable_pos hv).lintegral_kernel)).add
      (measurable_coe_ennreal_ereal.comp ((Oc.measurable_neg' hv).lintegral_kernel)).neg
  exact (measurable_coe_real_ereal.comp M.r_measurable).add (hI.const_mul _)
theorem usc_Gv [TopologicalSpace U] (M : JumpModel E U) (b : E → ℝ)
    (hcc : M.ContinuityCompactness b) (v : E → EReal) (hv : v ∈ IBbPlus b)
    (hvu : UpperSemicontinuous v) : UpperSemicontinuous (Gv M v) := by
  have h1 : UpperSemicontinuous fun p => ((M.r p : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp_upperSemicontinuous hcc.r_usc
      (fun a b h => EReal.coe_le_coe_iff.2 h)
  have hne0 : (M.lam : EReal) ≠ 0 := by exact_mod_cast M.lam_pos.ne'
  have hmulc : Continuous fun y : EReal => (M.lam : EReal) * y :=
    continuous_iff_continuousAt.2 fun y =>
      (EReal.continuousAt_mul (p := ((M.lam : EReal), y)) (Or.inl hne0) (Or.inl hne0)
        (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).comp
        (continuous_const.prodMk continuous_id).continuousAt
  have h2 : UpperSemicontinuous fun p => (M.lam : EReal) * erealIntegral (M.Q p) v :=
    hmulc.comp_upperSemicontinuous (hcc.Q_usc v hv hvu)
      (fun a b h => mul_le_mul_of_nonneg_left h (by exact_mod_cast M.lam_pos.le))
  exact h1.add' h2 fun p => EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _))
    (Or.inl (EReal.coe_ne_bot _))
theorem L_eq_occ (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b) (v : E → EReal)
    (hv : Measurable v) (cv : ℝ) (hvle : ∀ x, v x ≤ ((cv * b x : ℝ) : EReal)) (x : E)
    (α : RelaxedControl U) :
    M.relaxedStage.L v x α = erealIntegral (M.occupation x α) (Gv M v) := by
  haveI := α.2
  obtain ⟨Cb, hCb, hbind⟩ := Oc.lintegral_b_bind_le M b hb
  obtain ⟨Co, hCo, hocc⟩ := Oc.lintegral_b_occ_le M b hb
  obtain ⟨hbm, hb0, cr, cQ, cφ, hcr, hcQ, hcφ, hr, hQ, hφ⟩ := hb
  set occ := M.occupation x α with hoccdef
  set cv' := max cv 0
  have hcv' : 0 ≤ cv' := le_max_right _ _
  have hposv : ∀ z, (v z ⊔ 0).toENNReal ≤ ENNReal.ofReal cv' * ENNReal.ofReal (b z) := fun z => by
    rw [← ENNReal.ofReal_mul hcv']
    exact (Oc.pos_le_ofReal (hvle z)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (hb0 z)))
  have hQfin : ∀ p, ∫⁻ z, (v z ⊔ 0).toENNReal ∂(M.Q p) ≠ ⊤ := fun p => by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hposv)
    rw [lintegral_const_mul _ hbm.ennreal_ofReal]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hQ p.1 p.2))
  set PQ := fun p => ∫⁻ z, (v z ⊔ 0).toENNReal ∂(M.Q p) with hPQ
  set NQ := fun p => ∫⁻ z, ((-v z) ⊔ 0).toENNReal ∂(M.Q p) with hNQ
  have hG : Gv M v = fun p => ((ENNReal.ofReal (M.r p) + ENNReal.ofReal M.lam * PQ p : ℝ≥0∞) : EReal)
      - ((ENNReal.ofReal (-M.r p) + ENNReal.ofReal M.lam * NQ p : ℝ≥0∞) : EReal) := by
    funext p
    unfold Gv
    rw [Oc.erealIntegral_def, Oc.coe_real_eq_sub (M.r p), Oc.ereal_mul_sub M.lam_pos (hQfin p),
      Oc.ereal_sub_add_sub ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hQfin p))]
  have hPQm : Measurable PQ := (Oc.measurable_pos hv).lintegral_kernel
  have hNQm : Measurable NQ := (Oc.measurable_neg' hv).lintegral_kernel
  have hrm := M.r_measurable
  have hR : ∫⁻ p, ENNReal.ofReal (M.r p) ∂occ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun p =>
      (?_ : ENNReal.ofReal (M.r p) ≤ ENNReal.ofReal cr * ENNReal.ofReal (b p.1)))
    · rw [lintegral_const_mul (f := fun p : E × U => ENNReal.ofReal (b p.1)) _
        (hbm.comp measurable_fst).ennreal_ofReal]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hocc x α))
    · rw [← ENNReal.ofReal_mul hcr]
      exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (hr p.1 p.2))
  have hV : ∫⁻ p, PQ p ∂occ = ∫⁻ z, (v z ⊔ 0).toENNReal ∂(occ.bind M.Q) :=
    (Measure.lintegral_bind M.Q.measurable.aemeasurable (Oc.measurable_pos hv).aemeasurable).symm
  have hVn : ∫⁻ p, NQ p ∂occ = ∫⁻ z, ((-v z) ⊔ 0).toENNReal ∂(occ.bind M.Q) :=
    (Measure.lintegral_bind M.Q.measurable.aemeasurable (Oc.measurable_neg' hv).aemeasurable).symm
  have hVfin : ∫⁻ z, (v z ⊔ 0).toENNReal ∂(occ.bind M.Q) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hposv)
    rw [lintegral_const_mul _ hbm.ennreal_ofReal]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbind x α))
  have hfin : ∫⁻ p, (ENNReal.ofReal (M.r p) + ENNReal.ofReal M.lam * PQ p) ∂occ ≠ ⊤ := by
    rw [lintegral_add_left hrm.ennreal_ofReal, lintegral_const_mul _ hPQm, hV]
    exact ENNReal.add_ne_top.2 ⟨hR, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin⟩
  have hPm : Measurable fun p => ENNReal.ofReal (M.r p) + ENNReal.ofReal M.lam * PQ p :=
    hrm.ennreal_ofReal.add (hPQm.const_mul _)
  have hNm : Measurable fun p => ENNReal.ofReal (-M.r p) + ENNReal.ofReal M.lam * NQ p :=
    (hrm.neg.ennreal_ofReal).add (hNQm.const_mul _)
  rw [hG, Oc.erealIntegral_sub occ _ _ hPm hNm hfin]
  have hrnm : Measurable fun p => ENNReal.ofReal (-M.r p) := hrm.neg.ennreal_ofReal
  rw [lintegral_add_left hrm.ennreal_ofReal, lintegral_add_left hrnm,
    lintegral_const_mul _ hPQm, lintegral_const_mul _ hNQm, hV, hVn]
  have hrew : M.relaxedStage.rew x α =
      ((∫⁻ p, ENNReal.ofReal (M.r p) ∂occ : ℝ≥0∞) : EReal) -
        ((∫⁻ p, ENNReal.ofReal (-M.r p) ∂occ : ℝ≥0∞) : EReal) := by
    show erealIntegral occ _ = _
    rw [Oc.erealIntegral_def]
    simp only [Oc.pos_coe_real, Oc.neg_coe_real]
  have hkern : erealIntegral (M.relaxedStage.kern x α) v =
      ((ENNReal.ofReal M.lam * ∫⁻ z, (v z ⊔ 0).toENNReal ∂(occ.bind M.Q) : ℝ≥0∞) : EReal) -
        ((ENNReal.ofReal M.lam * ∫⁻ z, ((-v z) ⊔ 0).toENNReal ∂(occ.bind M.Q) : ℝ≥0∞) : EReal) := by
    show erealIntegral (ENNReal.ofReal M.lam • occ.bind M.Q) v = _
    rw [Oc.erealIntegral_def, lintegral_smul_measure, lintegral_smul_measure]
    rfl
  show M.relaxedStage.rew x α + erealIntegral (M.relaxedStage.kern x α) v = _
  rw [hrew, hkern, Oc.ereal_sub_add_sub hR (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin)]
theorem erealIntegral_occupation (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b)
    (G : E × U → EReal) (hG : Measurable G) (c : ℝ)
    (hGle : ∀ p, G p ≤ ((c * b p.1 : ℝ) : EReal)) (x : E) (α : RelaxedControl U) :
    erealIntegral (M.occupation x α) G =
      erealIntegral (timeMeas M) fun t => erealIntegral (α.1 t) fun u => G (M.flow α x t, u) := by
  haveI := α.2
  obtain ⟨C, hC, hfl⟩ := Oc.lintegral_b_flow_le M b hb
  have hbm := hb.1
  have hb0 := hb.2.1
  set c' := max c 0
  have hc' : 0 ≤ c' := le_max_right _ _
  have hpos : ∀ p, (G p ⊔ 0).toENNReal ≤ ENNReal.ofReal c' * ENNReal.ofReal (b p.1) := fun p => by
    rw [← ENNReal.ofReal_mul hc']
    exact (Oc.pos_le_ofReal (hGle p)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (hb0 p.1)))
  have hpm := Oc.measurable_pos hG
  have hnm := Oc.measurable_neg' hG
  have hfp := Oc.measurable_flowPair M x α
  rw [Oc.erealIntegral_def, Oc.lintegral_occupation M x α hpm, Oc.lintegral_occupation M x α hnm]
  have e : (fun t => erealIntegral (α.1 t) fun u => G (M.flow α x t, u)) = fun t =>
      ((∫⁻ u, (G (M.flow α x t, u) ⊔ 0).toENNReal ∂(α.1 t) : ℝ≥0∞) : EReal) -
        ((∫⁻ u, ((-G (M.flow α x t, u)) ⊔ 0).toENNReal ∂(α.1 t) : ℝ≥0∞) : EReal) := rfl
  have hPm : Measurable fun t => ∫⁻ u, (G (M.flow α x t, u) ⊔ 0).toENNReal ∂(α.1 t) :=
    Measurable.lintegral_kernel_prod_right' (κ := α.1)
      (f := fun q : ℝ × U => (G (M.flow α x q.1, q.2) ⊔ 0).toENNReal) (hpm.comp hfp)
  have hNm : Measurable fun t => ∫⁻ u, ((-G (M.flow α x t, u)) ⊔ 0).toENNReal ∂(α.1 t) :=
    Measurable.lintegral_kernel_prod_right' (κ := α.1)
      (f := fun q : ℝ × U => ((-G (M.flow α x q.1, q.2)) ⊔ 0).toENNReal) (hnm.comp hfp)
  have hfin : ∫⁻ t, ∫⁻ u, (G (M.flow α x t, u) ⊔ 0).toENNReal ∂(α.1 t) ∂(timeMeas M) ≠ ⊤ := by
    have hm : Measurable fun t => ENNReal.ofReal (b (M.flow α x t)) :=
      (hbm.comp (M.flow_continuous α x).measurable).ennreal_ofReal
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun t =>
      (?_ : ∫⁻ u, (G (M.flow α x t, u) ⊔ 0).toENNReal ∂(α.1 t) ≤
        ENNReal.ofReal c' * ENNReal.ofReal (b (M.flow α x t))))
    · rw [lintegral_const_mul _ hm]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hfl x α))
    · calc _ ≤ ∫⁻ u, ENNReal.ofReal c' * ENNReal.ofReal (b (M.flow α x t)) ∂(α.1 t) :=
            lintegral_mono fun u => hpos _
        _ = _ := by simp [lintegral_const, measure_univ]
  rw [e, Oc.erealIntegral_sub _ _ _ hPm hNm hfin]
theorem measurable_L_rule (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b)
    (f : RelaxedDecisionRule E U)
    (hflow : Measurable fun p : E × ℝ => M.flow (f.control p.1) p.1 p.2)
    (w : E → EReal) (hw : Measurable w) :
    Measurable fun x => M.relaxedStage.L w x (f.control x) := by
  have hocc : ∀ h : E × U → ℝ≥0∞, Measurable h →
      Measurable fun x => ∫⁻ p, h p ∂(M.occupation x (f.control x)) := by
    intro h hh
    have e : ∀ x, ∫⁻ p, h p ∂(M.occupation x (f.control x)) =
        ∫⁻ t, ∫⁻ u, h (M.flow (f.control x) x t, u) ∂(f.1 (t, x)) ∂(timeMeas M) := fun x => by
      rw [Oc.lintegral_occupation M x (f.control x) hh]
      rfl
    simp_rw [e]
    have hF : Measurable fun q : E × ℝ =>
        ∫⁻ u, h (M.flow (f.control q.1) q.1 q.2, u) ∂(f.1 (q.2, q.1)) := by
      haveI := f.2
      have := Measurable.lintegral_kernel_prod_right'
        (κ := f.1.comap (fun q : E × ℝ => (q.2, q.1)) (measurable_snd.prodMk measurable_fst))
        (f := fun r : (E × ℝ) × U => h (M.flow (f.control r.1.1) r.1.1 r.1.2, r.2))
        (hh.comp ((hflow.comp measurable_fst).prodMk measurable_snd))
      simpa [Kernel.comap_apply] using this
    exact hF.lintegral_prod_right'
  have hbnd : ∀ g : E → ℝ≥0∞, Measurable g →
      Measurable fun x => ∫⁻ z, g z ∂((M.occupation x (f.control x)).bind M.Q) := fun g hg => by
    simp_rw [Measure.lintegral_bind M.Q.measurable.aemeasurable hg.aemeasurable]
    exact hocc _ hg.lintegral_kernel
  have hr : Measurable fun p : E × U => ((M.r p : ℝ) : EReal) :=
    measurable_coe_real_ereal.comp M.r_measurable
  show Measurable fun x => erealIntegral (M.occupation x (f.control x))
      (fun p => ((M.r p : ℝ) : EReal)) +
    erealIntegral (ENNReal.ofReal M.lam • (M.occupation x (f.control x)).bind M.Q) w
  simp only [MDPFinance.PDMDP.erealIntegral, lintegral_smul_measure]
  refine Measurable.add (Measurable.add ?_ ?_) (Measurable.add ?_ ?_)
  · exact measurable_coe_ennreal_ereal.comp (hocc _ (Oc.measurable_pos hr))
  · exact (measurable_coe_ennreal_ereal.comp (hocc _ (Oc.measurable_neg' hr))).neg
  · exact measurable_coe_ennreal_ereal.comp ((hbnd _ (Oc.measurable_pos hw)).const_mul _)
  · exact (measurable_coe_ennreal_ereal.comp ((hbnd _ (Oc.measurable_neg' hw)).const_mul _)).neg
end BauerleRiederMDP.PDMDP.PD

open MeasureTheory Filter Topology
namespace BauerleRiederMDP.PDMDP.PD
namespace Sel
theorem usc_iSup_mem {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X × Y → EReal} (hg : UpperSemicontinuous g) {C : Set Y} (hC : IsCompact C) :
    UpperSemicontinuous fun x => ⨆ y ∈ C, g (x, y) := by
  intro x0 c hc
  obtain ⟨c', h1, h2⟩ := exists_between hc
  have hP : ∀ y ∈ C, ∀ᶠ z : X × Y in 𝓝 (x0, y), g (z.1, z.2) < c' := by
    intro y hy
    have : g (x0, y) < c' := lt_of_le_of_lt (le_iSup₂ (f := fun y _ => g (x0, y)) y hy) h1
    exact hg (x0, y) c' this
  filter_upwards [hC.eventually_forall_of_forall_eventually (P := fun x y => g (x, y) < c') hP]
    with x hx
  exact lt_of_le_of_lt (iSup₂_le fun y hy => (hx y hy).le) h2
theorem measurable_sInf_nat {X : Type*} [MeasurableSpace X] (P : X → ℕ → Prop)
    (hP : ∀ k, MeasurableSet {x | P x k}) : Measurable fun x => sInf {k | P x k} := by
  classical
  let p : X → ℕ → Prop := fun x k => P x k ∨ ∀ j, ¬ P x j
  have hp : ∀ x, ∃ N, p x N := by
    intro x
    by_cases h : ∃ j, P x j
    · obtain ⟨j, hj⟩ := h; exact ⟨j, Or.inl hj⟩
    · push Not at h; exact ⟨0, Or.inr h⟩
  have hm : ∀ k, MeasurableSet {x | p x k} := by
    intro k
    have e2 : {x | ∀ j, ¬ P x j} = ⋂ j, {x | P x j}ᶜ := by ext x; simp
    have h2 : MeasurableSet {x | ∀ j, ¬ P x j} := by
      rw [e2]; exact MeasurableSet.iInter fun j => (hP j).compl
    exact (hP k).union h2
  have heq : (fun x => sInf {k | P x k}) = fun x => Nat.find (hp x) := by
    funext x
    by_cases h : ∃ j, P x j
    · have e : {k | p x k} = {k | P x k} := by
        ext k; simp only [Set.mem_ofPred_eq, p]
        constructor
        · rintro (h1 | h1)
          · exact h1
          · obtain ⟨j, hj⟩ := h; exact absurd hj (h1 j)
        · exact Or.inl
      rw [← e]
      exact (Nat.sInf_def (hp x)).trans (by congr)
    · push Not at h
      have e1 : {k | P x k} = ∅ := by ext k; simp [h k]
      rw [e1, Nat.sInf_empty]
      symm
      rw [Nat.find_eq_zero]
      exact Or.inr h
  rw [heq]
  exact measurable_find hp hm
noncomputable def digits {X : Type*} (Good : List ℕ → X → Prop) : ℕ → X → List ℕ
  | 0, _ => []
  | n + 1, x => digits Good n x ++ [sInf {i | Good (digits Good n x ++ [i]) x}]
theorem digits_length {X : Type*} (Good : List ℕ → X → Prop) :
    ∀ n x, (digits Good n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [digits, digits_length Good n x]
theorem digits_prefix {X : Type*} (Good : List ℕ → X → Prop) (n : ℕ) :
    ∀ k x, ∃ t, digits Good (n + k) x = digits Good n x ++ t
  | 0, x => ⟨[], by simp⟩
  | k + 1, x => by
    obtain ⟨t, ht⟩ := digits_prefix Good n k x
    refine ⟨t ++ [sInf {i | Good (digits Good (n + k) x ++ [i]) x}], ?_⟩
    rw [← Nat.add_assoc, digits, ht, List.append_assoc]
theorem measurableSet_digits_eq {X : Type*} [MeasurableSpace X] (Good : List ℕ → X → Prop)
    (hG : ∀ s, MeasurableSet {x | Good s x}) :
    ∀ n (s : List ℕ), MeasurableSet {x | digits Good n x = s}
  | 0, s => by
    by_cases h : ([] : List ℕ) = s
    · simp [digits, h]
    · simp [digits, h]
  | n + 1, t => by
    have e : {x | digits Good (n + 1) x = t} =
        ⋃ s : List ℕ, ⋃ i : ℕ, ⋃ (_ : s ++ [i] = t),
          {x | digits Good n x = s} ∩
            (fun x => sInf {k | Good (s ++ [k]) x}) ⁻¹' {i} := by
      ext x
      simp only [digits, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
      constructor
      · intro h
        exact ⟨_, _, h, rfl, rfl⟩
      · rintro ⟨s, i, hst, hs, hi⟩
        rw [hs, hi, hst]
    rw [e]
    refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun i =>
      MeasurableSet.iUnion fun _ => (measurableSet_digits_eq Good hG n s).inter ?_
    exact measurable_sInf_nat (fun x k => Good (s ++ [k]) x) (fun k => hG _)
      (measurableSet_singleton i)
end Sel
open Sel in
theorem exists_measurable_argmax {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (g : X × Y → EReal) (hg : UpperSemicontinuous g) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, g (x, f x) = ⨆ y, g (x, y) := by
  classical
  letI : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq Y
  set r : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n with hr
  have hrpos : ∀ n, 0 < r n := fun n => by positivity
  set m : X → EReal := fun x => ⨆ y, g (x, y) with hm
  have hmu : UpperSemicontinuous m := by
    have := usc_iSup_mem hg (isCompact_univ (X := Y))
    simpa [iSup_univ] using this
  have hgx : ∀ x, UpperSemicontinuous fun y => g (x, y) := fun x =>
    hg.comp (f := g) (g := fun y : Y => (x, y)) (continuous_const.prodMk continuous_id)
  set K : List ℕ → Set Y := fun s =>
    {y | ∀ j < s.length, dist y (u (s.getD j 0)) ≤ r (j + 1)} with hK
  have hKclosed : ∀ s, IsClosed (K s) := by
    intro s
    have : K s = ⋂ j, ⋂ (_ : j < s.length), Metric.closedBall (u (s.getD j 0)) (r (j + 1)) := by
      ext y
      simp only [hK, Set.mem_iInter, Metric.mem_closedBall]
      rfl
    rw [this]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => Metric.isClosed_closedBall
  have hKmono : ∀ s t, K (s ++ t) ⊆ K s := by
    intro s t y hy j hj
    have := hy j (by simp; omega)
    rwa [List.getD_append _ _ _ _ hj] at this
  have hKsnoc : ∀ s i y, y ∈ K s → dist y (u i) ≤ r (s.length + 1) → y ∈ K (s ++ [i]) := by
    intro s i y hy hi j hj
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · rw [List.getD_append _ _ _ _ hj]; exact hy j hj
    · subst hj
      simpa using hi
  set Good : List ℕ → X → Prop := fun s x => ∃ y ∈ K s, g (x, y) = m x with hGood
  have hGmeas : ∀ s, MeasurableSet {x | Good s x} := by
    intro s
    by_cases hne : (K s).Nonempty
    · have hc : IsCompact (K s) := (hKclosed s).isCompact
      have e : {x | Good s x} = {x | m x ≤ ⨆ y ∈ K s, g (x, y)} := by
        ext x
        simp only [Set.mem_ofPred_eq, hGood]
        constructor
        · rintro ⟨y, hy, hgy⟩
          rw [← hgy]
          exact le_iSup₂ (f := fun y _ => g (x, y)) y hy
        · intro h
          obtain ⟨a, ha, hmax⟩ := ((hgx x).upperSemicontinuousOn (K s)).exists_isMaxOn hne hc
          refine ⟨a, ha, le_antisymm (le_iSup (fun y => g (x, y)) a) ?_⟩
          exact h.trans (iSup₂_le fun y hy => hmax hy)
      rw [e]
      exact measurableSet_le hmu.measurable (usc_iSup_mem hg hc).measurable
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have e : {x | Good s x} = ∅ := by
        ext x; simp [hGood, hne]
      rw [e]; exact MeasurableSet.empty
  set D := digits Good with hD
  have hGoodD : ∀ n x, Good (D n x) x := by
    intro n x
    induction n with
    | zero =>
      obtain ⟨a, -, hmax⟩ := ((hgx x).upperSemicontinuousOn Set.univ).exists_isMaxOn
        Set.univ_nonempty isCompact_univ
      refine ⟨a, ?_, le_antisymm (le_iSup (fun y => g (x, y)) a) (iSup_le fun y => hmax trivial)⟩
      intro j hj
      simp [hD, digits] at hj
    | succ n ih =>
      obtain ⟨y, hy, hgy⟩ := ih
      obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hu y (r ((D n x).length + 1)) (hrpos _)
      have hmem : i ∈ {i | Good (D n x ++ [i]) x} :=
        ⟨y, hKsnoc _ i y hy hi.le, hgy⟩
      have := Nat.sInf_mem ⟨i, hmem⟩
      simpa [hD, digits] using this
  set c : ℕ → X → Y := fun n x => u ((D (n + 1) x).getD n 0) with hc
  have hcmeas : ∀ n, Measurable (c n) := by
    intro n B _
    have e : c n ⁻¹' B = ⋃ s ∈ {s : List ℕ | u (s.getD n 0) ∈ B}, {x | D (n + 1) x = s} := by
      ext x; simp [hc]
    rw [e]
    exact MeasurableSet.biUnion (Set.to_countable _) fun s _ =>
      measurableSet_digits_eq Good hGmeas (n + 1) s
  choose y hyK hyg using fun n x => hGoodD (n + 1) x
  have hdist1 : ∀ n x, dist (y n x) (c n x) ≤ r (n + 1) := by
    intro n x
    exact hyK n x n (by rw [digits_length]; omega)
  have hdist2 : ∀ n k x, dist (y (n + k) x) (c n x) ≤ r (n + 1) := by
    intro n k x
    obtain ⟨t, ht⟩ := digits_prefix Good (n + 1) k x
    have h1 : y (n + k) x ∈ K (D (n + 1) x) := by
      apply hKmono _ t
      have := hyK (n + k) x
      have ht' : D (n + 1 + k) x = D (n + 1) x ++ t := ht
      rwa [show n + k + 1 = n + 1 + k by omega, ht'] at this
    exact h1 n (by rw [digits_length]; omega)
  have hr_succ : ∀ n, r (n + 1) = r n / 2 := fun n => by simp [hr, pow_succ]; ring
  have hcc : ∀ n k x, dist (c (n + k) x) (c n x) ≤ r n := by
    intro n k x
    calc dist (c (n + k) x) (c n x) ≤ dist (c (n + k) x) (y (n + k) x) + dist (y (n + k) x) (c n x) :=
          dist_triangle _ _ _
      _ ≤ r (n + k + 1) + r (n + 1) := by
          rw [dist_comm]; exact add_le_add (hdist1 _ _) (hdist2 _ _ _)
      _ ≤ r (n + 1) + r (n + 1) := by
          have : r (n + k + 1) ≤ r (n + 1) := by
            simp only [hr]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith
      _ = r n := by rw [hr_succ]; ring
  have hcauchy : ∀ x, CauchySeq fun n => c n x := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact lt_of_le_of_lt (hcc N k x) hN
  have hlim : ∀ x, Tendsto (fun n => c n x) atTop (𝓝 (limUnder atTop fun n => c n x)) :=
    fun x => tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy x))
  refine ⟨fun x => limUnder atTop fun n => c n x,
    measurable_of_tendsto_metrizable hcmeas (tendsto_pi_nhds.mpr hlim), fun x => ?_⟩
  have hylim : Tendsto (fun n => y n x) atTop (𝓝 (limUnder atTop fun n => c n x)) := by
    refine tendsto_of_tendsto_of_dist (hlim x) ?_
    have hb : Tendsto (fun n => r (n + 1)) atTop (𝓝 0) := by
      simp only [hr]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    exact squeeze_zero (fun n => dist_nonneg) (fun n => by rw [dist_comm]; exact hdist1 n x) hb
  have hclosed := (hgx x).isClosed_preimage (m x)
  have hmem := hclosed.mem_of_tendsto hylim (Eventually.of_forall fun n => (hyg n x).ge)
  exact le_antisymm (le_iSup (fun y => g (x, y)) _) hmem
end BauerleRiederMDP.PDMDP.PD

open MeasureTheory ProbabilityTheory Filter Topology
open MDPFinance.PDMDP (erealIntegral IBbPlus)
namespace BauerleRiederMDP.PDMDP.PD
namespace Un
theorem pos_neg_eq (c : EReal) :
    (((c ⊔ 0).toENNReal : ENNReal) : EReal) + -((((-c) ⊔ 0).toENNReal : ENNReal) : EReal) = c := by
  rcases le_total 0 c with h | h
  · have h1 : c ⊔ 0 = c := sup_eq_left.2 h
    have h2 : (-c) ⊔ 0 = 0 := sup_eq_right.2 (by simpa using h)
    rw [h1, h2, EReal.coe_toENNReal h]
    simp
  · have h1 : c ⊔ 0 = 0 := sup_eq_right.2 h
    have h2 : (-c) ⊔ 0 = -c := sup_eq_left.2 (EReal.neg_nonneg.2 h)
    rw [h1, h2, EReal.coe_toENNReal (EReal.neg_nonneg.2 h)]
    simp
theorem erealIntegral_mono {α : Type*} [MeasurableSpace α] (μ : Measure α) {v w : α → EReal}
    (h : ∀ x, v x ≤ w x) : erealIntegral μ v ≤ erealIntegral μ w := by
  unfold erealIntegral
  apply add_le_add
  · exact_mod_cast lintegral_mono fun x => EReal.toENNReal_le_toENNReal (sup_le_sup_right (h x) 0)
  · apply EReal.neg_le_neg_iff.2
    exact_mod_cast lintegral_mono fun x =>
      EReal.toENNReal_le_toENNReal (sup_le_sup_right (EReal.neg_le_neg_iff.2 (h x)) 0)
theorem erealIntegral_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (a : α)
    (v : α → EReal) : erealIntegral (Measure.dirac a) v = v a := by
  unfold erealIntegral
  rw [lintegral_dirac, lintegral_dirac]
  exact pos_neg_eq _
theorem erealIntegral_le_const {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {v : α → EReal} (c : EReal) (h : ∀ x, v x ≤ c) :
    erealIntegral μ v ≤ c := by
  refine (erealIntegral_mono μ (w := fun _ => c) h).trans (le_of_eq ?_)
  unfold erealIntegral
  simp only [lintegral_const, measure_univ, mul_one]
  exact pos_neg_eq _
variable {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} {U : Type*}
  [TopologicalSpace U] [TopologicalSpace.MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
def constCtrl (u0 : U) : ControlFn U := ⟨fun _ => u0, measurable_const⟩
theorem flow_det_eq (M : Model E U) (hunc : M.UncontrolledFlow) (β c : ControlFn U) (x : E) :
    M.flow β.toRelaxed x = M.flow c.toRelaxed x := by
  funext t
  rcases le_total 0 t with ht | ht
  · exact hunc β c x t ht
  · rw [M.flow_nonpos _ _ _ ht, M.flow_nonpos _ _ _ ht]
theorem det_solution (M : Model E U) (β : ControlFn U) (x : E) :
    (∀ t, 0 ≤ t → IntervalIntegrable
        (fun s => M.μ (M.flow β.toRelaxed x s, β.1 s)) volume 0 t) ∧
    (∀ t, 0 ≤ t → ((M.flow β.toRelaxed x t : E) : EuclideanSpace ℝ (Fin d)) =
        (x : EuclideanSpace ℝ (Fin d)) +
          ∫ s in (0 : ℝ)..t, M.μ (M.flow β.toRelaxed x s, β.1 s)) := by
  have hs := M.flow_solves β.toRelaxed x
  have key : (fun s => ∫ u, M.μ (M.flow β.toRelaxed x s, u) ∂(β.toRelaxed.1 s)) =
      fun s => M.μ (M.flow β.toRelaxed x s, β.1 s) := by
    funext s
    simp [ControlFn.toRelaxed, Kernel.deterministic_apply, integral_dirac]
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have := hs.intervalIntegrable t ht
    rwa [key] at this
  · have := hs.solves t ht
    rwa [key] at this
theorem ae_eq_of_intervalIntegral_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f g : ℝ → F}
    (hf : ∀ t, 0 ≤ t → IntervalIntegrable f volume 0 t)
    (hg : ∀ t, 0 ≤ t → IntervalIntegrable g volume 0 t)
    (h : ∀ t, 0 ≤ t → ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..t, g s) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))), f s = g s := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  have hF : ∀ n : ℕ, ∀ᵐ s, s ∈ Set.uIcc (0 : ℝ) n → ∀ c ∈ Set.uIcc (0 : ℝ) n,
      HasDerivAt (fun x => ∫ t in c..x, f t) (f s) s := fun n =>
    (hf n (Nat.cast_nonneg n)).ae_hasDerivAt_integral
  have hG : ∀ n : ℕ, ∀ᵐ s, s ∈ Set.uIcc (0 : ℝ) n → ∀ c ∈ Set.uIcc (0 : ℝ) n,
      HasDerivAt (fun x => ∫ t in c..x, g t) (g s) s := fun n =>
    (hg n (Nat.cast_nonneg n)).ae_hasDerivAt_integral
  filter_upwards [ae_all_iff.2 hF, ae_all_iff.2 hG] with s hsF hsG hs
  obtain ⟨n, hn⟩ := exists_nat_gt s
  have hs0 : (0 : ℝ) < s := hs
  have hmem : s ∈ Set.uIcc (0 : ℝ) n := by
    rw [Set.uIcc_of_le (Nat.cast_nonneg n)]
    exact ⟨hs0.le, hn.le⟩
  have h0 : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) n := by
    rw [Set.uIcc_of_le (Nat.cast_nonneg n)]
    exact ⟨le_rfl, Nat.cast_nonneg n⟩
  have d1 := hsF n hmem 0 h0
  have d2 := hsG n hmem 0 h0
  have heq : (fun x => ∫ t in (0 : ℝ)..x, f t) =ᶠ[𝓝 s] fun x => ∫ t in (0 : ℝ)..x, g t := by
    filter_upwards [Ioi_mem_nhds hs0] with y hy
    exact h y (le_of_lt hy)
  exact d1.unique (d2.congr_of_eventuallyEq heq)
theorem flow_relaxed_eq [CompactSpace U] [Nonempty U] (M : Model E U)
    (hunc : M.UncontrolledFlow) (u0 : U) (α : RelaxedControl U) (x : E) :
    M.flow α x = M.flow (constCtrl u0).toRelaxed x := by
  set γ := M.flow (constCtrl u0).toRelaxed x with hγ
  haveI := α.2
  letI := TopologicalSpace.metrizableSpaceMetric U
  obtain ⟨h, hh, hmap⟩ := Kernel.exists_measurable_map_eq_unitInterval α.1
  have hγc : Continuous γ := M.flow_continuous _ _
  have hμm : Measurable fun p : ℝ × U => M.μ (γ p.1, p.2) :=
    M.μ_measurable.comp ((hγc.measurable.comp measurable_fst).prodMk measurable_snd)
  have hμ0 : Measurable fun s : ℝ => M.μ (γ s, u0) :=
    M.μ_measurable.comp (hγc.measurable.prodMk measurable_const)
  obtain ⟨c0I, c0S⟩ := det_solution M (constCtrl u0) x
  have hθ : ∀ θ : unitInterval, ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      M.μ (γ s, h s θ) = M.μ (γ s, u0) := by
    intro θ
    let β : ControlFn U := ⟨fun s => h s θ, hh.comp (measurable_id.prodMk measurable_const)⟩
    have hβ : M.flow β.toRelaxed x = γ := flow_det_eq M hunc β (constCtrl u0) x
    obtain ⟨bI, bS⟩ := det_solution M β x
    rw [hβ] at bI bS
    refine ae_eq_of_intervalIntegral_eq bI c0I fun t ht => ?_
    have e1 := bS t ht
    have e2 := c0S t ht
    have : (constCtrl u0).1 = fun _ => u0 := rfl
    simp only [this] at e2
    exact add_left_cancel (e1.symm.trans e2)
  set D : Set (ℝ × U) := {p | M.μ (γ p.1, p.2) = M.μ (γ p.1, u0)}ᶜ with hD
  have hDm : MeasurableSet D :=
    (measurableSet_eq_fun hμm (hμ0.comp measurable_fst)).compl
  have hsec : ∀ s, α.1 s (Prod.mk s ⁻¹' D) =
      ∫⁻ θ, D.indicator 1 (s, h s θ) := by
    intro s
    have hhs : Measurable (h s) := hh.comp (measurable_prodMk_left : Measurable (Prod.mk s))
    rw [← hmap s, Measure.map_apply hhs (measurable_prodMk_left hDm)]
    rw [← lintegral_indicator_one (hhs (measurable_prodMk_left hDm))]
    rfl
  have hint : ∫⁻ s in Set.Ioi (0 : ℝ), α.1 s (Prod.mk s ⁻¹' D) = 0 := by
    simp_rw [hsec]
    rw [lintegral_lintegral_swap]
    · refine (lintegral_congr fun θ => ?_).trans lintegral_zero
      have hz : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))),
          D.indicator 1 (s, h s θ) = (0 : ENNReal) := by
        filter_upwards [hθ θ] with s hs
        apply Set.indicator_of_notMem
        simp [hD, hs]
      rw [lintegral_congr_ae hz, lintegral_zero]
    · refine (Measurable.indicator measurable_const hDm).comp ?_ |>.aemeasurable
      exact measurable_fst.prodMk hh
  have hae : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ᵐ u ∂(α.1 s), M.μ (γ s, u) = M.μ (γ s, u0) := by
    have := (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hDm)).1 hint
    filter_upwards [this] with s hs
    rw [ae_iff]
    exact hs
  have hint_eq : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∫ u, M.μ (γ s, u) ∂(α.1 s) = M.μ (γ s, u0) := by
    filter_upwards [hae] with s hs
    rw [integral_congr_ae hs]
    simp
  have hsol : IsRelaxedSolution M.μ α x γ := by
    refine ⟨hγc, fun t ht => M.flow_nonpos _ _ _ ht, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · have := ae_restrict_of_ae_restrict_of_subset (fun s hs => hs.1 : Set.Ioc (0:ℝ) t ⊆ Set.Ioi 0) hae
      filter_upwards [this] with s hs
      exact (integrable_const (M.μ (γ s, u0))).congr (hs.mono fun u hu => hu.symm)
    · have hc := c0I t ht
      rw [intervalIntegrable_iff] at hc ⊢
      rw [Set.uIoc_of_le ht] at hc ⊢
      refine hc.congr ?_
      have := ae_restrict_of_ae_restrict_of_subset (fun s hs => hs.1 : Set.Ioc (0:ℝ) t ⊆ Set.Ioi 0) hint_eq
      filter_upwards [this] with s hs
      exact hs.symm
    · rw [c0S t ht]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      have := (ae_restrict_iff' measurableSet_Ioi).1 hint_eq
      filter_upwards [this] with s hs hsI
      rw [Set.uIoc_of_le ht] at hsI
      exact (hs hsI.1).symm
  exact (M.flow_unique α x γ hsol).symm
end Un
theorem uncontrolled_maximizer_core {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} {U : Type*}
    [TopologicalSpace U] [TopologicalSpace.MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
    [Nonempty U] (M : Model E U) (b : E → ℝ) (hb_cont : Continuous b)
    (hb : M.IsUpperBounding b) (hcc : M.ContinuityCompactness b)
    (hunc : M.UncontrolledFlow) (J : E → EReal) (hJ : J ∈ IBbPlus b)
    (hJu : UpperSemicontinuous J) (hJT : ∀ x, J x = M.relaxedStage.T J x) :
    ∃ f : DecisionRule E U, ∀ x, J x ≤ M.stage.L J x (f.control x) := by
  haveI := hcc.compact
  obtain ⟨u0⟩ := ‹Nonempty U›
  set c0R : RelaxedControl U := (Un.constCtrl u0).toRelaxed with hc0R
  let φ : ℝ × E → E := fun p => M.flow c0R p.2 p.1
  have hφ : Continuous φ := by
    have e : φ = (fun p : ℝ × E × RelaxedControl U => M.flow p.2.2 p.2.1 p.1) ∘
        (fun p : ℝ × E => (max p.1 0, p.2, c0R)) := by
      funext p
      simp only [Function.comp, φ]
      rcases le_total 0 p.1 with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, M.flow_nonpos _ _ _ h, M.flow_nonpos _ _ _ le_rfl]
    rw [e]
    refine hcc.flow_continuous.comp_continuous ?_ ?_
    · exact ((continuous_fst (X := ℝ) (Y := E)).max continuous_const).prodMk
        (continuous_snd.prodMk continuous_const)
    · intro p
      exact (le_max_right p.1 0 : (0:ℝ) ≤ max p.1 0)
  set G := Gv M.toJumpModel J with hGdef
  have hGu : UpperSemicontinuous G := usc_Gv M.toJumpModel b hcc J hJ hJu
  let g : (ℝ × E) × U → EReal := fun q => G (φ q.1, q.2)
  have hg : UpperSemicontinuous g :=
    hGu.comp ((hφ.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨f0, hf0m, hf0⟩ := exists_measurable_argmax g hg
  let f : DecisionRule E U := ⟨f0, hf0m⟩
  refine ⟨f, fun x => ?_⟩
  obtain ⟨cv, hcv0, hcv⟩ := hJ.2.2
  have hJle : ∀ x, J x ≤ ((cv * b x : ℝ) : EReal) := fun x => le_trans le_sup_left (hcv x)
  obtain ⟨c, -, hGle⟩ := Gv_le M.toJumpModel b hb J cv hcv0 hJle
  have hGm : Measurable G := measurable_Gv M.toJumpModel J hJ.1
  have hL : ∀ α : RelaxedControl U, M.relaxedStage.L J x α =
      erealIntegral (timeMeas M.toJumpModel) fun t =>
        erealIntegral (α.1 t) fun u => G (M.flow α x t, u) := by
    intro α
    rw [L_eq_occ M.toJumpModel b hb J hJ.1 cv hJle x α,
      erealIntegral_occupation M.toJumpModel b hb G hGm c hGle x α]
  have hflow : ∀ α : RelaxedControl U, ∀ t, M.flow α x t = φ (t, x) := by
    intro α t
    rw [Un.flow_relaxed_eq M hunc u0 α x]
  have key : ∀ α : RelaxedControl U, M.relaxedStage.L J x α ≤
      erealIntegral (timeMeas M.toJumpModel) fun t => G (φ (t, x), f0 (t, x)) := by
    intro α
    haveI := α.2
    rw [hL α]
    apply Un.erealIntegral_mono
    intro t
    apply Un.erealIntegral_le_const (α.1 t)
    intro u
    rw [hflow α t]
    have h1 : g ((t, x), u) ≤ ⨆ u', g ((t, x), u') := le_iSup (fun u' => g ((t, x), u')) u
    rw [← hf0 (t, x)] at h1
    exact h1
  have hR : M.relaxedStage.L J x (f.control x).toRelaxed =
      erealIntegral (timeMeas M.toJumpModel) fun t => G (φ (t, x), f0 (t, x)) := by
    rw [hL]
    congr 1
    funext t
    rw [hflow]
    simp only [ControlFn.toRelaxed, DecisionRule.control, Kernel.deterministic_apply]
    rw [Un.erealIntegral_dirac]
  refine (hJT x).le.trans ?_
  unfold StageModel.T
  exact iSup_le fun α => (key α).trans hR.symm.le
end BauerleRiederMDP.PDMDP.PD


open MeasureTheory ProbabilityTheory Filter Topology
open BauerleRiederMDP.PDMDP
open MDPFinance.PDMDP (erealIntegral IBbPlus)

theorem solution {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} {U : Type*}
    [TopologicalSpace U] [TopologicalSpace.MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
    [Nonempty U] (M : Model E U) (b : E → ℝ) (hb_cont : Continuous b)
    (hb : M.IsUpperBounding b) (hcc : M.ContinuityCompactness b)
    (hunc : M.UncontrolledFlow) (J : E → EReal) (hJ : J ∈ IBbPlus b)
    (hJu : UpperSemicontinuous J) (hJT : ∀ x, J x = M.relaxedStage.T J x) :
    ∃ f : DecisionRule E U, ∀ x, J x ≤ M.stage.L J x (f.control x) := by
  apply BauerleRiederMDP.PDMDP.PD.uncontrolled_maximizer_core <;> assumption
