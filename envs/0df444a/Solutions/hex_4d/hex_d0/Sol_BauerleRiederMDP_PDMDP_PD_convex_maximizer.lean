-- Prove2me | solution 1 for BauerleRiederMDP.PDMDP.PD.convex_maximizer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:54:00.178234+00:00
-- url     : https://prove2.me/submissions/5b5143c8-efee-443d-9c0d-e9421cdc09f1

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

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open MeasureTheory ProbabilityTheory Filter Topology
open MDPFinance.PDMDP (erealIntegral)
namespace BauerleRiederMDP.PDMDP.PD.By
structure Quant (U : Type*) [MeasurableSpace U] where
  n : ℕ
  c : Fin n → U
  idx : U → Fin n
  meas : Measurable idx
section quant
variable {U : Type*} [MeasurableSpace U]
def Quant.q (Q : Quant U) (u : U) : U := Q.c (Q.idx u)
noncomputable def Quant.w (Q : Quant U) (μ : Measure U) : Fin Q.n → ℝ :=
  fun i => μ.real (Q.idx ⁻¹' {i})
theorem Quant.w_eq (Q : Quant U) (μ : Measure U) (i : Fin Q.n) :
    Q.w μ i = (μ.map Q.idx).real {i} := by
  rw [Quant.w, map_measureReal_apply Q.meas (measurableSet_singleton i)]
theorem Quant.w_nonneg (Q : Quant U) (μ : Measure U) (i : Fin Q.n) : 0 ≤ Q.w μ i :=
  measureReal_nonneg
theorem Quant.sum_w (Q : Quant U) (μ : Measure U) [IsProbabilityMeasure μ] :
    ∑ i, Q.w μ i = 1 := by
  have : IsProbabilityMeasure (μ.map Q.idx) := Measure.isProbabilityMeasure_map Q.meas.aemeasurable
  simp only [Q.w_eq]
  rw [sum_measureReal_singleton]
  simp
theorem Quant.integral_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Q : Quant U) (μ : Measure U) [IsFiniteMeasure μ] (h : Fin Q.n → F) :
    ∫ u, h (Q.idx u) ∂μ = ∑ i, Q.w μ i • h i := by
  rw [← integral_map Q.meas.aemeasurable
    (StronglyMeasurable.of_discrete (f := h)).aestronglyMeasurable]
  rw [integral_fintype (Integrable.of_finite)]
  simp only [Q.w_eq]
end quant
section metric
variable {U : Type*} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
theorem exists_quant [Nonempty U] (G : U → EReal) (hG : UpperSemicontinuous G) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ Q : Quant U, (∀ u, dist (Q.q u) u ≤ δ) ∧ ∀ u, G u ≤ G (Q.q u) := by
  classical
  obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := U))
    (half_pos hδ)
  set T := htf.toFinset with hT
  set n := T.card
  let c0 : Fin n → U := fun i => (T.equivFin.symm i : U)
  have hcov' : ∀ u, ∃ i : Fin n, dist u (c0 i) ≤ δ / 2 := by
    intro u
    have hu := hcov (Set.mem_univ u)
    simp only [Set.mem_iUnion, Metric.mem_ball] at hu
    obtain ⟨x, hx, hux⟩ := hu
    have hxT : x ∈ T := by rw [hT]; exact htf.mem_toFinset.2 hx
    refine ⟨T.equivFin ⟨x, hxT⟩, ?_⟩
    simp only [c0, Equiv.symm_apply_apply]
    exact hux.le
  have hmax : ∀ i : Fin n, ∃ m ∈ Metric.closedBall (c0 i) (δ / 2),
      IsMaxOn G (Metric.closedBall (c0 i) (δ / 2)) m := fun i =>
    UpperSemicontinuousOn.exists_isMaxOn ⟨c0 i, Metric.mem_closedBall_self (half_pos hδ).le⟩
      (Metric.isClosed_closedBall.isCompact) (hG.upperSemicontinuousOn _)
  choose m hmK hmM using hmax
  let p : U → ℕ → Prop := fun u k => ∃ hk : k < n, dist u (c0 ⟨k, hk⟩) ≤ δ / 2
  have hp : ∀ u, ∃ k, p u k := fun u => by
    obtain ⟨i, hi⟩ := hcov' u
    exact ⟨i.1, i.2, hi⟩
  have hpm : ∀ k, MeasurableSet {u | p u k} := by
    intro k
    by_cases hk : k < n
    · have : {u | p u k} = Metric.closedBall (c0 ⟨k, hk⟩) (δ / 2) := by
        ext u; simp [p, hk, Metric.mem_closedBall]
      rw [this]; exact Metric.isClosed_closedBall.measurableSet
    · have : {u | p u k} = ∅ := by ext u; simp [p, hk]
      rw [this]; exact MeasurableSet.empty
  have hfm : Measurable fun u => Nat.find (hp u) := measurable_find hp hpm
  let idx : U → Fin n := fun u => ⟨Nat.find (hp u), (Nat.find_spec (hp u)).1⟩
  have hidx : Measurable idx := by
    apply measurable_to_countable'
    intro i
    have : idx ⁻¹' {i} = (fun u => Nat.find (hp u)) ⁻¹' {i.1} := by
      ext u; simp [idx, Fin.ext_iff]
    rw [this]; exact hfm (measurableSet_singleton _)
  have hidxK : ∀ u, dist u (c0 (idx u)) ≤ δ / 2 := fun u => (Nat.find_spec (hp u)).2
  refine ⟨⟨n, m, idx, hidx⟩, fun u => ?_, fun u => ?_⟩
  · show dist (m (idx u)) u ≤ δ
    have h1 := hmK (idx u)
    rw [Metric.mem_closedBall] at h1
    calc dist (m (idx u)) u ≤ dist (m (idx u)) (c0 (idx u)) + dist (c0 (idx u)) u :=
          dist_triangle _ _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add h1 (by rw [dist_comm]; exact hidxK u)
      _ = δ := by ring
  · show G u ≤ G (m (idx u))
    exact hmM (idx u) (by rw [Metric.mem_closedBall]; exact hidxK u)
theorem tendsto_integral_quant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (h : U → F) (hh : Continuous h) (Qk : ℕ → Quant U)
    (hQ : ∀ k u, dist ((Qk k).q u) u ≤ 1 / ((k : ℝ) + 1)) (μ : Measure U)
    [IsProbabilityMeasure μ] :
    Tendsto (fun k => ∫ u, h ((Qk k).q u) ∂μ) atTop (𝓝 (∫ u, h u ∂μ)) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  have hint : Integrable h μ :=
    Integrable.of_bound hh.aestronglyMeasurable C (Eventually.of_forall fun x => hC x trivial)
  have hintq : ∀ k, Integrable (fun u => h ((Qk k).q u)) μ := by
    intro k
    refine Integrable.of_bound ?_ C (Eventually.of_forall fun x => hC _ trivial)
    exact ((StronglyMeasurable.of_discrete (f := fun i => h ((Qk k).c i))).comp_measurable
      (Qk k).meas).aestronglyMeasurable
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδh⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hh) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_eq_norm, ← integral_sub (hintq k) hint]
  have hb : ∀ u, ‖h ((Qk k).q u) - h u‖ ≤ ε / 2 := by
    intro u
    rw [← dist_eq_norm]
    refine (hδh ?_).le
    calc dist ((Qk k).q u) u ≤ 1 / ((k : ℝ) + 1) := hQ k u
      _ ≤ 1 / ((N : ℝ) + 1) := by
          gcongr
      _ < δ := hN
  calc ‖∫ u, (h ((Qk k).q u) - h u) ∂μ‖ ≤ ε / 2 * μ.real Set.univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall hb)
    _ = ε / 2 := by simp
    _ < ε := half_lt_self hε
end metric
section vec
variable {U V : Type*} [TopologicalSpace U] [Nonempty U] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
  [T2Space V]
noncomputable def qpt (ι : U → V) {n : ℕ} (c : Fin n → U) (p : Fin n → ℝ) : U := by
  classical
  exact if h : ∃ w, ι w = ∑ i, p i • ι (c i) then h.choose else Classical.arbitrary U
theorem qpt_spec (ι : U → V) (hconv : Convex ℝ (Set.range ι)) {n : ℕ} (c : Fin n → U)
    (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ι (qpt ι c p) = ∑ i, p i • ι (c i) := by
  have h : ∃ w, ι w = ∑ i, p i • ι (c i) :=
    hconv.sum_mem (fun i _ => hp0 i) hp1 (fun i _ => Set.mem_range_self (c i))
  unfold qpt
  rw [dif_pos h]
  exact h.choose_spec
theorem continuous_qpt (ι : U → V) (hι : Topology.IsEmbedding ι)
    (hconv : Convex ℝ (Set.range ι)) {n : ℕ} (c : Fin n → U) :
    Continuous fun p : {p : Fin n → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} => qpt ι c p.1 := by
  rw [hι.continuous_iff]
  have : (ι ∘ fun p : {p : Fin n → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} => qpt ι c p.1) =
      fun p => ∑ i, p.1 i • ι (c i) := by
    funext p
    exact qpt_spec ι hconv c p.1 p.2.1 p.2.2
  rw [this]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
theorem eq_of_dual_eq (ι : U → V) (hι : Topology.IsEmbedding ι) {w w' : U}
    (h : ∀ ℓ : StrongDual ℝ V, ℓ (ι w) = ℓ (ι w')) : w = w' := by
  by_contra hne
  have : ι w - ι w' ≠ 0 := sub_ne_zero.2 (fun h' => hne (hι.injective h'))
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) this
  exact hℓ (by rw [map_sub, h ℓ, sub_self])
theorem exists_tendsto_of_dual [CompactSpace U] [TopologicalSpace.MetrizableSpace U]
    (ι : U → V) (hι : Topology.IsEmbedding ι) (b : ℕ → U) (L : StrongDual ℝ V → ℝ)
    (H : ∀ ℓ : StrongDual ℝ V, Tendsto (fun k => ℓ (ι (b k))) atTop (𝓝 (L ℓ))) :
    ∃ w, (∀ ℓ : StrongDual ℝ V, ℓ (ι w) = L ℓ) ∧ Tendsto b atTop (𝓝 w) := by
  have key : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ w, Tendsto (b ∘ φ) atTop (𝓝 w) →
      ∀ ℓ : StrongDual ℝ V, ℓ (ι w) = L ℓ := by
    intro φ hφ w hw ℓ
    have h1 : Tendsto (fun k => ℓ (ι (b (φ k)))) atTop (𝓝 (ℓ (ι w))) :=
      ((ℓ.continuous.comp hι.continuous).tendsto w).comp hw
    exact tendsto_nhds_unique h1 ((H ℓ).comp hφ)
  obtain ⟨w, -, φ, hφ, hw⟩ := isCompact_univ.tendsto_subseq (x := b) (fun n => Set.mem_univ _)
  have hwL := key φ hφ.tendsto_atTop w hw
  refine ⟨w, hwL, ?_⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨w', -, ψ, hψ, hw'⟩ :=
    isCompact_univ.tendsto_subseq (x := fun k => b (ns k)) (fun n => Set.mem_univ _)
  have hw'L := key (ns ∘ ψ) (hns.comp hψ.tendsto_atTop) w' hw'
  have : w' = w := eq_of_dual_eq ι hι fun ℓ => (hw'L ℓ).trans (hwL ℓ).symm
  subst this
  exact ⟨ψ, hw'⟩
theorem split_comb (ι : U → V) (hconv : Convex ℝ (Set.range ι)) {n : ℕ} (c : Fin n → U)
    (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (s : Finset (Fin n)) (hS : 0 < ∑ i ∈ s, p i) :
    ∃ w' : U, ι w' = ∑ i ∈ s, (p i / ∑ j ∈ s, p j) • ι (c i) ∧
      ∑ i ∈ s, p i • ι (c i) = (∑ j ∈ s, p j) • ι w' := by
  have hmem : ∑ i ∈ s, (p i / ∑ j ∈ s, p j) • ι (c i) ∈ Set.range ι := by
    refine hconv.sum_mem (fun i _ => div_nonneg (hp0 i) hS.le) ?_
      (fun i _ => Set.mem_range_self (c i))
    rw [← Finset.sum_div, div_self hS.ne']
  obtain ⟨w', hw'⟩ := hmem
  refine ⟨w', hw', ?_⟩
  rw [hw', Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, mul_div_cancel₀ _ hS.ne']
theorem finite_affine (ι : U → V) (hι : Topology.IsEmbedding ι) (hconv : Convex ℝ (Set.range ι))
    {F : Type*} [AddCommGroup F] [Module ℝ F] (h : U → F)
    (haff : ∀ (u v w : U) (a c : ℝ), 0 ≤ a → 0 ≤ c → a + c = 1 →
      ι w = a • ι u + c • ι v → h w = a • h u + c • h v)
    {n : ℕ} (c : Fin n → U) :
    ∀ (s : Finset (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) → ∀ (w : U), ∑ i ∈ s, p i = 1 →
      ι w = ∑ i ∈ s, p i • ι (c i) → h w = ∑ i ∈ s, p i • h (c i) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => intro p _ w h1; simp at h1
  | insert j s hj ih =>
    intro p hp0 w h1 hw
    rw [Finset.sum_insert hj] at h1 hw ⊢
    by_cases hS : ∑ i ∈ s, p i = 0
    · have hz : ∀ i ∈ s, p i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp0 i).1 hS
      have hpj : p j = 1 := by linarith
      have e1 : ∑ i ∈ s, p i • ι (c i) = 0 := Finset.sum_eq_zero fun i hi => by simp [hz i hi]
      have e2 : ∑ i ∈ s, p i • h (c i) = 0 := Finset.sum_eq_zero fun i hi => by simp [hz i hi]
      rw [e1, hpj, one_smul, add_zero] at hw
      rw [e2, hpj, one_smul, add_zero, hι.injective hw]
    · have hSpos : 0 < ∑ i ∈ s, p i :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hp0 i) (Ne.symm hS)
      obtain ⟨w', hw', hsplit⟩ := split_comb ι hconv c p hp0 s hSpos
      have ih' := ih (fun i => p i / ∑ j ∈ s, p j) (fun i => div_nonneg (hp0 i) hSpos.le) w'
        (by rw [← Finset.sum_div, div_self hS]) hw'
      rw [hsplit] at hw
      rw [haff (c j) w' w (p j) (∑ i ∈ s, p i) (hp0 j) hSpos.le h1 hw, ih', Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ hS]
theorem finite_concave (ι : U → V) (hι : Topology.IsEmbedding ι)
    (hconv : Convex ℝ (Set.range ι)) (G : U → EReal) (hGtop : ∀ u, G u ≠ ⊤)
    (hconc : ∀ (u v w : U) (a c : ℝ), 0 ≤ a → 0 ≤ c → a + c = 1 →
      ι w = a • ι u + c • ι v → (a : EReal) * G u + (c : EReal) * G v ≤ G w)
    {n : ℕ} (c : Fin n → U) (g : Fin n → ℝ) :
    ∀ (s : Finset (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) → ∀ (w : U),
      (∀ i ∈ s, G (c i) = g i) → ∑ i ∈ s, p i = 1 →
      ι w = ∑ i ∈ s, p i • ι (c i) → ((∑ i ∈ s, p i * g i : ℝ) : EReal) ≤ G w := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => intro p _ w _ h1; simp at h1
  | insert j s hj ih =>
    intro p hp0 w hg h1 hw
    rw [Finset.sum_insert hj] at h1 hw ⊢
    by_cases hS : ∑ i ∈ s, p i = 0
    · have hz : ∀ i ∈ s, p i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp0 i).1 hS
      have hpj : p j = 1 := by linarith
      have e1 : ∑ i ∈ s, p i • ι (c i) = 0 := Finset.sum_eq_zero fun i hi => by simp [hz i hi]
      have e2 : ∑ i ∈ s, p i * g i = 0 := Finset.sum_eq_zero fun i hi => by simp [hz i hi]
      rw [e1, hpj, one_smul, add_zero] at hw
      rw [e2, hpj, one_mul, add_zero, hι.injective hw, hg j (Finset.mem_insert_self j s)]
    · have hSpos : 0 < ∑ i ∈ s, p i :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hp0 i) (Ne.symm hS)
      obtain ⟨w', hw', hsplit⟩ := split_comb ι hconv c p hp0 s hSpos
      have ih' := ih (fun i => p i / ∑ j ∈ s, p j) (fun i => div_nonneg (hp0 i) hSpos.le) w'
        (fun i hi => hg i (Finset.mem_insert_of_mem hi))
        (by rw [← Finset.sum_div, div_self hS]) hw'
      rw [hsplit] at hw
      have hc := hconc (c j) w' w (p j) (∑ i ∈ s, p i) (hp0 j) hSpos.le h1 hw
      rw [hg j (Finset.mem_insert_self j s)] at hc
      have hne_bot : G w' ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) ih'
      obtain ⟨y, hy⟩ : ∃ y : ℝ, G w' = y :=
        ⟨(G w').toReal, (EReal.coe_toReal (hGtop w') hne_bot).symm⟩
      rw [hy] at hc ih'
      have hyle : ∑ i ∈ s, p i / (∑ j ∈ s, p j) * g i ≤ y := EReal.coe_le_coe_iff.1 ih'
      refine le_trans ?_ hc
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have : ∑ i ∈ s, p i * g i = (∑ j ∈ s, p j) * ∑ i ∈ s, p i / (∑ j ∈ s, p j) * g i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp
      rw [this]
      have := mul_le_mul_of_nonneg_left hyle hSpos.le
      linarith
end vec
section ereal
variable {α : Type*} [MeasurableSpace α]
theorem erealIntegral_mono (μ : Measure α) {f g : α → EReal} (h : ∀ x, f x ≤ g x) :
    erealIntegral μ f ≤ erealIntegral μ g := by
  unfold erealIntegral
  refine add_le_add ?_ (EReal.neg_le_neg_iff.2 ?_)
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono fun x =>
      EReal.toENNReal_le_toENNReal (sup_le_sup_right (h x) 0))
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono fun x =>
      EReal.toENNReal_le_toENNReal (sup_le_sup_right (EReal.neg_le_neg_iff.2 (h x)) 0))
theorem erealIntegral_congr_ae (μ : Measure α) {f g : α → EReal} (h : f =ᵐ[μ] g) :
    erealIntegral μ f = erealIntegral μ g := by
  unfold erealIntegral
  have e1 : ∫⁻ x, (f x ⊔ 0).toENNReal ∂μ = ∫⁻ x, (g x ⊔ 0).toENNReal ∂μ :=
    lintegral_congr_ae (h.mono fun x hx => by simp only [hx])
  have e2 : ∫⁻ x, ((-f x) ⊔ 0).toENNReal ∂μ = ∫⁻ x, ((-g x) ⊔ 0).toENNReal ∂μ :=
    lintegral_congr_ae (h.mono fun x hx => by simp only [hx])
  rw [e1, e2]
theorem erealIntegral_coe (μ : Measure α) (f : α → ℝ) (hf : Integrable f μ) :
    erealIntegral μ (fun x => ((f x : ℝ) : EReal)) = ((∫ x, f x ∂μ : ℝ) : EReal) := by
  unfold erealIntegral
  have hr : ∀ r : ℝ, (((r : ℝ) : EReal) ⊔ 0).toENNReal = ENNReal.ofReal r := by
    intro r
    rcases le_total r 0 with hx | hx
    · rw [sup_eq_right.2 (EReal.coe_nonpos.2 hx), EReal.toENNReal_zero,
        ENNReal.ofReal_of_nonpos hx]
    · rw [sup_eq_left.2 (EReal.coe_nonneg.2 hx), EReal.real_coe_toENNReal]
  have h1 : ∀ x, (((f x : ℝ) : EReal) ⊔ 0).toENNReal = ENNReal.ofReal (f x) := fun x => hr _
  have h2 : ∀ x, ((-((f x : ℝ) : EReal)) ⊔ 0).toENNReal = ENNReal.ofReal (-f x) := by
    intro x
    rw [← EReal.coe_neg]
    exact hr _
  simp only [h1, h2]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  have hA : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top hf.2.ne (lintegral_mono fun x => Real.ofReal_le_enorm _)
  have hB : ∫⁻ x, ENNReal.ofReal (-f x) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top hf.2.ne (lintegral_mono fun x => by
      rw [← enorm_neg (f x)]; exact Real.ofReal_le_enorm _)
  rw [← EReal.coe_ennreal_toReal hA, ← EReal.coe_ennreal_toReal hB, ← EReal.coe_neg,
    ← EReal.coe_add, sub_eq_add_neg]
end ereal
theorem erealIntegral_quant {U : Type*} [MeasurableSpace U] (Q : Quant U) (μ : Measure U)
    (F : Fin Q.n → EReal) :
    erealIntegral μ (fun u => F (Q.idx u)) = erealIntegral (μ.map Q.idx) F := by
  unfold erealIntegral
  rw [lintegral_map (Measurable.of_discrete) Q.meas, lintegral_map (Measurable.of_discrete) Q.meas]
theorem erealIntegral_fin_bot {n : ℕ} (ν : Measure (Fin n)) [IsFiniteMeasure ν]
    (F : Fin n → EReal) (hF : ∀ i, F i ≠ ⊤) (i : Fin n) (hi : ν {i} ≠ 0) (hbot : F i = ⊥) :
    erealIntegral ν F = ⊥ := by
  unfold erealIntegral
  have hneg : ∫⁻ x, ((-F x) ⊔ 0).toENNReal ∂ν = ⊤ := by
    rw [lintegral_fintype]
    refine eq_top_iff.2 (le_trans ?_ (Finset.single_le_sum (fun j _ => bot_le)
      (Finset.mem_univ i)))
    rw [hbot, EReal.neg_bot]
    simp [ENNReal.top_mul hi]
  have hpos : ∫⁻ x, (F x ⊔ 0).toENNReal ∂ν ≠ ⊤ := by
    rw [lintegral_fintype]
    refine ENNReal.sum_ne_top.2 fun j _ => ENNReal.mul_ne_top ?_ (measure_ne_top ν _)
    exact EReal.toENNReal_ne_top_iff.2 (by
      rcases le_total (F j) 0 with h | h
      · rw [sup_eq_right.2 h]; exact EReal.zero_ne_top
      · rw [sup_eq_left.2 h]; exact hF j)
  rw [hneg, EReal.coe_ennreal_top, EReal.neg_top]
  exact EReal.add_bot _
end BauerleRiederMDP.PDMDP.PD.By
namespace BauerleRiederMDP.PDMDP.PD
variable {U V : Type*} [TopologicalSpace U] [CompactSpace U] [TopologicalSpace.MetrizableSpace U]
  [MeasurableSpace U] [BorelSpace U] [Nonempty U] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
  [T2Space V]
noncomputable def bary (ι : U → V) (ρ : Measure U) : U := by
  classical
  exact if h : ∃ w : U, ∀ ℓ : StrongDual ℝ V, ℓ (ι w) = ∫ u, ℓ (ι u) ∂ρ then h.choose
    else Classical.arbitrary U
namespace By
theorem bary_spec (ι : U → V) (ρ : Measure U)
    (h : ∃ w : U, ∀ ℓ : StrongDual ℝ V, ℓ (ι w) = ∫ u, ℓ (ι u) ∂ρ) :
    ∀ ℓ : StrongDual ℝ V, ℓ (ι (bary ι ρ)) = ∫ u, ℓ (ι u) ∂ρ := by
  unfold bary
  rw [dif_pos h]
  exact h.choose_spec
theorem tendsto_qpt_bary (ι : U → V) (hι : Topology.IsEmbedding ι)
    (hconv : Convex ℝ (Set.range ι)) (ρ : Measure U) [IsProbabilityMeasure ρ]
    (Qk : ℕ → Quant U)
    (hQ : letI := TopologicalSpace.metrizableSpaceMetric U;
      ∀ k u, dist ((Qk k).q u) u ≤ 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k => qpt ι (Qk k).c ((Qk k).w ρ)) atTop (𝓝 (bary ι ρ)) ∧
      ∀ ℓ : StrongDual ℝ V, ℓ (ι (bary ι ρ)) = ∫ u, ℓ (ι u) ∂ρ := by
  letI := TopologicalSpace.metrizableSpaceMetric U
  have H : ∀ ℓ : StrongDual ℝ V, Tendsto (fun k => ℓ (ι (qpt ι (Qk k).c ((Qk k).w ρ)))) atTop
      (𝓝 (∫ u, ℓ (ι u) ∂ρ)) := by
    intro ℓ
    have e : ∀ k, ℓ (ι (qpt ι (Qk k).c ((Qk k).w ρ))) = ∫ u, ℓ (ι ((Qk k).q u)) ∂ρ := by
      intro k
      rw [qpt_spec ι hconv _ _ ((Qk k).w_nonneg ρ) ((Qk k).sum_w ρ), map_sum]
      have hi := Quant.integral_comp (Qk k) ρ (fun i => ℓ (ι ((Qk k).c i)))
      try simp only at hi
      simp only [Quant.q]
      rw [hi]
      simp [map_smul]
    simp only [e]
    exact tendsto_integral_quant (fun u => ℓ (ι u)) (ℓ.continuous.comp hι.continuous) Qk hQ ρ
  obtain ⟨w, hw, hlim⟩ := exists_tendsto_of_dual ι hι _ _ H
  have hb := bary_spec ι ρ ⟨w, hw⟩
  have : bary ι ρ = w := eq_of_dual_eq ι hι fun ℓ => (hb ℓ).trans (hw ℓ).symm
  rw [this]
  exact ⟨hlim, hw⟩
theorem exists_quant_seq (G : U → EReal) (hG : UpperSemicontinuous G) :
    ∃ Qk : ℕ → Quant U, (letI := TopologicalSpace.metrizableSpaceMetric U;
      ∀ k u, dist ((Qk k).q u) u ≤ 1 / ((k : ℝ) + 1)) ∧ ∀ k u, G u ≤ G ((Qk k).q u) := by
  letI := TopologicalSpace.metrizableSpaceMetric U
  have := fun k : ℕ => exists_quant G hG (δ := 1 / ((k : ℝ) + 1)) (by positivity)
  choose Qk h1 h2 using this
  exact ⟨Qk, h1, h2⟩
end By
open By in
theorem measurable_bary (ι : U → V) (hι : Topology.IsEmbedding ι) (hconv : Convex ℝ (Set.range ι))
    {T : Type*} [MeasurableSpace T] (κ : Kernel T U) [IsMarkovKernel κ] :
    Measurable fun t => bary ι (κ t) := by
  obtain ⟨Qk, hQ, -⟩ := exists_quant_seq (U := U) (fun _ => (0 : EReal)) upperSemicontinuous_const
  refine measurable_of_tendsto_metrizable (f := fun k t => qpt ι (Qk k).c ((Qk k).w (κ t)))
    (fun k => ?_) (tendsto_pi_nhds.2 fun t => (tendsto_qpt_bary ι hι hconv (κ t) Qk hQ).1)
  have hw : Measurable fun t => (Qk k).w (κ t) :=
    measurable_pi_lambda _ fun i =>
      (κ.measurable_coe ((Qk k).meas (measurableSet_singleton i))).ennreal_toReal
  have hsub : Measurable fun t =>
      (⟨(Qk k).w (κ t), (Qk k).w_nonneg (κ t), (Qk k).sum_w (κ t)⟩ :
        {p : Fin (Qk k).n → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}) :=
    hw.subtype_mk
  exact (continuous_qpt ι hι hconv (Qk k).c).measurable.comp hsub
open By in
theorem bary_affine (ι : U → V) (hι : Topology.IsEmbedding ι) (hconv : Convex ℝ (Set.range ι))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (h : U → F)
    (hh : Continuous h)
    (haff : ∀ (u v w : U) (a c : ℝ), 0 ≤ a → 0 ≤ c → a + c = 1 →
      ι w = a • ι u + c • ι v → h w = a • h u + c • h v)
    (ρ : Measure U) [IsProbabilityMeasure ρ] :
    h (bary ι ρ) = ∫ u, h u ∂ρ := by
  obtain ⟨Qk, hQ, -⟩ := exists_quant_seq (U := U) (fun _ => (0 : EReal)) upperSemicontinuous_const
  have h1 := (hh.tendsto _).comp (tendsto_qpt_bary ι hι hconv ρ Qk hQ).1
  have e : ∀ k, h (qpt ι (Qk k).c ((Qk k).w ρ)) = ∫ u, h ((Qk k).q u) ∂ρ := by
    intro k
    rw [finite_affine ι hι hconv h haff (Qk k).c Finset.univ ((Qk k).w ρ) ((Qk k).w_nonneg ρ) _
      ((Qk k).sum_w ρ) (qpt_spec ι hconv _ _ ((Qk k).w_nonneg ρ) ((Qk k).sum_w ρ))]
    have hi := Quant.integral_comp (Qk k) ρ (fun i => h ((Qk k).c i))
    try simp only at hi
    simp only [Quant.q]
    rw [hi]
  have h2 : Tendsto (fun k => h (qpt ι (Qk k).c ((Qk k).w ρ))) atTop (𝓝 (∫ u, h u ∂ρ)) := by
    simp only [e]
    letI := TopologicalSpace.metrizableSpaceMetric U
    exact tendsto_integral_quant h hh Qk hQ ρ
  exact tendsto_nhds_unique h1 h2
open By in
theorem bary_jensen (ι : U → V) (hι : Topology.IsEmbedding ι) (hconv : Convex ℝ (Set.range ι))
    (G : U → EReal) (hG : UpperSemicontinuous G) (hGtop : ∀ u, G u ≠ ⊤)
    (hconc : ∀ (u v w : U) (a c : ℝ), 0 ≤ a → 0 ≤ c → a + c = 1 →
      ι w = a • ι u + c • ι v → (a : EReal) * G u + (c : EReal) * G v ≤ G w)
    (ρ : Measure U) [IsProbabilityMeasure ρ] :
    erealIntegral ρ G ≤ G (bary ι ρ) := by
  classical
  obtain ⟨Qk, hQ, hGQ⟩ := exists_quant_seq (U := U) G hG
  have key : ∀ k, erealIntegral ρ G ≤ G (qpt ι (Qk k).c ((Qk k).w ρ)) := by
    intro k
    set Q := Qk k with hQdef
    set ν := ρ.map Q.idx with hν
    have hw0 : ∀ i, ν {i} = 0 → Q.w ρ i = 0 := by
      intro i hi
      rw [Q.w_eq, measureReal_def, hi, ENNReal.toReal_zero]
    have step : erealIntegral ρ G ≤ erealIntegral ν (fun i => G (Q.c i)) := by
      rw [hν, ← erealIntegral_quant Q ρ (fun i => G (Q.c i))]
      exact erealIntegral_mono ρ (hGQ k)
    refine le_trans step ?_
    by_cases hA : ∃ i, ν {i} ≠ 0 ∧ G (Q.c i) = ⊥
    · obtain ⟨i, hi, hbot⟩ := hA
      rw [erealIntegral_fin_bot ν _ (fun j => hGtop _) i hi hbot]
      exact bot_le
    · push Not at hA
      let g : Fin Q.n → ℝ := fun i => (G (Q.c i)).toReal
      let g' : Fin Q.n → ℝ := fun i => if ν {i} ≠ 0 then g i else 0
      have hae : (fun i => G (Q.c i)) =ᵐ[ν] fun i => ((g' i : ℝ) : EReal) := by
        rw [Filter.EventuallyEq, ae_iff_of_countable]
        intro i hi
        simp only [g', g, if_pos hi]
        exact (EReal.coe_toReal (hGtop _) (hA i hi)).symm
      rw [erealIntegral_congr_ae ν hae, erealIntegral_coe ν g' Integrable.of_finite,
        integral_fintype Integrable.of_finite]
      set S := Finset.univ.filter (fun i => ν {i} ≠ 0) with hS
      have hsum1 : ∑ i, ν.real {i} • g' i = ∑ i ∈ S, Q.w ρ i * g i := by
        rw [hS, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : ν {i} ≠ 0
        · simp only [g', if_pos hi, smul_eq_mul, Q.w_eq]
          rfl
        · push Not at hi
          simp [g', hi, measureReal_def]
      have hwS : ∑ i ∈ S, Q.w ρ i = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hw0 i (by
          by_contra h; exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)))]
        exact Q.sum_w ρ
      have hιS : ι (qpt ι Q.c (Q.w ρ)) = ∑ i ∈ S, Q.w ρ i • ι (Q.c i) := by
        rw [qpt_spec ι hconv _ _ (Q.w_nonneg ρ) (Q.sum_w ρ),
          Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
            rw [hw0 i (by
              by_contra h; exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)), zero_smul])]
      rw [hsum1]
      refine finite_concave ι hι hconv G hGtop hconc Q.c g S (Q.w ρ) (Q.w_nonneg ρ) _
        (fun i hi => ?_) hwS hιS
      have hi' : ν {i} ≠ 0 := (Finset.mem_filter.1 hi).2
      exact (EReal.coe_toReal (hGtop _) (hA i hi')).symm
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  have hev := (tendsto_qpt_bary ι hι hconv ρ Qk hQ).1.eventually (hG (bary ι ρ) c hc1)
  obtain ⟨k, hk⟩ := hev.exists
  exact absurd (lt_of_le_of_lt (key k) hk) (not_lt.2 hc2.le)
end BauerleRiederMDP.PDMDP.PD

open MeasureTheory ProbabilityTheory Filter Topology
open MDPFinance.PDMDP (erealIntegral IBbPlus)
namespace BauerleRiederMDP.PDMDP.PD.Cv
theorem erealIntegral_mono' {X : Type*} [MeasurableSpace X] (μ : Measure X) {v w : X → EReal}
    (h : ∀ x, v x ≤ w x) : erealIntegral μ v ≤ erealIntegral μ w := by
  unfold erealIntegral
  refine add_le_add ?_ ?_
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono fun x =>
      EReal.toENNReal_le_toENNReal (max_le_max (h x) le_rfl))
  · exact EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono fun x =>
      EReal.toENNReal_le_toENNReal (max_le_max (EReal.neg_le_neg_iff.2 (h x)) le_rfl)))
theorem ereal_split (a : EReal) :
    ((a ⊔ 0).toENNReal : EReal) + -((-a ⊔ 0).toENNReal : EReal) = a := by
  rw [EReal.coe_toENNReal (le_max_right _ _), EReal.coe_toENNReal (le_max_right _ _)]
  rcases le_total a 0 with h | h
  · rw [max_eq_right h, max_eq_left (EReal.neg_nonneg.2 h), neg_neg, zero_add]
  · rw [max_eq_left h, max_eq_right (EReal.neg_le_zero.2 h), neg_zero, add_zero]
theorem erealIntegral_dirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (a : X) (g : X → EReal) : erealIntegral (Measure.dirac a) g = g a := by
  unfold erealIntegral
  rw [lintegral_dirac, lintegral_dirac]
  exact ereal_split (g a)
end BauerleRiederMDP.PDMDP.PD.Cv
namespace BauerleRiederMDP.PDMDP.PD
theorem convex_maximizer_core {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace.MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
    [Nonempty U] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V] (ι : U → V)
    (M : Model E U) (b : E → ℝ) (hb_cont : Continuous b)
    (hb : M.IsUpperBounding b) (hcc : M.ContinuityCompactness b)
    (hconv : M.ConvexLinearConcave ι) (J : E → EReal) (hJ : J ∈ IBbPlus b)
    (hJu : UpperSemicontinuous J) (hJeq : ∀ x, M.JinfRelaxed x = J x)
    (frel : RelaxedDecisionRule E U) (hfrel : ∀ x, J x ≤ M.relaxedStage.L J x (frel.control x)) :
    ∃ f : DecisionRule E U, ∀ x, J x ≤ M.stage.L J x (f.control x) := by
  have := hcc.compact
  have := frel.2
  let f : DecisionRule E U :=
    ⟨fun p => bary ι (frel.1 p), measurable_bary ι hconv.embedding hconv.convex frel.1⟩
  refine ⟨f, fun x => ?_⟩
  show J x ≤ M.relaxedStage.L J x (f.control x).toRelaxed
  set α := frel.control x with hαdef
  set ᾱ := (f.control x).toRelaxed with hᾱdef
  have := α.2
  have hα_apply : ∀ s, α.1 s = frel.1 (s, x) := fun s => rfl
  have hᾱ_apply : ∀ s, ᾱ.1 s = Measure.dirac (bary ι (α.1 s)) := by
    intro s
    simp [hᾱdef, ControlFn.toRelaxed, DecisionRule.control, Kernel.deterministic_apply, f, hα_apply]
  have hdrift : ∀ (s : ℝ) (y : E), ∫ u, M.μ (y, u) ∂(α.1 s) = M.μ (y, bary ι (α.1 s)) := by
    intro s y
    exact (bary_affine ι hconv.embedding hconv.convex (fun u => M.μ (y, u))
      (hconv.drift_continuous y) (fun u v w a c ha hc hac hw => hconv.drift_affine y u v w a c ha hc hac hw)
      (α.1 s)).symm
  have hdirac : ∀ (s : ℝ) (y : E), ∫ u, M.μ (y, u) ∂(ᾱ.1 s) = ∫ u, M.μ (y, u) ∂(α.1 s) := by
    intro s y
    rw [hᾱ_apply, integral_dirac, hdrift]
  have hs := M.flow_solves α x
  have hsol : IsRelaxedSolution M.μ ᾱ x (M.flow α x) := by
    have heq : (fun s => ∫ u, M.μ (M.flow α x s, u) ∂(ᾱ.1 s)) =
        fun s => ∫ u, M.μ (M.flow α x s, u) ∂(α.1 s) := funext fun s => hdirac s _
    refine ⟨hs.continuous, hs.nonpos, ?_, ?_, ?_⟩
    · intro t _
      refine Filter.Eventually.of_forall fun s => ?_
      rw [hᾱ_apply]
      exact integrable_dirac (by simp)
    · intro t ht
      rw [heq]
      exact hs.intervalIntegrable t ht
    · intro t ht
      rw [heq]
      exact hs.solves t ht
  have hflow : M.flow α x = M.flow ᾱ x := (M.flow_unique ᾱ x _ hsol)
  obtain ⟨cv, hcv0, hcv⟩ := hJ.2.2
  have hJle : ∀ x, J x ≤ ((cv * b x : ℝ) : EReal) := fun x => le_trans le_sup_left (hcv x)
  obtain ⟨c, -, hGle⟩ := Gv_le M.toJumpModel b hb J cv hcv0 hJle
  have hGm := measurable_Gv M.toJumpModel J hJ.1
  have hGu := usc_Gv M.toJumpModel b hcc J hJ hJu
  have hJeq' : M.JinfRelaxed = J := funext hJeq
  refine (hfrel x).trans ?_
  rw [L_eq_occ M.toJumpModel b hb J hJ.1 cv hJle x α, L_eq_occ M.toJumpModel b hb J hJ.1 cv hJle x ᾱ,
    erealIntegral_occupation M.toJumpModel b hb _ hGm c hGle x α,
    erealIntegral_occupation M.toJumpModel b hb _ hGm c hGle x ᾱ]
  refine Cv.erealIntegral_mono' _ fun t => ?_
  rw [← hflow, hᾱ_apply t, Cv.erealIntegral_dirac]
  refine bary_jensen ι hconv.embedding hconv.convex (fun u => Gv M.toJumpModel J (M.flow α x t, u))
    (hGu.comp (continuous_const.prodMk continuous_id)) ?_ ?_ (α.1 t)
  · intro u
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (hGle _)
  · intro u v w a c' ha hc hac hw
    have := hconv.concave (M.flow α x t) u v w a c' ha hc hac hw
    rw [jumpObjective_eq_Gv, jumpObjective_eq_Gv, jumpObjective_eq_Gv, hJeq'] at this
    exact this
end BauerleRiederMDP.PDMDP.PD


open MeasureTheory ProbabilityTheory Filter Topology
open BauerleRiederMDP.PDMDP
open MDPFinance.PDMDP (erealIntegral IBbPlus)

theorem solution {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace.MetrizableSpace U] [MeasurableSpace U] [BorelSpace U]
    [Nonempty U] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V] (ι : U → V)
    (M : Model E U) (b : E → ℝ) (hb_cont : Continuous b)
    (hb : M.IsUpperBounding b) (hcc : M.ContinuityCompactness b)
    (hconv : M.ConvexLinearConcave ι) (J : E → EReal) (hJ : J ∈ IBbPlus b)
    (hJu : UpperSemicontinuous J) (hJeq : ∀ x, M.JinfRelaxed x = J x)
    (frel : RelaxedDecisionRule E U) (hfrel : ∀ x, J x ≤ M.relaxedStage.L J x (frel.control x)) :
    ∃ f : DecisionRule E U, ∀ x, J x ≤ M.stage.L J x (f.control x) := by
  apply BauerleRiederMDP.PDMDP.PD.convex_maximizer_core (ι := ι) <;> assumption
