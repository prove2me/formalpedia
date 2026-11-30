-- Prove2me | solution 1 for BauerleRiederMDP.PDMDP.PD.Vpi_eq_Jinf
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:53:55.487641+00:00
-- url     : https://prove2.me/submissions/15fa3757-9b92-4782-bdd2-3291b3d2e736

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
namespace BauerleRiederMDP.PDMDP.PD.VL
theorem compProd_comap_map {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) [SFinite μ] (η : Kernel B C) [IsSFiniteKernel η]
    (g : A → B) (hg : Measurable g) :
    (μ ⊗ₘ η.comap g hg).map (Prod.map g id) = μ.map g ⊗ₘ η := by
  ext s hs
  rw [Measure.map_apply (hg.prodMap measurable_id) hs, Measure.compProd_apply hs,
    Measure.compProd_apply (hs.preimage (hg.prodMap measurable_id)),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hg]
  rfl
variable {E U : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace U]
theorem lintegral_step_sojourn (M : JumpModel E U) (f : DecisionRule E U) (y : ℝ × E)
    (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ y', g (y'.1 - y.1) ∂(M.step f y) = ∫⁻ s, g s ∂(expMeasure M.lam) := by
  have hexp := isProbabilityMeasure_expMeasure M.lam_pos
  unfold JumpModel.step jumpStep
  rw [Kernel.map_apply _ (by fun_prop), lintegral_map (by fun_prop) (by fun_prop),
    Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, lintegral_map (by fun_prop) (by fun_prop)]
  have hQ : IsMarkovKernel (M.Q.comap (M.jumpPoint f) (M.measurable_jumpPoint f)) := inferInstance
  simp only [add_sub_cancel_left]
  rw [← lintegral_map (f := g) hg measurable_fst, ← Kernel.fst_apply, Kernel.fst_compProd,
    Kernel.const_apply]
theorem law_map_zero' (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) :
    (M.law π x).map (fun ω => ω 0) = Measure.dirac ((0 : ℝ), x) := by
  unfold JumpModel.law pathLaw
  have h : (fun ω : ℕ → ℝ × E => ω 0) =
      (fun h : (Π _ : Finset.Iic 0, ℝ × E) => h ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
        Preorder.frestrictLe 0 := rfl
  rw [h, ← Measure.map_map (g := fun h : (Π _ : Finset.Iic 0, ℝ × E) => h ⟨0, Finset.mem_Iic.2 le_rfl⟩)
    (f := Preorder.frestrictLe (π := fun _ => ℝ × E) 0) (by fun_prop)
    (Preorder.measurable_frestrictLe 0),
    Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply]
  exact Measure.map_dirac' (by fun_prop) _
theorem law_map_pair' (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) (n : ℕ) :
    (M.law π x).map (fun ω => (ω n, ω (n + 1))) =
      ((M.law π x).map (fun ω => ω n)) ⊗ₘ M.step (π n) := by
  unfold JumpModel.law pathLaw
  set κ := fun n => (M.step (π n)).comap (fun h : (Π _ : Finset.Iic n, ℝ × E) =>
      h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _) with hκ
  have h1 := Kernel.partialTraj_compProd_eq_map_traj (X := fun _ => ℝ × E) (κ := κ) (Nat.zero_le n)
    (x₀ := fun (_ : Finset.Iic 0) => ((0 : ℝ), x))
  rw [← Kernel.traj_map_frestrictLe_apply] at h1
  have hg : Measurable fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩ :=
    measurable_pi_apply _
  have h2 := congrArg (fun ν => ν.map (Prod.map
    (fun h : (Π _ : Finset.Iic n, ℝ × E) => h ⟨n, Finset.mem_Iic.2 le_rfl⟩) id)) h1
  rw [compProd_comap_map _ _ _ hg, Measure.map_map (hg.prodMap measurable_id) (by fun_prop),
    Measure.map_map hg (Preorder.measurable_frestrictLe n)] at h2
  exact h2.symm
instance isProbLaw (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) :
    IsProbabilityMeasure (M.law π x) := by
  unfold JumpModel.law pathLaw
  infer_instance
theorem expMeasure_Iic_zero (M : JumpModel E U) : expMeasure M.lam (Set.Iic 0) = 0 := by
  unfold expMeasure gammaMeasure
  rw [withDensity_apply _ measurableSet_Iic]
  have := lintegral_exponentialPDF_eq_antiDeriv M.lam_pos 0
  simp only [le_refl, if_true, mul_zero, neg_zero, Real.exp_zero, sub_self,
    ENNReal.ofReal_zero] at this
  exact this
theorem ae_expMeasure_pos (M : JumpModel E U) : ∀ᵐ s ∂(expMeasure M.lam), 0 < s := by
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 < a} = Set.Iic 0 := by ext a; simp
  rw [this]
  exact expMeasure_Iic_zero M
noncomputable def sojC (M : JumpModel E U) : ENNReal :=
  ∫⁻ s, ENNReal.ofReal (Real.exp (-s)) ∂(expMeasure M.lam)
theorem sojC_lt_one (M : JumpModel E U) : sojC M < 1 := by
  have hexp := isProbabilityMeasure_expMeasure M.lam_pos
  have hlt : ∀ᵐ s ∂(expMeasure M.lam), ENNReal.ofReal (Real.exp (-s)) < 1 := by
    filter_upwards [ae_expMeasure_pos M] with s hs
    rw [ENNReal.ofReal_lt_one]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hle : sojC M ≤ 1 := by
    unfold sojC
    calc ∫⁻ s, ENNReal.ofReal (Real.exp (-s)) ∂(expMeasure M.lam)
        ≤ ∫⁻ _, 1 ∂(expMeasure M.lam) := lintegral_mono_ae (hlt.mono fun s hs => hs.le)
      _ = 1 := by simp
  have := lintegral_strict_mono (μ := expMeasure M.lam) (g := fun _ => (1 : ENNReal))
    (IsProbabilityMeasure.ne_zero _) aemeasurable_const (ne_top_of_le_ne_top ENNReal.one_ne_top hle) hlt
  simpa [sojC] using this
theorem ae_lt_succ (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) (n : ℕ) :
    ∀ᵐ ω ∂(M.law π x), (ω n).1 < (ω (n + 1)).1 := by
  have hmeas : MeasurableSet {p : (ℝ × E) × (ℝ × E) | p.1.1 < p.2.1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hpair : Measurable fun ω : ℕ → ℝ × E => (ω n, ω (n + 1)) := by fun_prop
  have h := (ae_map_iff (μ := M.law π x) hpair.aemeasurable hmeas).1
  refine h ?_
  rw [law_map_pair', Measure.ae_compProd_iff hmeas]
  filter_upwards with y
  rw [ae_iff]
  have hset : {a : ℝ × E | ¬ y.1 < a.1} =
      {a | a.1 - y.1 ∈ Set.Iic (0 : ℝ)} := by
    ext a; simp
  rw [hset]
  have hm : MeasurableSet {a : ℝ × E | a.1 - y.1 ∈ Set.Iic (0 : ℝ)} :=
    measurableSet_Iic.preimage (by fun_prop)
  rw [← lintegral_indicator_one hm]
  have : ({a : ℝ × E | a.1 - y.1 ∈ Set.Iic (0 : ℝ)}.indicator 1 : ℝ × E → ENNReal) =
      fun a => (Set.Iic (0 : ℝ)).indicator 1 (a.1 - y.1) := by
    ext a; simp [Set.indicator]
  rw [this, lintegral_step_sojourn M (π n) y _ (measurable_one.indicator measurableSet_Iic),
    lintegral_indicator_one measurableSet_Iic]
  exact expMeasure_Iic_zero M
theorem lintegral_expT (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(ω n).1)) ∂(M.law π x) = sojC M ^ n := by
  induction n with
  | zero =>
    rw [← lintegral_map (f := fun p : ℝ × E => ENNReal.ofReal (Real.exp (-p.1))) (by fun_prop)
      (measurable_pi_apply 0), law_map_zero', lintegral_dirac' _ (by fun_prop)]
    simp
  | succ n ih =>
    have hpair : Measurable fun ω : ℕ → ℝ × E => (ω n, ω (n + 1)) := by fun_prop
    have : IsProbabilityMeasure ((M.law π x).map (fun ω => ω n)) :=
      Measure.isProbabilityMeasure_map (measurable_pi_apply n).aemeasurable
    rw [← lintegral_map (f := fun p : (ℝ × E) × (ℝ × E) => ENNReal.ofReal (Real.exp (-p.2.1)))
      (by fun_prop) hpair, law_map_pair', Measure.lintegral_compProd (by fun_prop)]
    have hin : ∀ y : ℝ × E, ∫⁻ y', ENNReal.ofReal (Real.exp (-y'.1)) ∂(M.step (π n) y) =
        ENNReal.ofReal (Real.exp (-y.1)) * sojC M := by
      intro y
      have e : (fun y' : ℝ × E => ENNReal.ofReal (Real.exp (-y'.1))) = fun y' =>
          ENNReal.ofReal (Real.exp (-y.1)) * ENNReal.ofReal (Real.exp (-(y'.1 - y.1))) := by
        funext y'
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
      rw [e, lintegral_const_mul _ (by fun_prop),
        lintegral_step_sojourn M (π n) y (fun s => ENNReal.ofReal (Real.exp (-s))) (by fun_prop)]
      rfl
    simp_rw [hin]
    rw [lintegral_mul_const _ (by fun_prop),
      lintegral_map (f := fun p : ℝ × E => ENNReal.ofReal (Real.exp (-p.1))) (by fun_prop)
        (measurable_pi_apply n), ih, pow_succ]
theorem ae_iInf_expT (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) :
    ∀ᵐ ω ∂(M.law π x), (⨅ n, ENNReal.ofReal (Real.exp (-(ω n).1))) = 0 := by
  have hmeas : Measurable fun ω : ℕ → ℝ × E => ⨅ n, ENNReal.ofReal (Real.exp (-(ω n).1)) :=
    Measurable.iInf fun n => by fun_prop
  have hle : ∀ n, ∫⁻ ω, (⨅ n, ENNReal.ofReal (Real.exp (-(ω n).1))) ∂(M.law π x) ≤ sojC M ^ n :=
    fun n => (lintegral_mono fun ω => iInf_le _ n).trans (lintegral_expT M π x n).le
  have h0 : ∫⁻ ω, (⨅ n, ENNReal.ofReal (Real.exp (-(ω n).1))) ∂(M.law π x) = 0 :=
    le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (sojC_lt_one M)) hle)
      bot_le
  exact (lintegral_eq_zero_iff hmeas).1 h0
theorem ae_fst_zero (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) :
    ∀ᵐ ω ∂(M.law π x), (ω 0).1 = 0 := by
  have hm : MeasurableSet {p : ℝ × E | p.1 = 0} := measurableSet_singleton (0 : ℝ) |>.preimage measurable_fst
  refine (ae_map_iff (μ := M.law π x) (by fun_prop : Measurable fun ω : ℕ → ℝ × E => ω 0).aemeasurable hm).1 ?_
  rw [law_map_zero', ae_dirac_iff hm]
theorem ae_jumpTimes' (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) :
    ∀ᵐ ω ∂(M.law π x), (ω 0).1 = 0 ∧ (∀ n, (ω n).1 < (ω (n + 1)).1) ∧
      Tendsto (fun n => (ω n).1) atTop atTop := by
  filter_upwards [ae_fst_zero M π x, ae_all_iff.2 (ae_lt_succ M π x), ae_iInf_expT M π x]
    with ω h0 hinc hinf
  refine ⟨h0, hinc, ?_⟩
  have hmono : Monotone fun n => (ω n).1 := (strictMono_nat_of_lt_succ hinc).monotone
  refine tendsto_atTop_atTop_of_monotone' hmono ?_
  rintro ⟨B, hB⟩
  have hpos : ENNReal.ofReal (Real.exp (-B)) ≤ ⨅ n, ENNReal.ofReal (Real.exp (-(ω n).1)) :=
    le_iInf fun n => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
      have := hB ⟨n, rfl⟩; linarith))
  rw [hinf] at hpos
  have : (0 : ENNReal) < ENNReal.ofReal (Real.exp (-B)) := ENNReal.ofReal_pos.2 (Real.exp_pos _)
  exact absurd hpos (not_le.2 this)
end BauerleRiederMDP.PDMDP.PD.VL
namespace BauerleRiederMDP.PDMDP.PD
variable {E U : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace U]
instance isProbabilityMeasure_law (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) :
    IsProbabilityMeasure (M.law π x) := by
  unfold JumpModel.law pathLaw
  infer_instance
theorem law_map_zero (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) :
    (M.law π x).map (fun ω => ω 0) = Measure.dirac ((0 : ℝ), x) :=
  VL.law_map_zero' M π x
theorem law_map_pair (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) (n : ℕ) :
    (M.law π x).map (fun ω => (ω n, ω (n + 1))) =
      ((M.law π x).map (fun ω => ω n)) ⊗ₘ M.step (π n) :=
  VL.law_map_pair' M π x n
theorem ae_jumpTimes (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) :
    ∀ᵐ ω ∂(M.law π x), (ω 0).1 = 0 ∧ (∀ n, (ω n).1 < (ω (n + 1)).1) ∧
      Tendsto (fun n => (ω n).1) atTop atTop :=
  VL.ae_jumpTimes' M π x
theorem ae_jumpTimes_T1 [T1Space E] (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) :
    ∀ᵐ ω ∂(M.law π x), ω 0 = ((0 : ℝ), x) ∧ (∀ n, (ω n).1 < (ω (n + 1)).1) ∧
      Tendsto (fun n => (ω n).1) atTop atTop := by
  have hm : MeasurableSet {p : ℝ × E | p = ((0 : ℝ), x)} := measurableSet_singleton _
  have h0 : ∀ᵐ ω ∂(M.law π x), ω 0 = ((0 : ℝ), x) := by
    refine (ae_map_iff (μ := M.law π x) (by fun_prop : Measurable fun ω : ℕ → ℝ × E => ω 0).aemeasurable hm).1 ?_
    rw [law_map_zero, ae_dirac_iff hm]
  filter_upwards [h0, ae_jumpTimes M π x] with ω h1 h2
  exact ⟨h1, h2.2⟩
end BauerleRiederMDP.PDMDP.PD

open MeasureTheory ProbabilityTheory Filter Topology
open MDPFinance.PDMDP (erealIntegral IBbPlus)
open scoped ENNReal
namespace BauerleRiederMDP.PDMDP.PD.Vp
set_option linter.unusedSectionVars false
variable {E U : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace U]
theorem pos_coe (a : ℝ) : (((a : EReal)) ⊔ 0).toENNReal = ENNReal.ofReal a := by
  rcases le_total a 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos h, sup_eq_right.2 (by exact_mod_cast h), EReal.toENNReal_zero]
  · rw [sup_eq_left.2 (by exact_mod_cast h)]
    rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top a), EReal.toReal_coe]
theorem neg_coe (a : ℝ) : ((-(a : EReal)) ⊔ 0).toENNReal = ENNReal.ofReal (-a) := by
  rw [← EReal.coe_neg, pos_coe]
noncomputable def gp (M : JumpModel E U) (f : DecisionRule E U) (z : E) (s : ℝ) : E × U :=
  M.jumpPoint f (((0 : ℝ), z), s)
theorem measurable_gp (M : JumpModel E U) (f : DecisionRule E U) :
    Measurable fun p : E × ℝ => gp M f p.1 p.2 := by
  have h1 : Measurable fun p : E × ℝ => (((0 : ℝ), p.1), p.2) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have h2 := (M.measurable_jumpPoint f).comp h1
  exact h2
theorem measurable_gp_s (M : JumpModel E U) (f : DecisionRule E U) (z : E) :
    Measurable (gp M f z) := by
  have h1 : Measurable fun s : ℝ => (z, s) := measurable_const.prodMk measurable_id
  exact (measurable_gp M f).comp (f := fun s : ℝ => (z, s)) (g := fun p : E × ℝ => gp M f p.1 p.2) h1
noncomputable def tm (M : JumpModel E U) : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun t =>
    ENNReal.ofReal (Real.exp (-(M.β + M.lam) * t))
theorem measurable_dens (M : JumpModel E U) :
    Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-(M.β + M.lam) * t)) := by fun_prop
theorem occ_det (M : JumpModel E U) (f : DecisionRule E U) (z : E) :
    M.occupation z (f.control z).toRelaxed = (tm M).map (gp M f z) := by
  unfold JumpModel.occupation
  simp only [ControlFn.toRelaxed]
  rw [Measure.compProd_deterministic, Measure.map_map]
  · rfl
  · exact ((M.flow_continuous _ z).measurable.comp measurable_fst).prodMk measurable_snd
  · exact measurable_id.prodMk (f.control z).2
theorem lintegral_tm (M : JumpModel E U) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ t, h t ∂(tm M) = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(M.β + M.lam) * t)) * h t := by
  unfold tm
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_dens M) hh]
  rfl
noncomputable def rpρ (M : JumpModel E U) (f : DecisionRule E U) (ρ : E × U → ℝ) (z : E) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(M.β + M.lam) * s)) * ENNReal.ofReal (ρ (gp M f z s))
theorem measurable_rpρ (M : JumpModel E U) (f : DecisionRule E U) {ρ : E × U → ℝ}
    (hρ : Measurable ρ) : Measurable (rpρ M f ρ) := by
  unfold rpρ
  have : Measurable fun p : E × ℝ =>
      ENNReal.ofReal (Real.exp (-(M.β + M.lam) * p.2)) * ENNReal.ofReal (ρ (gp M f p.1 p.2)) :=
    ((measurable_dens M).comp measurable_snd).mul
      (ENNReal.measurable_ofReal.comp (hρ.comp (measurable_gp M f)))
  exact this.lintegral_prod_right'
theorem rew_eq (M : JumpModel E U) (f : DecisionRule E U) (z : E) :
    M.stage.rew z (f.control z) =
      ((rpρ M f M.r z : ℝ≥0∞) : EReal) + -((rpρ M f (fun p => -M.r p) z : ℝ≥0∞) : EReal) := by
  show erealIntegral (M.occupation z (f.control z).toRelaxed) (fun p => ((M.r p : ℝ) : EReal)) = _
  rw [occ_det]
  unfold erealIntegral
  simp only [pos_coe, neg_coe]
  have h1 : Measurable fun p => ENNReal.ofReal (M.r p) := ENNReal.measurable_ofReal.comp M.r_measurable
  have h2 : Measurable fun p => ENNReal.ofReal (-M.r p) :=
    ENNReal.measurable_ofReal.comp M.r_measurable.neg
  rw [lintegral_map h1 (measurable_gp_s M f z), lintegral_map h2 (measurable_gp_s M f z),
    lintegral_tm M (h := fun t => ENNReal.ofReal (M.r (gp M f z t))) (h1.comp (measurable_gp_s M f z)),
    lintegral_tm M (h := fun t => ENNReal.ofReal (-M.r (gp M f z t))) (h2.comp (measurable_gp_s M f z))]
  rfl
theorem lintegral_kern (M : JumpModel E U) (f : DecisionRule E U) (z : E) {h : E → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ z', h z' ∂(M.stage.kern z (f.control z)) =
      ENNReal.ofReal M.lam * ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(M.β + M.lam) * s)) *
        ∫⁻ z', h z' ∂(M.Q (gp M f z s)) := by
  show ∫⁻ z', h z' ∂(ENNReal.ofReal M.lam • (M.occupation z (f.control z).toRelaxed).bind M.Q) = _
  have h1 : Measurable fun p => ∫⁻ b, h b ∂(M.Q p) := Measurable.lintegral_kernel hh
  rw [lintegral_smul_measure, occ_det, Measure.lintegral_bind M.Q.measurable.aemeasurable hh.aemeasurable,
    lintegral_map h1 (measurable_gp_s M f z), lintegral_tm M (h := fun t => ∫⁻ b, h b ∂(M.Q (gp M f z t))) (h1.comp (measurable_gp_s M f z))]
  rfl
theorem lintegral_step (M : JumpModel E U) (f : DecisionRule E U) (y : ℝ × E)
    {h : ℝ × E → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y', h y' ∂(M.step f y) =
      ∫⁻ s, ∫⁻ z', h (y.1 + s, z') ∂(M.Q (gp M f y.2 s)) ∂(expMeasure M.lam) := by
  have hF : Measurable fun p : (ℝ × E) × ℝ × E => (p.1.1 + p.2.1, p.2.2) := by fun_prop
  have := isProbabilityMeasure_expMeasure M.lam_pos
  unfold JumpModel.step jumpStep
  have hc : Measurable fun p : (ℝ × E) × ℝ × E => h (p.1.1 + p.2.1, p.2.2) := hh.comp hF
  have hc2 : Measurable fun q : ℝ × E => h (y.1 + q.1, q.2) := by fun_prop
  rw [Kernel.map_apply _ hF, lintegral_map hh hF, Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, lintegral_map hc measurable_prodMk_left,
    Kernel.lintegral_compProd _ _ _ hc2]
  simp only [Kernel.const_apply, Kernel.comap_apply]
  rfl
theorem expMeasure_eq (M : JumpModel E U) :
    expMeasure M.lam = volume.withDensity (exponentialPDF M.lam) := rfl
theorem measurable_expPDF (r : ℝ) : Measurable (exponentialPDF r) :=
  ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal r)
theorem lintegral_exp (M : JumpModel E U) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ s, φ s ∂(expMeasure M.lam) =
      ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (M.lam * Real.exp (-(M.lam * s))) * φ s := by
  rw [expMeasure_eq, lintegral_withDensity_eq_lintegral_mul _ (measurable_expPDF _) hφ,
    ← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), Set.compl_Ioi]
  have h0 : ∫⁻ s in Set.Iic (0 : ℝ), (exponentialPDF M.lam * φ) s = 0 := by
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)]
    · simp
    · intro s hs
      simp [exponentialPDF_of_neg (Set.mem_Iio.1 hs)]
  rw [h0, add_zero]
  refine setLIntegral_congr_fun measurableSet_Ioi ?_
  intro s hs
  simp [exponentialPDF_of_nonneg (le_of_lt (Set.mem_Ioi.1 hs))]
theorem expMeasure_Ioi (M : JumpModel E U) {u : ℝ} (hu : 0 ≤ u) :
    expMeasure M.lam (Set.Ioi u) = ENNReal.ofReal (Real.exp (-(M.lam * u))) := by
  have := isProbabilityMeasure_expMeasure M.lam_pos
  rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, expMeasure_eq,
    withDensity_apply _ measurableSet_Iic, lintegral_exponentialPDF_eq_antiDeriv M.lam_pos,
    if_pos hu, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by
      simp only [sub_nonneg, Real.exp_le_one_iff, Left.neg_nonpos_iff]
      exact mul_nonneg M.lam_pos.le hu)]
  congr 1
  ring
noncomputable def piece (M : JumpModel E U) (f : DecisionRule E U) (ρ : E × U → ℝ)
    (y y' : ℝ × E) : ℝ≥0∞ :=
  ∫⁻ s, (Set.Ico 0 (y'.1 - y.1)).indicator
    (fun s => ENNReal.ofReal (Real.exp (-M.β * (y.1 + s)) * ρ (gp M f y.2 s))) s
theorem measurable_piece (M : JumpModel E U) (f : DecisionRule E U) {ρ : E × U → ℝ}
    (hρ : Measurable ρ) : Measurable fun p : (ℝ × E) × (ℝ × E) => piece M f ρ p.1 p.2 := by
  let S : Set (((ℝ × E) × (ℝ × E)) × ℝ) := {q | 0 ≤ q.2 ∧ q.2 < q.1.2.1 - q.1.1.1}
  have hS : MeasurableSet S := by
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_const measurable_snd
    · exact measurableSet_lt measurable_snd (by fun_prop)
  let G : ((ℝ × E) × (ℝ × E)) × ℝ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (Real.exp (-M.β * (q.1.1.1 + q.2)) * ρ (gp M f q.1.1.2 q.2))
  have hG : Measurable G := by
    have h1 : Measurable fun q : ((ℝ × E) × (ℝ × E)) × ℝ => gp M f q.1.1.2 q.2 :=
      (measurable_gp M f).comp (f := fun q : ((ℝ × E) × (ℝ × E)) × ℝ => (q.1.1.2, q.2))
        (by fun_prop)
    have h2 : Measurable fun q : ((ℝ × E) × (ℝ × E)) × ℝ => Real.exp (-M.β * (q.1.1.1 + q.2)) := by
      fun_prop
    exact ENNReal.measurable_ofReal.comp (h2.mul (hρ.comp h1))
  have e : (fun p : (ℝ × E) × (ℝ × E) => piece M f ρ p.1 p.2) =
      fun p => ∫⁻ s, S.indicator G (p, s) := by
    funext p
    unfold piece
    congr 1
  rw [e]
  exact (hG.indicator hS).lintegral_prod_right'
theorem piece_step (M : JumpModel E U) (f : DecisionRule E U) {ρ : E × U → ℝ}
    (hρ : Measurable ρ) (y : ℝ × E) :
    ∫⁻ y', piece M f ρ y y' ∂(M.step f y) =
      ENNReal.ofReal (Real.exp (-M.β * y.1)) * rpρ M f ρ y.2 := by
  have := isProbabilityMeasure_expMeasure M.lam_pos
  have hpm : Measurable fun y' => piece M f ρ y y' :=
    (measurable_piece M f hρ).comp (f := fun y' => (y, y')) measurable_prodMk_left
  rw [lintegral_step M f y hpm]
  set g : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (Real.exp (-M.β * (y.1 + s)) * ρ (gp M f y.2 s)) with hg
  have hgm : Measurable g := by
    have h3 := hρ.comp (measurable_gp_s M f y.2)
    have h2 : Measurable fun s : ℝ => Real.exp (-M.β * (y.1 + s)) := by fun_prop
    exact ENNReal.measurable_ofReal.comp (h2.mul h3)
  have h1 : ∀ s, ∫⁻ z', piece M f ρ y (y.1 + s, z') ∂(M.Q (gp M f y.2 s)) =
      ∫⁻ u, (Set.Ico 0 s).indicator g u := by
    intro s
    have : (fun z' => piece M f ρ y (y.1 + s, z')) = fun _ => ∫⁻ u, (Set.Ico 0 s).indicator g u := by
      funext z'
      simp only [piece, add_sub_cancel_left, hg]
    rw [this, lintegral_const, measure_univ, mul_one]
  simp_rw [h1]
  have hjm : Measurable (Function.uncurry fun (s u : ℝ) => (Set.Ico 0 s).indicator g u) := by
    let S : Set (ℝ × ℝ) := {q | 0 ≤ q.2 ∧ q.2 < q.1}
    have hS : MeasurableSet S :=
      (measurableSet_le measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
    have e : (Function.uncurry fun (s u : ℝ) => (Set.Ico 0 s).indicator g u) =
        S.indicator (fun q => g q.2) := by
      funext q
      simp only [Function.uncurry, Set.indicator, Set.mem_Ico, S, Set.mem_ofPred_eq]
    rw [e]
    exact (hgm.comp measurable_snd).indicator hS
  rw [lintegral_lintegral_swap hjm.aemeasurable]
  have h2 : ∀ u, ∫⁻ s, (Set.Ico 0 s).indicator g u ∂(expMeasure M.lam) =
      (Set.Ioi 0).indicator (fun u => g u * ENNReal.ofReal (Real.exp (-(M.lam * u)))) u ∨
      u = 0 := by
    intro u
    rcases lt_trichotomy u 0 with hu | hu | hu
    · left
      have : (fun s => (Set.Ico 0 s).indicator g u) = fun _ => 0 := by
        funext s
        simp [Set.indicator, Set.mem_Ico, not_le.2 hu]
      rw [this]
      simp [Set.indicator, not_lt.2 hu.le]
    · right; exact hu
    · left
      have : (fun s => (Set.Ico 0 s).indicator g u) = (Set.Ioi u).indicator (fun _ => g u) := by
        funext s
        simp [Set.indicator, Set.mem_Ico, hu.le]
      rw [this, lintegral_indicator_const measurableSet_Ioi, expMeasure_Ioi M hu.le]
      simp [Set.indicator, hu, mul_comm]
  have h3 : (fun u => ∫⁻ s, (Set.Ico 0 s).indicator g u ∂(expMeasure M.lam)) =ᵐ[volume]
      (Set.Ioi 0).indicator (fun u => g u * ENNReal.ofReal (Real.exp (-(M.lam * u)))) := by
    have hn : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ 0 := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hn] with u hu
    exact (h2 u).resolve_right hu
  rw [lintegral_congr_ae h3, lintegral_indicator measurableSet_Ioi]
  unfold rpρ
  rw [← lintegral_const_mul]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [hg]
    have hρu := ρ (gp M f y.2 u)
    rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have hx : Real.exp (-M.β * (y.1 + u)) * Real.exp (-(M.lam * u)) =
        Real.exp (-M.β * y.1) * Real.exp (-(M.β + M.lam) * u) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    linear_combination ρ (gp M f y.2 u) * hx
  · exact (measurable_dens M).mul
      (ENNReal.measurable_ofReal.comp (hρ.comp (measurable_gp_s M f y.2)))
noncomputable def Kh (M : JumpModel E U) (f : DecisionRule E U) (h : E → ℝ≥0∞) (z : E) : ℝ≥0∞ :=
  ∫⁻ z', h z' ∂(M.stage.kern z (f.control z))
theorem measurable_Kh (M : JumpModel E U) (f : DecisionRule E U) {h : E → ℝ≥0∞}
    (hh : Measurable h) : Measurable (Kh M f h) := by
  have e : Kh M f h = fun z => ENNReal.ofReal M.lam * ∫⁻ s in Set.Ioi 0,
      ENNReal.ofReal (Real.exp (-(M.β + M.lam) * s)) * ∫⁻ z', h z' ∂(M.Q (gp M f z s)) := by
    funext z
    exact lintegral_kern M f z hh
  rw [e]
  refine Measurable.const_mul ?_ _
  have h1 : Measurable fun p => ∫⁻ b, h b ∂(M.Q p) := Measurable.lintegral_kernel hh
  have : Measurable fun p : E × ℝ => ENNReal.ofReal (Real.exp (-(M.β + M.lam) * p.2)) *
      ∫⁻ z', h z' ∂(M.Q (gp M f p.1 p.2)) :=
    ((measurable_dens M).comp measurable_snd).mul (h1.comp (measurable_gp M f))
  exact this.lintegral_prod_right'
noncomputable def μn (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) (n : ℕ) :
    Measure (ℝ × E) :=
  (M.law π x).map (fun ω => ω n)
instance isProb_μn (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) (n : ℕ) :
    IsProbabilityMeasure (μn M π x n) :=
  Measure.isProbabilityMeasure_map (measurable_pi_apply n).aemeasurable
theorem μn_succ (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) (n : ℕ) :
    μn M π x (n + 1) = (μn M π x n ⊗ₘ M.step (π n)).map Prod.snd := by
  unfold μn
  rw [← law_map_pair, Measure.map_map measurable_snd]
  · rfl
  · exact (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
theorem W_succ (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) (n : ℕ)
    {h : E → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-M.β * y.1)) * h y.2 ∂(μn M π x (n + 1)) =
      ∫⁻ y, ENNReal.ofReal (Real.exp (-M.β * y.1)) * Kh M (π n) h y.2 ∂(μn M π x n) := by
  have := isProbabilityMeasure_expMeasure M.lam_pos
  have hF : Measurable fun y : ℝ × E => ENNReal.ofReal (Real.exp (-M.β * y.1)) * h y.2 :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hh.comp measurable_snd)
  have hF2 : Measurable fun a : (ℝ × E) × ℝ × E =>
      ENNReal.ofReal (Real.exp (-M.β * a.2.1)) * h a.2.2 := hF.comp measurable_snd
  rw [μn_succ, lintegral_map hF measurable_snd, Measure.lintegral_compProd hF2]
  refine lintegral_congr fun y => ?_
  simp only
  rw [lintegral_step M (π n) y hF]
  have hI : Measurable fun s => ∫⁻ z', h z' ∂(M.Q (gp M (π n) y.2 s)) :=
    (Measurable.lintegral_kernel hh).comp (measurable_gp_s M (π n) y.2)
  have h1 : ∀ s, ∫⁻ z', ENNReal.ofReal (Real.exp (-M.β * (y.1 + s, z').1)) * h (y.1 + s, z').2
      ∂(M.Q (gp M (π n) y.2 s)) =
      ENNReal.ofReal (Real.exp (-M.β * (y.1 + s))) * ∫⁻ z', h z' ∂(M.Q (gp M (π n) y.2 s)) := by
    intro s
    show ∫⁻ z', ENNReal.ofReal (Real.exp (-M.β * (y.1 + s))) * h z' ∂(M.Q (gp M (π n) y.2 s)) = _
    exact lintegral_const_mul _ hh
  simp_rw [h1]
  have hφ : Measurable fun s => ENNReal.ofReal (Real.exp (-M.β * (y.1 + s))) *
      ∫⁻ z', h z' ∂(M.Q (gp M (π n) y.2 s)) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul hI
  rw [lintegral_exp M hφ]
  unfold Kh
  rw [lintegral_kern M (π n) y.2 hh, ← mul_assoc, ← lintegral_const_mul]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    have hl := M.lam_pos.le
    have hA : ENNReal.ofReal (M.lam * Real.exp (-(M.lam * s))) *
        ENNReal.ofReal (Real.exp (-M.β * (y.1 + s))) =
        ENNReal.ofReal (Real.exp (-M.β * y.1)) * ENNReal.ofReal M.lam *
          ENNReal.ofReal (Real.exp (-(M.β + M.lam) * s)) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hl (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (Real.exp_pos (-M.β * y.1)).le,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos (-M.β * y.1)).le hl)]
      congr 1
      have hx : Real.exp (-(M.lam * s)) * Real.exp (-M.β * (y.1 + s)) =
          Real.exp (-M.β * y.1) * Real.exp (-(M.β + M.lam) * s) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      linear_combination M.lam * hx
    rw [← mul_assoc, hA, mul_assoc (ENNReal.ofReal (Real.exp (-M.β * y.1)) * ENNReal.ofReal M.lam)]
  · exact (measurable_dens M).mul hI
noncomputable def Psi (M : JumpModel E U) : ℕ → (ℕ → DecisionRule E U) → (E → ℝ≥0∞) → E → ℝ≥0∞
  | 0, _, h => h
  | n + 1, π, h => Kh M (π 0) (Psi M n (fun k => π (k + 1)) h)
theorem Psi_succ' (M : JumpModel E U) :
    ∀ (n : ℕ) (π : ℕ → DecisionRule E U) (h : E → ℝ≥0∞),
      Psi M (n + 1) π h = Psi M n π (Kh M (π n) h)
  | 0, _, _ => rfl
  | n + 1, π, h => by
    show Kh M (π 0) (Psi M (n + 1) (fun k => π (k + 1)) h) =
      Kh M (π 0) (Psi M n (fun k => π (k + 1)) (Kh M (π (n + 1)) h))
    rw [Psi_succ' M n (fun k => π (k + 1)) h]
theorem measurable_Psi (M : JumpModel E U) {h : E → ℝ≥0∞} (hh : Measurable h) :
    ∀ (n : ℕ) (π : ℕ → DecisionRule E U), Measurable (Psi M n π h)
  | 0, _ => hh
  | n + 1, π => measurable_Kh M (π 0) (measurable_Psi M hh n _)
theorem W_eq_Psi (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) :
    ∀ (n : ℕ) {h : E → ℝ≥0∞}, Measurable h →
      ∫⁻ y, ENNReal.ofReal (Real.exp (-M.β * y.1)) * h y.2 ∂(μn M π x n) = Psi M n π h x
  | 0, h, hh => by
    have hF : Measurable fun y : ℝ × E => ENNReal.ofReal (Real.exp (-M.β * y.1)) * h y.2 :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hh.comp measurable_snd)
    rw [μn, law_map_zero, lintegral_dirac' _ hF]
    simp [Psi]
  | n + 1, h, hh => by
    rw [W_succ M π x n hh, W_eq_Psi M π x n (measurable_Kh M (π n) hh), Psi_succ']
theorem sup_zero_toENNReal (z : EReal) : (z ⊔ 0).toENNReal = z.toENNReal := by
  rcases le_total z 0 with h | h
  · rw [sup_eq_right.2 h, EReal.toENNReal_zero, EReal.toENNReal_of_nonpos h]
  · rw [sup_eq_left.2 h]
theorem pos_sub (p n : ℝ≥0∞) : (((p : EReal) + -(n : EReal)) ⊔ 0).toENNReal = p - n := by
  rw [sup_zero_toENNReal, ← sub_eq_add_neg, EReal.toENNReal_sub (EReal.coe_ennreal_nonneg n),
    EReal.toENNReal_coe, EReal.toENNReal_coe]
theorem neg_sub' (p n : ℝ≥0∞) (hp : p ≠ ⊤) :
    ((-((p : EReal) + -(n : EReal))) ⊔ 0).toENNReal = n - p := by
  have : -((p : EReal) + -(n : EReal)) = (n : EReal) + -(p : EReal) := by
    rw [← sub_eq_add_neg, EReal.neg_sub (Or.inl (by simp)) (Or.inl (by simpa using hp))]
    rw [add_comm]
  rw [this, pos_sub]
theorem ereal_alg (X Y a b : ℝ≥0∞) (ha : a ≠ ⊤) (hX : X ≠ ⊤) (h : X + b = Y + a) :
    (X : EReal) + -(Y : EReal) = (a : EReal) + -(b : EReal) := by
  by_cases hb : b = ⊤
  · have hY : Y = ⊤ := by
      by_contra hY
      rw [hb, add_top] at h
      exact (ENNReal.add_ne_top.2 ⟨hY, ha⟩) h.symm
    subst hb; subst hY
    simp [EReal.add_bot]
  · have hY : Y ≠ ⊤ := by
      intro hY
      rw [hY, top_add] at h
      exact (ENNReal.add_ne_top.2 ⟨hX, hb⟩) h
    have h2 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add hX hb, ENNReal.toReal_add hY ha] at h2
    rw [← EReal.coe_ennreal_toReal hX, ← EReal.coe_ennreal_toReal hY,
      ← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb]
    rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    linarith
theorem ereal_lin {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {P N : Ω → ℝ≥0∞}
    (hP : Measurable P) (hN : Measurable N) (hfin : ∫⁻ ω, P ω ∂μ ≠ ⊤) :
    erealIntegral μ (fun ω => (P ω : EReal) + -(N ω : EReal)) =
      ((∫⁻ ω, P ω ∂μ : ℝ≥0∞) : EReal) + -((∫⁻ ω, N ω ∂μ : ℝ≥0∞) : EReal) := by
  unfold erealIntegral
  have hPae : ∀ᵐ ω ∂μ, P ω ≠ ⊤ := (ae_lt_top hP hfin).mono fun _ h => h.ne
  simp only [pos_sub]
  rw [lintegral_congr_ae (hPae.mono fun ω hω => neg_sub' (P ω) (N ω) hω)]
  apply ereal_alg _ _ _ _ hfin
  · exact ne_top_of_le_ne_top hfin (lintegral_mono fun ω => tsub_le_self)
  · rw [← lintegral_add_right _ hN, ← lintegral_add_right _ hP]
    congr 1
    funext ω
    rw [tsub_add_eq_max, tsub_add_eq_max, max_comm]
theorem erealIntegral_congr_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {f g : Ω → EReal}
    (h : f =ᵐ[μ] g) : erealIntegral μ f = erealIntegral μ g := by
  unfold erealIntegral
  rw [lintegral_congr_ae (h.mono fun ω (hω : f ω = g ω) =>
      show (f ω ⊔ 0).toENNReal = (g ω ⊔ 0).toENNReal by rw [hω]),
    lintegral_congr_ae (h.mono fun ω (hω : f ω = g ω) =>
      show ((-f ω) ⊔ 0).toENNReal = ((-g ω) ⊔ 0).toENNReal by rw [hω])]
theorem ereal_add4 (a b c d : ℝ≥0∞) :
    ((a : EReal) + -(b : EReal)) + ((c : EReal) + -(d : EReal)) =
      ((c + a : ℝ≥0∞) : EReal) + -((d + b : ℝ≥0∞) : EReal) := by
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_add,
    EReal.neg_add (Or.inl (by simp)) (Or.inr (by simp)), sub_eq_add_neg,
    add_comm (-(d : EReal)) (-(b : EReal)), add_assoc, add_assoc, add_left_comm (-(b : EReal)), add_left_comm (a : EReal)]
theorem Kh_mono (M : JumpModel E U) (f : DecisionRule E U) {h h' : E → ℝ≥0∞} (hle : h ≤ h') :
    Kh M f h ≤ Kh M f h' := fun z => lintegral_mono fun z' => hle z'
theorem Psi_mono (M : JumpModel E U) {h h' : E → ℝ≥0∞} (hle : h ≤ h') :
    ∀ (n : ℕ) (π : ℕ → DecisionRule E U), Psi M n π h ≤ Psi M n π h'
  | 0, _ => hle
  | n + 1, π => Kh_mono M (π 0) (Psi_mono M hle n _)
theorem Psi_const_mul (M : JumpModel E U) {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : E → ℝ≥0∞) :
    ∀ (n : ℕ) (π : ℕ → DecisionRule E U),
      Psi M n π (fun z => c * h z) = fun z => c * Psi M n π h z
  | 0, _ => rfl
  | n + 1, π => by
    show Kh M (π 0) (Psi M n (fun k => π (k + 1)) (fun z => c * h z)) = _
    rw [Psi_const_mul M hc h n]
    funext z
    exact lintegral_const_mul' c _ hc
section bounds
variable (M : JumpModel E U) (b : E → ℝ)
theorem Kh_b_le (f : DecisionRule E U) (z : E) :
    Kh M f (fun z => ENNReal.ofReal (b z)) z ≤
      M.relaxedStage.alphaB b * ENNReal.ofReal (b z) ∨ 1 ≤ M.relaxedStage.alphaB b := by
  have hq : (∫⁻ z', ENNReal.ofReal (b z') ∂(M.relaxedStage.kern z (f.control z).toRelaxed)) /
      ENNReal.ofReal (b z) ≤ M.relaxedStage.alphaB b := by
    unfold StageModel.alphaB
    exact le_iSup₂ (f := fun x a => (∫⁻ z', ENNReal.ofReal (b z') ∂(M.relaxedStage.kern x a)) /
      ENNReal.ofReal (b x)) z (f.control z).toRelaxed
  change (∫⁻ z', ENNReal.ofReal (b z') ∂(M.relaxedStage.kern z (f.control z).toRelaxed)) ≤ _ ∨ _
  set I := ∫⁻ z', ENNReal.ofReal (b z') ∂(M.relaxedStage.kern z (f.control z).toRelaxed)
  by_cases h0 : ENNReal.ofReal (b z) = 0
  · by_cases hI : I = 0
    · left; rw [hI]; exact bot_le
    · right
      rw [h0, ENNReal.div_zero hI] at hq
      exact le_trans le_top hq
  · left
    calc I = I / ENNReal.ofReal (b z) * ENNReal.ofReal (b z) :=
          (ENNReal.div_mul_cancel h0 ENNReal.ofReal_ne_top).symm
      _ ≤ _ := mul_le_mul_left hq _
theorem Psi_b_le (hα : M.relaxedStage.alphaB b < 1) :
    ∀ (n : ℕ) (π : ℕ → DecisionRule E U) (z : E),
      Psi M n π (fun z => ENNReal.ofReal (b z)) z ≤
        M.relaxedStage.alphaB b ^ n * ENNReal.ofReal (b z)
  | 0, _, z => by simp [Psi]
  | n + 1, π, z => by
    have hA : M.relaxedStage.alphaB b ^ n ≠ ⊤ :=
      ENNReal.pow_ne_top (ne_top_of_lt hα)
    calc Psi M (n + 1) π (fun z => ENNReal.ofReal (b z)) z
        = Kh M (π 0) (Psi M n (fun k => π (k + 1)) (fun z => ENNReal.ofReal (b z))) z := rfl
      _ ≤ Kh M (π 0) (fun z => M.relaxedStage.alphaB b ^ n * ENNReal.ofReal (b z)) z :=
          Kh_mono M (π 0) (fun z' => Psi_b_le hα n _ z') z
      _ = M.relaxedStage.alphaB b ^ n * Kh M (π 0) (fun z => ENNReal.ofReal (b z)) z :=
          lintegral_const_mul' _ _ hA
      _ ≤ M.relaxedStage.alphaB b ^ n * (M.relaxedStage.alphaB b * ENNReal.ofReal (b z)) := by
          gcongr
          exact (Kh_b_le M b (π 0) z).resolve_right (not_le.2 hα)
      _ = _ := by rw [pow_succ]; ring
theorem rp_le (hb : M.IsUpperBounding b) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : DecisionRule E U, ∀ z, rpρ M f M.r z ≤ C * ENNReal.ofReal (b z) := by
  obtain ⟨-, hb0, cr, cQ, cφ, hcr, -, hcφ, hr, -, hφ⟩ := hb
  refine ⟨ENNReal.ofReal (cr * cφ / M.lam), ENNReal.ofReal_ne_top, fun f z => ?_⟩
  have hl := M.lam_pos
  have key : ENNReal.ofReal M.lam * rpρ M f M.r z ≤ ENNReal.ofReal (cr * (cφ * b z)) := by
    unfold rpρ
    calc ENNReal.ofReal M.lam * ∫⁻ s in Set.Ioi 0, ENNReal.ofReal (Real.exp (-(M.β + M.lam) * s)) *
          ENNReal.ofReal (M.r (gp M f z s))
        ≤ ENNReal.ofReal M.lam * ∫⁻ s in Set.Ioi 0, ENNReal.ofReal cr *
          ENNReal.ofReal (Real.exp (-(M.lam + M.β) * s) * b (M.flow (f.control z).toRelaxed z s)) := by
          refine mul_le_mul_right (lintegral_mono fun s => ?_) _
          rw [← ENNReal.ofReal_mul hcr, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          apply ENNReal.ofReal_le_ofReal
          rw [add_comm M.lam M.β]
          have h1 : M.r (gp M f z s) ≤ cr * b (M.flow (f.control z).toRelaxed z s) :=
            (le_max_left _ _).trans (hr _ _)
          have h2 := Real.exp_pos (-(M.β + M.lam) * s)
          nlinarith
      _ = ENNReal.ofReal cr * (ENNReal.ofReal M.lam * ∫⁻ s in Set.Ioi 0,
          ENNReal.ofReal (Real.exp (-(M.lam + M.β) * s) * b (M.flow (f.control z).toRelaxed z s))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
      _ ≤ ENNReal.ofReal cr * ENNReal.ofReal (cφ * b z) := by gcongr; exact hφ z _
      _ = _ := (ENNReal.ofReal_mul hcr).symm
  have hbz := hb0 z
  rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hcr hcφ) hl.le)]
  rw [show cr * cφ / M.lam * b z = cr * (cφ * b z) / M.lam by ring,
    ENNReal.ofReal_div_of_pos hl, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hl))
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact key
end bounds
theorem measurable_rneg (M : JumpModel E U) : Measurable fun p : E × U => -M.r p :=
  M.r_measurable.neg
theorem Psi_rp_le (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b)
    (hα : M.relaxedStage.alphaB b < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ) (π : ℕ → DecisionRule E U) (f : DecisionRule E U) (z : E),
      Psi M k π (rpρ M f M.r) z ≤ C * (M.relaxedStage.alphaB b ^ k * ENNReal.ofReal (b z)) := by
  obtain ⟨C, hC, hCle⟩ := rp_le M b hb
  refine ⟨C, hC, fun k π f z => ?_⟩
  have h1 : Psi M k π (rpρ M f M.r) z ≤ Psi M k π (fun z' => C * ENNReal.ofReal (b z')) z :=
    Psi_mono M (fun z' => hCle f z') k π z
  refine h1.trans ?_
  rw [Psi_const_mul M hC (fun z => ENNReal.ofReal (b z)) k π]
  exact mul_le_mul_right (Psi_b_le M b hα k π z) _
theorem J_lin (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b)
    (hα : M.relaxedStage.alphaB b < 1) :
    ∀ (n : ℕ) (π : ℕ → DecisionRule E U) (z : E),
      M.stage.J n (fun k => (π k).control) z =
        ((∑ k ∈ Finset.range n, Psi M k π (rpρ M (π k) M.r) z : ℝ≥0∞) : EReal) +
          -((∑ k ∈ Finset.range n, Psi M k π (rpρ M (π k) (fun p => -M.r p)) z : ℝ≥0∞) : EReal)
  | 0, _, _ => by simp [StageModel.J]
  | n + 1, π, z => by
    obtain ⟨C, hC, hCle⟩ := Psi_rp_le M b hb hα
    have hA : M.relaxedStage.alphaB b ≠ ⊤ := ne_top_of_lt hα
    have ih := fun z' => J_lin M b hb hα n (fun k => π (k + 1)) z'
    show M.stage.L (M.stage.J n fun k => (π (k + 1)).control) z ((π 0).control z) = _
    unfold StageModel.L
    rw [show (M.stage.J n fun k => (π (k + 1)).control) = _ from funext ih, rew_eq]
    have hmP : ∀ (g : DecisionRule E U → E × U → ℝ), (∀ f, Measurable (g f)) →
        Measurable fun z' => ∑ k ∈ Finset.range n,
          Psi M k (fun k => π (k + 1)) (rpρ M (π (k + 1)) (g (π (k + 1)))) z' := by
      intro g hg
      exact Finset.measurable_sum _ fun k _ =>
        measurable_Psi M (measurable_rpρ M _ (hg _)) k _
    have hint : ∀ (g : DecisionRule E U → E × U → ℝ), (∀ f, Measurable (g f)) →
        ∫⁻ z', (∑ k ∈ Finset.range n,
          Psi M k (fun k => π (k + 1)) (rpρ M (π (k + 1)) (g (π (k + 1)))) z')
          ∂(M.stage.kern z ((π 0).control z)) =
        ∑ k ∈ Finset.range n, Psi M (k + 1) π (rpρ M (π (k + 1)) (g (π (k + 1)))) z := by
      intro g hg
      rw [lintegral_finsetSum _ fun k _ => measurable_Psi M (measurable_rpρ M _ (hg _)) k _]
      rfl
    have hfin : ∫⁻ z', (∑ k ∈ Finset.range n,
          Psi M k (fun k => π (k + 1)) (rpρ M (π (k + 1)) ((fun _ => M.r) (π (k + 1)))) z')
          ∂(M.stage.kern z ((π 0).control z)) ≠ ⊤ := by
      rw [hint (fun _ => M.r) (fun _ => M.r_measurable)]
      refine ENNReal.sum_ne_top.2 fun k _ => ne_top_of_le_ne_top ?_ (hCle (k + 1) π (π (k + 1)) z)
      exact ENNReal.mul_ne_top hC (ENNReal.mul_ne_top (ENNReal.pow_ne_top hA) ENNReal.ofReal_ne_top)
    rw [ereal_lin _ (hmP (fun _ => M.r) (fun _ => M.r_measurable))
      (hmP (fun _ p => -M.r p) (fun _ => measurable_rneg M)) hfin,
      hint (fun _ => M.r) (fun _ => M.r_measurable),
      hint (fun _ p => -M.r p) (fun _ => measurable_rneg M), ereal_add4,
      Finset.sum_range_succ' (fun k => Psi M k π (rpρ M (π k) M.r) z),
      Finset.sum_range_succ' (fun k => Psi M k π (rpρ M (π k) (fun p => -M.r p)) z)]
    rfl
theorem jumpIndex_eq {ω : ℕ → ℝ × E} (hinc : ∀ n, (ω n).1 < (ω (n + 1)).1) {n : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ico (ω n).1 (ω (n + 1)).1) : jumpIndex ω t = n := by
  have hmono : StrictMono fun k => (ω k).1 := strictMono_nat_of_lt_succ hinc
  have : {k | (ω k).1 ≤ t} = Set.Iic n := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_Iic]
    constructor
    · intro hk
      by_contra h
      have : (ω (n + 1)).1 ≤ (ω k).1 := hmono.monotone (by omega)
      exact absurd (lt_of_lt_of_le ht.2 this) (not_lt.2 hk)
    · intro hk
      exact (hmono.monotone hk).trans ht.1
  unfold jumpIndex
  rw [this, csSup_Iic]
theorem iUnion_Ico {ω : ℕ → ℝ × E} (h0 : (ω 0).1 = 0) (hinc : ∀ n, (ω n).1 < (ω (n + 1)).1)
    (htend : Tendsto (fun n => (ω n).1) atTop atTop) :
    (⋃ n, Set.Ico (ω n).1 (ω (n + 1)).1) = Set.Ici 0 := by
  have hmono : StrictMono fun k => (ω k).1 := strictMono_nat_of_lt_succ hinc
  ext t
  simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici]
  constructor
  · rintro ⟨n, h1, -⟩
    rw [← h0]
    exact (hmono.monotone (Nat.zero_le n)).trans h1
  · intro ht
    have hex : ∃ m, t < (ω m).1 := (htend.eventually_gt_atTop t).exists
    classical
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m := ⟨_, rfl⟩
    have hspec := Nat.find_spec hex
    rw [hm] at hspec
    cases m with
    | zero => rw [h0] at hspec; exact absurd ht (not_le.2 hspec)
    | succ n =>
      refine ⟨n, ?_, hspec⟩
      have := Nat.find_min hex (show n < Nat.find hex by omega)
      exact not_lt.1 this
theorem lintegral_Ico_shift (a b : ℝ) (F : ℝ → ℝ≥0∞) :
    ∫⁻ t in Set.Ico a b, F t = ∫⁻ s, (Set.Ico 0 (b - a)).indicator (fun s => F (a + s)) s := by
  rw [← lintegral_indicator measurableSet_Ico,
    ← lintegral_add_left_eq_self (fun t => (Set.Ico a b).indicator F t) a]
  congr 1
  funext s
  by_cases hs : s ∈ Set.Ico 0 (b - a)
  · have : a + s ∈ Set.Ico a b := by
      simp only [Set.mem_Ico] at hs ⊢; constructor <;> linarith
    simp [Set.indicator_of_mem hs, Set.indicator_of_mem this]
  · have : a + s ∉ Set.Ico a b := by
      simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hs ⊢
      rcases hs with hs | hs
      · left; linarith
      · right; linarith
    simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem this]
noncomputable def Aρ (M : JumpModel E U) (π : ℕ → DecisionRule E U) (ρ : E × U → ℝ)
    (ω : ℕ → ℝ × E) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-M.β * t) * ρ (M.X π ω t, M.control π ω t))
theorem Aρ_eq (M : JumpModel E U) (π : ℕ → DecisionRule E U) (ρ : E × U → ℝ)
    {ω : ℕ → ℝ × E} (h0 : (ω 0).1 = 0) (hinc : ∀ n, (ω n).1 < (ω (n + 1)).1)
    (htend : Tendsto (fun n => (ω n).1) atTop atTop) :
    Aρ M π ρ ω = ∑' n, piece M (π n) ρ (ω n) (ω (n + 1)) := by
  unfold Aρ
  have hd : Pairwise (Function.onFun Disjoint fun n => Set.Ico (ω n).1 (ω (n + 1)).1) := by
    have := (strictMono_nat_of_lt_succ hinc).monotone.pairwise_disjoint_on_Ico_succ
    simpa only [Order.succ_eq_add_one] using this
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici, ← iUnion_Ico h0 hinc htend,
    lintegral_iUnion (fun n => measurableSet_Ico) hd]
  congr 1
  funext n
  rw [setLIntegral_congr_fun measurableSet_Ico (g := fun t => ENNReal.ofReal
      (Real.exp (-M.β * t) * ρ (gp M (π n) (ω n).2 (t - (ω n).1))))]
  · rw [lintegral_Ico_shift]
    unfold piece
    congr 1
    funext s
    simp only [add_sub_cancel_left]
  · intro t ht
    simp only [JumpModel.X, JumpModel.control, jumpIndex_eq hinc ht]
    rfl
theorem lintegral_piece (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) {ρ : E × U → ℝ}
    (hρ : Measurable ρ) (n : ℕ) :
    ∫⁻ ω, piece M (π n) ρ (ω n) (ω (n + 1)) ∂(M.law π x) = Psi M n π (rpρ M (π n) ρ) x := by
  have hp : Measurable fun ω : ℕ → ℝ × E => (ω n, ω (n + 1)) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
  have hpc := measurable_piece M (π n) hρ
  rw [← lintegral_map hpc hp, law_map_pair, Measure.lintegral_compProd hpc]
  simp only
  simp_rw [piece_step M (π n) hρ]
  exact W_eq_Psi M π x n (measurable_rpρ M (π n) hρ)
theorem inner_eq (M : JumpModel E U) (π : ℕ → DecisionRule E U) (ω : ℕ → ℝ × E) :
    erealIntegral (volume.restrict (Set.Ioi (0 : ℝ))) (fun t =>
      ((Real.exp (-M.β * t) * M.r (M.X π ω t, M.control π ω t) : ℝ) : EReal)) =
      ((Aρ M π M.r ω : ℝ≥0∞) : EReal) + -((Aρ M π (fun p => -M.r p) ω : ℝ≥0∞) : EReal) := by
  unfold erealIntegral Aρ
  simp only [pos_coe, neg_coe, mul_neg]
noncomputable def Ap (M : JumpModel E U) (π : ℕ → DecisionRule E U) (ρ : E × U → ℝ)
    (ω : ℕ → ℝ × E) : ℝ≥0∞ :=
  ∑' n, piece M (π n) ρ (ω n) (ω (n + 1))
theorem measurable_piece_n (M : JumpModel E U) (π : ℕ → DecisionRule E U) {ρ : E × U → ℝ}
    (hρ : Measurable ρ) (n : ℕ) :
    Measurable fun ω : ℕ → ℝ × E => piece M (π n) ρ (ω n) (ω (n + 1)) := by
  have hp : Measurable fun ω : ℕ → ℝ × E => (ω n, ω (n + 1)) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
  exact (measurable_piece M (π n) hρ).comp
    (f := fun ω : ℕ → ℝ × E => (ω n, ω (n + 1)))
    (g := fun p : (ℝ × E) × (ℝ × E) => piece M (π n) ρ p.1 p.2) hp
theorem measurable_Ap (M : JumpModel E U) (π : ℕ → DecisionRule E U) {ρ : E × U → ℝ}
    (hρ : Measurable ρ) : Measurable (Ap M π ρ) := by
  unfold Ap
  exact Measurable.tsum fun n => measurable_piece_n M π hρ n
theorem lintegral_Ap (M : JumpModel E U) (π : ℕ → DecisionRule E U) (x : E) {ρ : E × U → ℝ}
    (hρ : Measurable ρ) :
    ∫⁻ ω, Ap M π ρ ω ∂(M.law π x) = ∑' n, Psi M n π (rpρ M (π n) ρ) x := by
  unfold Ap
  rw [lintegral_tsum fun n => (measurable_piece_n M π hρ n).aemeasurable]
  congr 1
  funext n
  exact lintegral_piece M π x hρ n
theorem tsum_fin (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b)
    (hα : M.relaxedStage.alphaB b < 1) (π : ℕ → DecisionRule E U) (x : E) :
    ∑' n, Psi M n π (rpρ M (π n) M.r) x ≠ ⊤ := by
  obtain ⟨C, hC, hle⟩ := Psi_rp_le M b hb hα
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => hle n π (π n) x)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  refine ENNReal.mul_ne_top hC (ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top)
  exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hα).ne'
theorem Jinf_eq (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b)
    (hα : M.relaxedStage.alphaB b < 1) (π : ℕ → DecisionRule E U) (x : E) :
    M.stage.Jinf (fun n => (π n).control) x =
      ((∑' n, Psi M n π (rpρ M (π n) M.r) x : ℝ≥0∞) : EReal) +
        -((∑' n, Psi M n π (rpρ M (π n) (fun p => -M.r p)) x : ℝ≥0∞) : EReal) := by
  unfold StageModel.Jinf
  simp_rw [J_lin M b hb hα _ π x]
  apply Tendsto.limsup_eq
  have h1 := (continuous_coe_ennreal_ereal.tendsto _).comp
    (ENNReal.tendsto_nat_tsum fun n => Psi M n π (rpρ M (π n) M.r) x)
  have h2 := (continuous_neg.tendsto _).comp ((continuous_coe_ennreal_ereal.tendsto _).comp
    (ENNReal.tendsto_nat_tsum fun n => Psi M n π (rpρ M (π n) (fun p => -M.r p)) x))
  have hfin := tsum_fin M b hb hα π x
  have hne1 : ((∑' n, Psi M n π (rpρ M (π n) M.r) x : ℝ≥0∞) : EReal) ≠ ⊤ := by
    simpa [EReal.coe_ennreal_eq_top_iff] using hfin
  have hne2 : ((∑' n, Psi M n π (rpρ M (π n) M.r) x : ℝ≥0∞) : EReal) ≠ ⊥ :=
    EReal.coe_ennreal_ne_bot _
  exact ((EReal.continuousAt_add (Or.inl hne1) (Or.inl hne2)).tendsto).comp (h1.prodMk_nhds h2)
theorem Vpi_eq (M : JumpModel E U) (b : E → ℝ) (hb : M.IsUpperBounding b)
    (hα : M.relaxedStage.alphaB b < 1) (π : ℕ → DecisionRule E U) (x : E) :
    M.Vpi π x = M.stage.Jinf (fun n => (π n).control) x := by
  rw [Jinf_eq M b hb hα π x]
  unfold JumpModel.Vpi
  simp_rw [inner_eq]
  have hr := M.r_measurable
  have hnr : Measurable fun p => -M.r p := hr.neg
  rw [erealIntegral_congr_ae (M.law π x)
    (g := fun ω => ((Ap M π M.r ω : ℝ≥0∞) : EReal) + -((Ap M π (fun p => -M.r p) ω : ℝ≥0∞) : EReal))]
  · rw [ereal_lin _ (measurable_Ap M π hr) (measurable_Ap M π hnr),
      lintegral_Ap M π x hr, lintegral_Ap M π x hnr]
    rw [lintegral_Ap M π x hr]
    exact tsum_fin M b hb hα π x
  · filter_upwards [ae_jumpTimes M π x] with ω hω
    rw [Aρ_eq M π M.r hω.1 hω.2.1 hω.2.2, Aρ_eq M π _ hω.1 hω.2.1 hω.2.2]
    rfl
end BauerleRiederMDP.PDMDP.PD.Vp
namespace BauerleRiederMDP.PDMDP.PD
theorem Vpi_eq_Jinf_core {E U : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace U] (M : JumpModel E U) (b : E → ℝ)
    (hb : M.IsUpperBounding b) (hα : M.relaxedStage.alphaB b < 1)
    (π : ℕ → DecisionRule E U) (x : E) :
    M.Vpi π x = M.stage.Jinf (fun n => (π n).control) x := by
  exact Vp.Vpi_eq M b hb hα π x
end BauerleRiederMDP.PDMDP.PD


open MeasureTheory ProbabilityTheory Filter Topology
open BauerleRiederMDP.PDMDP
open MDPFinance.PDMDP (erealIntegral IBbPlus)

theorem solution {E U : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace U] (M : JumpModel E U) (b : E → ℝ)
    (hb : M.IsUpperBounding b) (hα : M.relaxedStage.alphaB b < 1)
    (π : ℕ → DecisionRule E U) (x : E) :
    M.Vpi π x = M.stage.Jinf (fun n => (π n).control) x := by
  apply BauerleRiederMDP.PDMDP.PD.Vpi_eq_Jinf_core <;> assumption
