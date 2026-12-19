-- Prove2me | solution 1 for PriorAgnosticAgg.Reg_symmetrize
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:28:30.303052+00:00
-- url     : https://prove2.me/submissions/108e9fb7-9039-42b6-a608-8b563213cdfe

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_43.hex_2d.Def_PriorAgnosticAgg_SymInst
import Theorems.hex_11.hex_d6.Thm_PriorAgnosticAgg_Reg_convex

universe u
namespace PriorAgnosticAgg
open MeasureTheory Set

/-- Conditional expectations commute with measurable equivalences. -/
theorem condExp_comp_equiv {X Y : Type*} (m : MeasurableSpace Y) [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) [IsFiniteMeasure μ] (hm : m ≤ mY)
    (g : Y → ℝ) (hg : Integrable g (μ.map e)) :
    condExp (m.comap e) μ (g ∘ e) =ᵐ[μ] (condExp m (μ.map e) g) ∘ e := by
  have hm' : m.comap e ≤ mX := (MeasurableSpace.comap_mono hm).trans e.measurable.comap_le
  have hge : Integrable (g ∘ e) μ := (integrable_map_equiv e g).mp hg
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm' hge ?_ ?_ ?_
  · intro s _ _
    exact ((integrable_map_equiv e _).mp integrable_condExp).integrableOn
  · rintro s ⟨t, ht, rfl⟩ _
    have h1 := setIntegral_map_equiv (μ := μ) e (condExp m (μ.map e) g) t
    have h2 := setIntegral_map_equiv (μ := μ) e g t
    simp only [Function.comp_apply]
    rw [← h1, ← h2, setIntegral_condExp hm hg ht]
  · exact (stronglyMeasurable_condExp.comp_measurable (comap_measurable e)).aestronglyMeasurable

namespace Instance
variable (I : Instance.{u})

lemma theta_mem' (p : Bool × I.S₁ × I.S₂) : I.theta p ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h0, h12, h1⟩ := I.hθ
  unfold theta stateVal; split_ifs <;> constructor <;> linarith

lemma integrable_theta' : Integrable I.theta I.law :=
  Integrable.of_bound ((Measurable.of_discrete (f := fun b : Bool => if b then I.θ₂ else I.θ₁)).comp
    measurable_fst).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      have := I.theta_mem' p; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])

end Instance

lemma swap_theta (I : Instance.{u}) : (swapInst I).theta ∘ (swapEquiv I.S₁ I.S₂) = I.theta := rfl

lemma swap_sigma₁ (I : Instance.{u}) :
    (swapInst I).sigma₁.comap (swapEquiv I.S₁ I.S₂) = I.sigma₂ := by
  exact MeasurableSpace.comap_comp

lemma swap_sigma₂ (I : Instance.{u}) :
    (swapInst I).sigma₂.comap (swapEquiv I.S₁ I.S₂) = I.sigma₁ := by
  exact MeasurableSpace.comap_comp

lemma swap_sigma₁₂ (I : Instance.{u}) :
    (swapInst I).sigma₁₂.comap (swapEquiv I.S₁ I.S₂) = I.sigma₁₂ := by
  show MeasurableSpace.comap (swapEquiv I.S₁ I.S₂)
      (MeasurableSpace.comap (fun p : Bool × I.S₂ × I.S₁ => p.2) (inferInstance : MeasurableSpace (I.S₂ × I.S₁)))
    = MeasurableSpace.comap (fun p : Bool × I.S₁ × I.S₂ => p.2) (inferInstance : MeasurableSpace (I.S₁ × I.S₂))
  rw [MeasurableSpace.comap_comp]
  have : (fun p : Bool × I.S₂ × I.S₁ => p.2) ∘ (swapEquiv I.S₁ I.S₂)
      = (MeasurableEquiv.prodComm : (I.S₁ × I.S₂) ≃ᵐ (I.S₂ × I.S₁)) ∘ (fun p : Bool × I.S₁ × I.S₂ => p.2) := rfl
  rw [this, ← MeasurableSpace.comap_comp, MeasurableEquiv.prodComm.measurableEmbedding.comap_eq]

lemma swap_report₁ (I : Instance.{u}) :
    (swapInst I).report₁ ∘ (swapEquiv I.S₁ I.S₂) =ᵐ[I.law] I.report₂ := by
  have h := condExp_comp_equiv (swapInst I).sigma₁ (swapEquiv I.S₁ I.S₂) I.law (measurable_fst.comp measurable_snd).comap_le
    (swapInst I).theta (swapInst I).integrable_theta'
  erw [swap_sigma₁] at h
  exact h.symm

lemma swap_report₂ (I : Instance.{u}) :
    (swapInst I).report₂ ∘ (swapEquiv I.S₁ I.S₂) =ᵐ[I.law] I.report₁ := by
  have h := condExp_comp_equiv (swapInst I).sigma₂ (swapEquiv I.S₁ I.S₂) I.law (measurable_snd.comp measurable_snd).comap_le
    (swapInst I).theta (swapInst I).integrable_theta'
  erw [swap_sigma₂] at h
  exact h.symm

lemma swap_bayes (I : Instance.{u}) :
    (swapInst I).bayes ∘ (swapEquiv I.S₁ I.S₂) =ᵐ[I.law] I.bayes := by
  have h := condExp_comp_equiv (swapInst I).sigma₁₂ (swapEquiv I.S₁ I.S₂) I.law measurable_snd.comap_le
    (swapInst I).theta (swapInst I).integrable_theta'
  erw [swap_sigma₁₂] at h
  exact h.symm

namespace Instance
variable (I : Instance.{u})
lemma integrable_highInd' : Integrable I.highInd I.law :=
  Integrable.of_bound ((Measurable.of_discrete (f := fun b : Bool => if b then (1:ℝ) else 0)).comp
    measurable_fst).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      unfold highInd; split_ifs <;> simp)
end Instance

lemma swap_hi_1 (I : Instance.{u}) :
    (condExp (swapInst I).sigma₁ (swapInst I).law (swapInst I).highInd) ∘ (swapEquiv I.S₁ I.S₂)
      =ᵐ[I.law] condExp I.sigma₂ I.law I.highInd := by
  have h := condExp_comp_equiv (swapInst I).sigma₁ (swapEquiv I.S₁ I.S₂) I.law (measurable_fst.comp measurable_snd).comap_le
    (swapInst I).highInd (swapInst I).integrable_highInd'
  erw [swap_sigma₁] at h
  exact h.symm

lemma swap_hi_2 (I : Instance.{u}) :
    (condExp (swapInst I).sigma₂ (swapInst I).law (swapInst I).highInd) ∘ (swapEquiv I.S₁ I.S₂)
      =ᵐ[I.law] condExp I.sigma₁ I.law I.highInd := by
  have h := condExp_comp_equiv (swapInst I).sigma₂ (swapEquiv I.S₁ I.S₂) I.law (measurable_snd.comp measurable_snd).comap_le
    (swapInst I).highInd (swapInst I).integrable_highInd'
  erw [swap_sigma₂] at h
  exact h.symm

lemma swap_hi_12 (I : Instance.{u}) :
    (condExp (swapInst I).sigma₁₂ (swapInst I).law (swapInst I).highInd) ∘ (swapEquiv I.S₁ I.S₂)
      =ᵐ[I.law] condExp I.sigma₁₂ I.law I.highInd := by
  have h := condExp_comp_equiv (swapInst I).sigma₁₂ (swapEquiv I.S₁ I.S₂) I.law measurable_snd.comap_le
    (swapInst I).highInd (swapInst I).integrable_highInd'
  erw [swap_sigma₁₂] at h
  exact h.symm

/-- Exchanging the experts preserves the Blackwell order (the better-informed expert changes name). -/
theorem swap_isBlackwellOrdered (I : Instance.{u}) (h : I.IsBlackwellOrdered) :
    (swapInst I).IsBlackwellOrdered := by
  have E := (swapEquiv I.S₁ I.S₂).measurableEmbedding
  rcases h with h | h
  · right
    change ∀ᵐ q ∂(I.law.map (swapEquiv I.S₁ I.S₂)), _
    rw [E.ae_map_iff]
    filter_upwards [swap_hi_12 I, swap_hi_1 I, h] with p h1 h2 h3
    exact h1.trans (h3.trans h2.symm)
  · left
    change ∀ᵐ q ∂(I.law.map (swapEquiv I.S₁ I.S₂)), _
    rw [E.ae_map_iff]
    filter_upwards [swap_hi_12 I, swap_hi_2 I, h] with p h1 h2 h3
    exact h1.trans (h3.trans h2.symm)

lemma swap_law_rect (I : Instance.{u}) (b : Bool) (B₁ : Set I.S₂) (B₂ : Set I.S₁) (hB₁ : MeasurableSet B₁)
    (hB₂ : MeasurableSet B₂) :
    (I.law.map (swapEquiv I.S₁ I.S₂)) ({b} ×ˢ B₁ ×ˢ B₂) = I.law ({b} ×ˢ B₂ ×ˢ B₁) := by
  rw [Measure.map_apply (swapEquiv I.S₁ I.S₂).measurable ((measurableSet_singleton b).prod (hB₁.prod hB₂))]
  congr 1
  ext ⟨c, s₁, s₂⟩
  simp only [Set.mem_preimage, swapEquiv_apply, Set.mem_prod, Set.mem_singleton_iff]
  tauto

/-- Exchanging the experts preserves conditional independence. -/
theorem swap_isCI (I : Instance.{u}) (h : I.IsCI) : (swapInst I).IsCI := by
  intro b A₁ A₂ hA₁ hA₂
  have E := swapEquiv I.S₁ I.S₂
  have pre : ∀ (B₁ : Set (swapInst I).S₁) (B₂ : Set (swapInst I).S₂), MeasurableSet B₁ → MeasurableSet B₂ →
      (swapInst I).law ({b} ×ˢ B₁ ×ˢ B₂) = I.law ({b} ×ˢ B₂ ×ˢ B₁) := by
    intro B₁ B₂ hB₁ hB₂
    exact swap_law_rect I b B₁ B₂ hB₁ hB₂
  rw [pre A₁ A₂ hA₁ hA₂, pre univ univ MeasurableSet.univ MeasurableSet.univ,
    pre A₁ univ hA₁ MeasurableSet.univ, pre univ A₂ MeasurableSet.univ hA₂]
  exact (h b A₂ A₁ hA₂ hA₁).trans (mul_comm _ _)

/-- **Expert-relabelling invariance.** Exchanging the two experts and the arguments of the aggregator
leaves the regret unchanged: `L(f^⇄ | Θ, π^⇄) = L(f | Θ, π)` with `f^⇄(x₁, x₂) = f(x₂, x₁)`. -/
theorem regret_swap (f : ℝ → ℝ → ℝ) (I : Instance.{u}) :
    regret (fun x₁ x₂ => f x₂ x₁) (swapInst I) = regret f I := by
  unfold regret
  change ∫ q, _ ∂(I.law.map (swapEquiv I.S₁ I.S₂)) = _
  rw [integral_map_equiv]
  refine integral_congr_ae ?_
  filter_upwards [swap_report₁ I, swap_report₂ I, swap_bayes I] with p h1 h2 hb
  have h1' : (swapInst I).report₁ (swapEquiv I.S₁ I.S₂ p) = I.report₂ p := h1
  have h2' : (swapInst I).report₂ (swapEquiv I.S₁ I.S₂ p) = I.report₁ p := h2
  have hb' : (swapInst I).bayes (swapEquiv I.S₁ I.S₂ p) = I.bayes p := hb
  have ht : (swapInst I).theta (swapEquiv I.S₁ I.S₂ p) = I.theta p := rfl
  show outcomeLoss (f ((swapInst I).report₂ (swapEquiv I.S₁ I.S₂ p)) ((swapInst I).report₁ (swapEquiv I.S₁ I.S₂ p)))
      ((swapInst I).theta (swapEquiv I.S₁ I.S₂ p)) - outcomeLoss ((swapInst I).bayes (swapEquiv I.S₁ I.S₂ p))
      ((swapInst I).theta (swapEquiv I.S₁ I.S₂ p)) = _
  rw [h1', h2', hb', ht]

lemma flip_theta (I : Instance.{u}) :
    (flipInst I).theta ∘ (flipEquiv I.S₁ I.S₂) = fun p => 1 - I.theta p := by
  funext ⟨c, s₁, s₂⟩
  cases c <;> rfl

lemma flip_highInd (I : Instance.{u}) :
    (flipInst I).highInd ∘ (flipEquiv I.S₁ I.S₂) = fun p => 1 - I.highInd p := by
  funext ⟨c, s₁, s₂⟩
  show (if (!c) = true then (1:ℝ) else 0) = 1 - (if c = true then 1 else 0)
  cases c <;> simp

lemma flip_sigma₁ (I : Instance.{u}) :
    (flipInst I).sigma₁.comap (flipEquiv I.S₁ I.S₂) = I.sigma₁ := MeasurableSpace.comap_comp

lemma flip_sigma₂ (I : Instance.{u}) :
    (flipInst I).sigma₂.comap (flipEquiv I.S₁ I.S₂) = I.sigma₂ := MeasurableSpace.comap_comp

lemma flip_sigma₁₂ (I : Instance.{u}) :
    (flipInst I).sigma₁₂.comap (flipEquiv I.S₁ I.S₂) = I.sigma₁₂ := MeasurableSpace.comap_comp

lemma condExp_one_sub {X : Type*} (m : MeasurableSpace X) [mX : MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (hm : m ≤ mX) (g : X → ℝ) (hg : Integrable g μ) :
    condExp m μ (fun p => 1 - g p) =ᵐ[μ] fun p => 1 - condExp m μ g p := by
  have h := condExp_sub (m := m) (integrable_const (1:ℝ)) hg
  rw [condExp_const hm] at h
  exact h

namespace Instance
variable (I : Instance.{u})
lemma sigma₁_le' : I.sigma₁ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  (measurable_fst.comp measurable_snd).comap_le
lemma sigma₂_le' : I.sigma₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  (measurable_snd.comp measurable_snd).comap_le
lemma sigma₁₂_le' : I.sigma₁₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  measurable_snd.comap_le
end Instance

lemma flip_report₁ (I : Instance.{u}) :
    (flipInst I).report₁ ∘ (flipEquiv I.S₁ I.S₂) =ᵐ[I.law] fun p => 1 - I.report₁ p := by
  have h := condExp_comp_equiv (flipInst I).sigma₁ (flipEquiv I.S₁ I.S₂) I.law (measurable_fst.comp measurable_snd).comap_le
    (flipInst I).theta (flipInst I).integrable_theta'
  erw [flip_sigma₁, flip_theta] at h
  exact h.symm.trans (condExp_one_sub I.sigma₁ I.law I.sigma₁_le' I.theta I.integrable_theta')

lemma flip_report₂ (I : Instance.{u}) :
    (flipInst I).report₂ ∘ (flipEquiv I.S₁ I.S₂) =ᵐ[I.law] fun p => 1 - I.report₂ p := by
  have h := condExp_comp_equiv (flipInst I).sigma₂ (flipEquiv I.S₁ I.S₂) I.law (measurable_snd.comp measurable_snd).comap_le
    (flipInst I).theta (flipInst I).integrable_theta'
  erw [flip_sigma₂, flip_theta] at h
  exact h.symm.trans (condExp_one_sub I.sigma₂ I.law I.sigma₂_le' I.theta I.integrable_theta')

lemma flip_bayes (I : Instance.{u}) :
    (flipInst I).bayes ∘ (flipEquiv I.S₁ I.S₂) =ᵐ[I.law] fun p => 1 - I.bayes p := by
  have h := condExp_comp_equiv (flipInst I).sigma₁₂ (flipEquiv I.S₁ I.S₂) I.law measurable_snd.comap_le
    (flipInst I).theta (flipInst I).integrable_theta'
  erw [flip_sigma₁₂, flip_theta] at h
  exact h.symm.trans (condExp_one_sub I.sigma₁₂ I.law I.sigma₁₂_le' I.theta I.integrable_theta')

lemma flip_hi_1 (I : Instance.{u}) :
    (condExp (flipInst I).sigma₁ (flipInst I).law (flipInst I).highInd) ∘ (flipEquiv I.S₁ I.S₂)
      =ᵐ[I.law] fun p => 1 - condExp I.sigma₁ I.law I.highInd p := by
  have h := condExp_comp_equiv (flipInst I).sigma₁ (flipEquiv I.S₁ I.S₂) I.law (measurable_fst.comp measurable_snd).comap_le
    (flipInst I).highInd (flipInst I).integrable_highInd'
  erw [flip_sigma₁, flip_highInd] at h
  exact h.symm.trans (condExp_one_sub I.sigma₁ I.law I.sigma₁_le' I.highInd I.integrable_highInd')

lemma flip_hi_2 (I : Instance.{u}) :
    (condExp (flipInst I).sigma₂ (flipInst I).law (flipInst I).highInd) ∘ (flipEquiv I.S₁ I.S₂)
      =ᵐ[I.law] fun p => 1 - condExp I.sigma₂ I.law I.highInd p := by
  have h := condExp_comp_equiv (flipInst I).sigma₂ (flipEquiv I.S₁ I.S₂) I.law (measurable_snd.comp measurable_snd).comap_le
    (flipInst I).highInd (flipInst I).integrable_highInd'
  erw [flip_sigma₂, flip_highInd] at h
  exact h.symm.trans (condExp_one_sub I.sigma₂ I.law I.sigma₂_le' I.highInd I.integrable_highInd')

lemma flip_hi_12 (I : Instance.{u}) :
    (condExp (flipInst I).sigma₁₂ (flipInst I).law (flipInst I).highInd) ∘ (flipEquiv I.S₁ I.S₂)
      =ᵐ[I.law] fun p => 1 - condExp I.sigma₁₂ I.law I.highInd p := by
  have h := condExp_comp_equiv (flipInst I).sigma₁₂ (flipEquiv I.S₁ I.S₂) I.law measurable_snd.comap_le
    (flipInst I).highInd (flipInst I).integrable_highInd'
  erw [flip_sigma₁₂, flip_highInd] at h
  exact h.symm.trans (condExp_one_sub I.sigma₁₂ I.law I.sigma₁₂_le' I.highInd I.integrable_highInd')

/-- **State-relabelling invariance.** Mirroring the states `θ ↦ 1 − θ` and replacing the aggregator by its
dual `f^*(x₁, x₂) = 1 − f(1 − x₁, 1 − x₂)` leaves the regret unchanged. -/
theorem regret_flip (f : ℝ → ℝ → ℝ) (I : Instance.{u}) :
    regret (fun x₁ x₂ => 1 - f (1 - x₁) (1 - x₂)) (flipInst I) = regret f I := by
  unfold regret
  change ∫ q, _ ∂(I.law.map (flipEquiv I.S₁ I.S₂)) = _
  rw [integral_map_equiv]
  refine integral_congr_ae ?_
  filter_upwards [flip_report₁ I, flip_report₂ I, flip_bayes I] with p h1 h2 hb
  have h1' : (flipInst I).report₁ (flipEquiv I.S₁ I.S₂ p) = 1 - I.report₁ p := h1
  have h2' : (flipInst I).report₂ (flipEquiv I.S₁ I.S₂ p) = 1 - I.report₂ p := h2
  have hb' : (flipInst I).bayes (flipEquiv I.S₁ I.S₂ p) = 1 - I.bayes p := hb
  have ht : (flipInst I).theta (flipEquiv I.S₁ I.S₂ p) = 1 - I.theta p := congrFun (flip_theta I) p
  show outcomeLoss (1 - f (1 - (flipInst I).report₁ (flipEquiv I.S₁ I.S₂ p))
      (1 - (flipInst I).report₂ (flipEquiv I.S₁ I.S₂ p)))
      ((flipInst I).theta (flipEquiv I.S₁ I.S₂ p)) - outcomeLoss ((flipInst I).bayes (flipEquiv I.S₁ I.S₂ p))
      ((flipInst I).theta (flipEquiv I.S₁ I.S₂ p)) = _
  rw [h1', h2', hb', ht, sub_sub_cancel, sub_sub_cancel]
  unfold outcomeLoss; ring

lemma flip_law_rect (I : Instance.{u}) (b : Bool) (B₁ : Set I.S₁) (B₂ : Set I.S₂) (hB₁ : MeasurableSet B₁)
    (hB₂ : MeasurableSet B₂) :
    (I.law.map (flipEquiv I.S₁ I.S₂)) ({b} ×ˢ B₁ ×ˢ B₂) = I.law ({!b} ×ˢ B₁ ×ˢ B₂) := by
  rw [Measure.map_apply (flipEquiv I.S₁ I.S₂).measurable ((measurableSet_singleton b).prod (hB₁.prod hB₂))]
  congr 1
  ext ⟨c, s₁, s₂⟩
  simp only [Set.mem_preimage, flipEquiv_apply, Set.mem_prod, Set.mem_singleton_iff]
  cases c <;> cases b <;> simp

/-- Mirroring the states preserves conditional independence. -/
theorem flip_isCI (I : Instance.{u}) (h : I.IsCI) : (flipInst I).IsCI := by
  intro b A₁ A₂ hA₁ hA₂
  have pre : ∀ (B₁ : Set (flipInst I).S₁) (B₂ : Set (flipInst I).S₂), MeasurableSet B₁ → MeasurableSet B₂ →
      (flipInst I).law ({b} ×ˢ B₁ ×ˢ B₂) = I.law ({!b} ×ˢ B₁ ×ˢ B₂) := by
    intro B₁ B₂ hB₁ hB₂
    exact flip_law_rect I b B₁ B₂ hB₁ hB₂
  rw [pre A₁ A₂ hA₁ hA₂, pre univ univ MeasurableSet.univ MeasurableSet.univ,
    pre A₁ univ hA₁ MeasurableSet.univ, pre univ A₂ MeasurableSet.univ hA₂]
  exact h (!b) A₁ A₂ hA₁ hA₂

/-- Mirroring the states preserves the Blackwell order. -/
theorem flip_isBlackwellOrdered (I : Instance.{u}) (h : I.IsBlackwellOrdered) :
    (flipInst I).IsBlackwellOrdered := by
  have E := (flipEquiv I.S₁ I.S₂).measurableEmbedding
  rcases h with h | h
  · left
    change ∀ᵐ q ∂(I.law.map (flipEquiv I.S₁ I.S₂)), _
    rw [E.ae_map_iff]
    filter_upwards [flip_hi_12 I, flip_hi_2 I, h] with p h1 h2 h3
    exact h1.trans ((congrArg (fun z => 1 - z) h3).trans h2.symm)
  · right
    change ∀ᵐ q ∂(I.law.map (flipEquiv I.S₁ I.S₂)), _
    rw [E.ae_map_iff]
    filter_upwards [flip_hi_12 I, flip_hi_1 I, h] with p h1 h2 h3
    exact h1.trans ((congrArg (fun z => 1 - z) h3).trans h2.symm)


/-- `Reg_Π[f^⇄] ≤ Reg_Π[f]` for every class closed under exchanging the experts. -/
lemma Reg_swap_le (f : ℝ → ℝ → ℝ) (P : Instance.{u} → Prop) (hP : ∀ I, P I → P (swapInst I)) :
    Reg.{u} (fun x₁ x₂ => f x₂ x₁) P ≤ Reg.{u} f P := by
  refine iSup₂_le (fun I hI => ?_)
  have e : regret (fun x₁ x₂ => f x₂ x₁) I = regret f (swapInst I) :=
    (regret_swap (fun x₁ x₂ => f x₂ x₁) I).symm
  rw [e]
  exact le_iSup₂ (f := fun I (_ : P I) => ((regret f I : ℝ) : EReal)) (swapInst I) (hP I hI)

/-- `Reg_Π[f^*] ≤ Reg_Π[f]` for the dual `f^*(x₁,x₂) = 1 − f(1−x₁, 1−x₂)` and every class closed under
mirroring the states. -/
lemma Reg_flip_le (f : ℝ → ℝ → ℝ) (P : Instance.{u} → Prop) (hP : ∀ I, P I → P (flipInst I)) :
    Reg.{u} (fun x₁ x₂ => 1 - f (1 - x₁) (1 - x₂)) P ≤ Reg.{u} f P := by
  refine iSup₂_le (fun I hI => ?_)
  have hff : (fun x₁ x₂ => 1 - (fun y₁ y₂ => 1 - f (1 - y₁) (1 - y₂)) (1 - x₁) (1 - x₂)) = f := by
    funext x₁ x₂; simp
  have e : regret (fun x₁ x₂ => 1 - f (1 - x₁) (1 - x₂)) I = regret f (flipInst I) := by
    have := regret_flip (fun x₁ x₂ => 1 - f (1 - x₁) (1 - x₂)) I
    rw [hff] at this
    exact this.symm
  rw [e]
  exact le_iSup₂ (f := fun I (_ : P I) => ((regret f I : ℝ) : EReal)) (flipInst I) (hP I hI)

/-- **Relabelling invariance of the worst-case regret.** For every class `Π` closed under exchanging the
experts and under mirroring the states (e.g. all structures, conditionally independent ones, or
Blackwell-ordered ones), `Reg_Π[f^⇄] = Reg_Π[f]` and `Reg_Π[f^*] = Reg_Π[f]`, where
`f^⇄(x₁,x₂) = f(x₂,x₁)` and `f^*(x₁,x₂) = 1 − f(1−x₁, 1−x₂)`. -/
theorem Reg_relabel_eq (f : ℝ → ℝ → ℝ) (P : Instance.{u} → Prop) (hs : ∀ I, P I → P (swapInst I))
    (hfl : ∀ I, P I → P (flipInst I)) :
    Reg.{u} (fun x₁ x₂ => f x₂ x₁) P = Reg.{u} f P ∧
      Reg.{u} (fun x₁ x₂ => 1 - f (1 - x₁) (1 - x₂)) P = Reg.{u} f P := by
  refine ⟨le_antisymm (Reg_swap_le f P hs) ?_, le_antisymm (Reg_flip_le f P hfl) ?_⟩
  · exact Reg_swap_le (fun x₁ x₂ => f x₂ x₁) P hs
  · have hff : (fun x₁ x₂ => 1 - (fun y₁ y₂ => 1 - f (1 - y₁) (1 - y₂)) (1 - x₁) (1 - x₂)) = f := by
      funext x₁ x₂; simp
    have := Reg_flip_le (fun x₁ x₂ => 1 - f (1 - x₁) (1 - x₂)) P hfl
    rw [hff] at this
    exact this

/-- **Symmetrization never hurts.** Let `Π` be a class of instances closed under exchanging the experts
and under mirroring the states (`θ ↦ 1 − θ`), e.g. all, the conditionally independent, or the
Blackwell-ordered structures. For every Borel measurable aggregation function `f` with
`Reg_Π[f] ≤ a`, the symmetrized rule
`f^sym(x₁,x₂) = (f(x₁,x₂) + f(x₂,x₁) + 1 − f(1−x₁,1−x₂) + 1 − f(1−x₂,1−x₁)) / 4`
is a measurable aggregation function, is symmetric, `f^sym(x₁,x₂) = f^sym(x₂,x₁)`, and self-dual,
`f^sym(1−x₁,1−x₂) = 1 − f^sym(x₁,x₂)`, and still satisfies `Reg_Π[f^sym] ≤ a`. -/
theorem Reg_symmetrize (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f))
    (P : Instance.{u} → Prop) (hs : ∀ I, P I → P (swapInst I)) (hfl : ∀ I, P I → P (flipInst I))
    (a : ℝ) (ha : Reg.{u} f P ≤ (a : EReal)) :
    IsAggFn (symFn f) ∧ Measurable (Function.uncurry (symFn f)) ∧
      (∀ x₁ x₂, symFn f x₁ x₂ = symFn f x₂ x₁) ∧
      (∀ x₁ x₂, symFn f (1 - x₁) (1 - x₂) = 1 - symFn f x₁ x₂) ∧
      Reg.{u} (symFn f) P ≤ (a : EReal) := by
  -- the swapped and dual functions
  set fs : ℝ → ℝ → ℝ := fun x₁ x₂ => f x₂ x₁ with hfs
  have hfsA : IsAggFn fs := fun x₁ hx₁ x₂ hx₂ => hf x₂ hx₂ x₁ hx₁
  have hfsm : Measurable (Function.uncurry fs) := hfm.comp measurable_swap
  set g : ℝ → ℝ → ℝ := fun x₁ x₂ => (1/2 : ℝ) * f x₁ x₂ + (1 - 1/2) * fs x₁ x₂ with hg
  have hgA : IsAggFn g := by
    intro x₁ hx₁ x₂ hx₂
    have h1 := hf x₁ hx₁ x₂ hx₂; have h2 := hfsA x₁ hx₁ x₂ hx₂
    constructor <;> simp only [hg] <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hgm : Measurable (Function.uncurry g) := (hfm.const_mul _).add (hfsm.const_mul _)
  have hsw : Reg.{u} fs P ≤ (a : EReal) := (Reg_swap_le f P hs).trans ha
  have hgR : Reg.{u} g P ≤ (((1/2 : ℝ) * a + (1 - 1/2) * a : ℝ) : EReal) :=
    Reg_convex f fs hf hfsA hfm hfsm (1/2) ⟨by norm_num, by norm_num⟩ P a a ha hsw
  have hga : ((1/2 : ℝ) * a + (1 - 1/2) * a : ℝ) = a := by ring
  rw [hga] at hgR
  set gd : ℝ → ℝ → ℝ := fun x₁ x₂ => 1 - g (1 - x₁) (1 - x₂) with hgd
  have hgdA : IsAggFn gd := by
    intro x₁ hx₁ x₂ hx₂
    have h := hgA (1 - x₁) ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩ (1 - x₂)
      ⟨by linarith [hx₂.2], by linarith [hx₂.1]⟩
    constructor <;> simp only [hgd] <;> linarith [h.1, h.2]
  have hgdm : Measurable (Function.uncurry gd) := by
    have : Measurable (fun z : ℝ × ℝ => ((1 - z.1), (1 - z.2))) :=
      (measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)
    exact measurable_const.sub (hgm.comp this)
  have hgdR : Reg.{u} gd P ≤ (a : EReal) := (Reg_flip_le g P hfl).trans hgR
  have hsym : symFn f = fun x₁ x₂ => (1/2 : ℝ) * g x₁ x₂ + (1 - 1/2) * gd x₁ x₂ := by
    funext x₁ x₂; simp only [symFn, hgd, hg, hfs]; ring
  have hfin := Reg_convex g gd hgA hgdA hgm hgdm (1/2) ⟨by norm_num, by norm_num⟩ P a a hgR hgdR
  rw [hga] at hfin
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsym]; intro x₁ hx₁ x₂ hx₂
    have h1 := hgA x₁ hx₁ x₂ hx₂; have h2 := hgdA x₁ hx₁ x₂ hx₂
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  · rw [hsym]; exact (hgm.const_mul _).add (hgdm.const_mul _)
  · intro x₁ x₂; simp only [symFn]; ring
  · intro x₁ x₂; simp only [symFn, sub_sub_cancel]; ring
  · rw [hsym]; exact hfin

/-- The three classes of the paper are closed under both relabellings. -/
theorem classes_closed_relabel :
    (∀ I : Instance.{u}, I.IsCI → (swapInst I).IsCI ∧ (flipInst I).IsCI) ∧
    (∀ I : Instance.{u}, I.IsBlackwellOrdered →
      (swapInst I).IsBlackwellOrdered ∧ (flipInst I).IsBlackwellOrdered) :=
  ⟨fun I h => ⟨swap_isCI I h, flip_isCI I h⟩,
   fun I h => ⟨swap_isBlackwellOrdered I h, flip_isBlackwellOrdered I h⟩⟩

end PriorAgnosticAgg

open PriorAgnosticAgg MeasureTheory Set in
theorem solution (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f))
    (P : Instance.{u} → Prop) (hs : ∀ I, P I → P (swapInst I)) (hfl : ∀ I, P I → P (flipInst I))
    (a : ℝ) (ha : Reg.{u} f P ≤ (a : EReal)) :
    IsAggFn (symFn f) ∧ Measurable (Function.uncurry (symFn f)) ∧
      (∀ x₁ x₂, symFn f x₁ x₂ = symFn f x₂ x₁) ∧
      (∀ x₁ x₂, symFn f (1 - x₁) (1 - x₂) = 1 - symFn f x₁ x₂) ∧
      Reg.{u} (symFn f) P ≤ (a : EReal) :=
  Reg_symmetrize f hf hfm P hs hfl a ha
