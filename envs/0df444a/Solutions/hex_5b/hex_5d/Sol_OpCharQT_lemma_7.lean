-- Prove2me | solution 1 for OpCharQT.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:38:57.129705+00:00
-- url     : https://prove2.me/submissions/1b39f05b-c75e-49f7-9903-9b7c0b5e6e61

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
import Definitions.hex_99.hex_30.Def_OpCharQT_GPT
import Definitions.hex_58.hex_2d.Def_OpCharQT_Experiment
import Definitions.hex_bd.hex_ae.Def_OpCharQT_Semigroup

set_option autoImplicit false

open OpCharQT

namespace P2M_5b5d900b

open OpCharQT

set_option linter.unusedSectionVars false

variable {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

lemma rhoTilde_coe (I : Instance VA W) (U : Submodule ℝ VA) (u : U) :
    ((I.rhoTilde U u : I.rangeρ) : W) = I.ρ (u : VA) := rfl

lemma projU_coe (I : Instance VA W) (U : Submodule ℝ VA)
    (hU : IsCompl U (LinearMap.ker (I.ρ : VA →ₗ[ℝ] W))) (v : VA) :
    ((I.projU U hU v : U) : VA) = U.projection _ hU v := rfl

lemma rho_projU (I : Instance VA W) (U : Submodule ℝ VA)
    (hU : IsCompl U (LinearMap.ker (I.ρ : VA →ₗ[ℝ] W))) (v : VA) :
    I.ρ ((I.projU U hU v : U) : VA) = I.ρ v := by
  have h := Submodule.sub_projection_mem hU v
  rw [LinearMap.mem_ker] at h
  rw [projU_coe]
  have h2 : I.ρ (v - U.projection _ hU v) = 0 := h
  rw [map_sub, sub_eq_zero] at h2
  exact h2.symm

lemma part2 (I : Instance VA W) (U : Submodule ℝ VA)
    (hU : IsCompl U (LinearMap.ker (I.ρ : VA →ₗ[ℝ] W))) (v : VA) :
    ((I.rhoTilde U (I.projU U hU v) : I.rangeρ) : W) = I.ρ v := by
  rw [rhoTilde_coe, rho_projU]

lemma bij (I : Instance VA W) (U : Submodule ℝ VA)
    (hU : IsCompl U (LinearMap.ker (I.ρ : VA →ₗ[ℝ] W))) :
    Function.Bijective (I.rhoTilde U) := by
  constructor
  · intro u₁ u₂ h
    have h' : I.ρ (u₁ : VA) = I.ρ (u₂ : VA) := by
      have := congrArg (fun x : I.rangeρ => (x : W)) h
      simpa only [rhoTilde_coe] using this
    have hk : ((u₁ : VA) - u₂) ∈ LinearMap.ker (I.ρ : VA →ₗ[ℝ] W) := by
      rw [LinearMap.mem_ker]
      show I.ρ ((u₁ : VA) - u₂) = 0
      rw [map_sub, h', sub_self]
    have hU' : ((u₁ : VA) - u₂) ∈ U := U.sub_mem u₁.2 u₂.2
    have h0 : ((u₁ : VA) - u₂) = 0 := Submodule.disjoint_def.mp hU.disjoint _ hU' hk
    exact Subtype.ext (sub_eq_zero.mp h0)
  · rintro ⟨y, hy⟩
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
    refine ⟨I.projU U hU v, ?_⟩
    apply Subtype.ext
    rw [part2]
    rfl

lemma hX (I : Instance VA W) (U : Submodule ℝ VA)
    (hU : IsCompl U (LinearMap.ker (I.ρ : VA →ₗ[ℝ] W))) (E : W →L[ℝ] VA) :
    I.rangeρ.subtypeL.comp ((I.rhoTilde U).comp ((I.projU U hU).comp
        (E.comp I.rangeρ.subtypeL))) = (I.ρ.comp E).comp I.rangeρ.subtypeL := by
  ext x
  simp only [ContinuousLinearMap.comp_apply]
  exact part2 I U hU _

lemma list_comm (I : Instance VA W) (U : Submodule ℝ VA)
    (hU : IsCompl U (LinearMap.ker (I.ρ : VA →ₗ[ℝ] W))) (Es : List (W →L[ℝ] VA)) :
    I.rangeρ.subtypeL.comp ((Es.map fun E => (I.rhoTilde U).comp ((I.projU U hU).comp
        (E.comp I.rangeρ.subtypeL))).prod) =
      ((Es.map fun E => I.ρ.comp E).prod).comp I.rangeρ.subtypeL := by
  induction Es with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    ext x
    rfl
  | cons E Es ih =>
    simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def]
    rw [← ContinuousLinearMap.comp_assoc, hX I U hU E, ContinuousLinearMap.comp_assoc, ih,
      ← ContinuousLinearMap.comp_assoc]

lemma part3 (I : Instance VA W) (U : Submodule ℝ VA)
    (hU : IsCompl U (LinearMap.ker (I.ρ : VA →ₗ[ℝ] W))) (Es : List (W →L[ℝ] VA))
    (hEs : Es ≠ []) :
    LinearMap.trace ℝ I.rangeρ
          (((Es.map fun E => (I.rhoTilde U).comp ((I.projU U hU).comp
              (E.comp I.rangeρ.subtypeL))).prod : I.rangeρ →L[ℝ] I.rangeρ) :
            I.rangeρ →ₗ[ℝ] I.rangeρ) =
        LinearMap.trace ℝ W (((Es.map fun E => I.ρ.comp E).prod : W →L[ℝ] W) : W →ₗ[ℝ] W) := by
  obtain ⟨E, Es', rfl⟩ := List.exists_cons_of_ne_nil hEs
  simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def]
  set Q : W →L[ℝ] W := (Es'.map fun E => I.ρ.comp E).prod with hQ
  set P : I.rangeρ →L[ℝ] I.rangeρ := (Es'.map fun E => (I.rhoTilde U).comp ((I.projU U hU).comp
        (E.comp I.rangeρ.subtypeL))).prod with hP
  have hPQ : I.rangeρ.subtypeL.comp P = Q.comp I.rangeρ.subtypeL := list_comm I U hU Es'
  set Z : W →L[ℝ] I.rangeρ := ((I.rhoTilde U).comp (I.projU U hU)).comp (E.comp Q) with hZ
  have hR : (I.ρ.comp E).comp Q = I.rangeρ.subtypeL.comp Z := by
    ext w
    simp only [ContinuousLinearMap.comp_apply, Z]
    exact (part2 I U hU _).symm
  have hL : ((I.rhoTilde U).comp ((I.projU U hU).comp (E.comp I.rangeρ.subtypeL))).comp P =
      Z.comp I.rangeρ.subtypeL := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    have := congrArg (fun F => F x) hPQ
    simp only [ContinuousLinearMap.comp_apply] at this
    simp only [ContinuousLinearMap.comp_apply, Z]
    rw [rhoTilde_coe, rhoTilde_coe, ← this]
  rw [hR, hL]
  exact LinearMap.trace_comp_comm' (I.rangeρ.subtypeL : I.rangeρ →ₗ[ℝ] W) (Z : W →ₗ[ℝ] I.rangeρ)


lemma restrict_A (I : Instance VA W) (U : Submodule ℝ VA)
    (hU : IsCompl U (LinearMap.ker (I.ρ : VA →ₗ[ℝ] W))) (ν : Fin 4) :
    (I.restrict U hU).A ν = I.projU U hU (I.A ν) := by
  unfold Instance.A
  split_ifs with h
  · show (2 : ℝ) • I.projU U hU (I.e ⟨ν, h⟩) - I.projU U hU I.oneA =
      I.projU U hU ((2 : ℝ) • I.e ⟨ν, h⟩ - I.oneA)
    rw [map_sub, map_smul]
  · rfl

lemma restrict_B (I : Instance VA W) (U : Submodule ℝ VA)
    (hU : IsCompl U (LinearMap.ker (I.ρ : VA →ₗ[ℝ] W))) (α : Fin 4) :
    (I.restrict U hU).B α = (I.B α).comp I.rangeρ.subtypeL := by
  unfold Instance.B
  split_ifs with h
  · show (2 : ℝ) • ((I.f ⟨α, h⟩).comp I.rangeρ.subtypeL) - I.oneB.comp I.rangeρ.subtypeL =
      ((2 : ℝ) • I.f ⟨α, h⟩ - I.oneB).comp I.rangeρ.subtypeL
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp]
  · rfl

lemma restrict_chain (I : Instance VA W) (U : Submodule ℝ VA)
    (hU : IsCompl U (LinearMap.ker (I.ρ : VA →ₗ[ℝ] W))) (l : List (Fin 3 × Z22))
    (x : I.rangeρ) :
    (((I.restrict U hU).chain l x : I.rangeρ) : W) = I.chain l (x : W) := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih =>
    show (((I.restrict U hU).chain l ((I.restrict U hU).Λ p.1 p.2 x) : I.rangeρ) : W) =
      I.chain l (I.Λ p.1 p.2 (x : W))
    rw [ih]
    congr 1
    exact part2 I U hU _

lemma restrict_corr (I : Instance VA W) (U : Submodule ℝ VA)
    (hU : IsCompl U (LinearMap.ker (I.ρ : VA →ₗ[ℝ] W))) (l : List (Fin 3 × Z22)) (v : VA)
    (g : W →L[ℝ] ℝ) :
    (g.comp I.rangeρ.subtypeL) ((I.restrict U hU).chain l ((I.restrict U hU).ρ (I.projU U hU v)))
      = g (I.chain l (I.ρ v)) := by
  show g (((I.restrict U hU).chain l (I.rhoTilde U (I.projU U hU v)) : I.rangeρ) : W) = _
  rw [restrict_chain, part2]

lemma restrict_prob (I : Instance VA W) (U : Submodule ℝ VA)
    (hU : IsCompl U (LinearMap.ker (I.ρ : VA →ₗ[ℝ] W))) (l : List (Fin 3 × Z22)) :
    (I.restrict U hU).prob l = I.prob l :=
  restrict_corr I U hU l I.oneA I.oneB

lemma cond_iff (I : Instance VA W) (U : Submodule ℝ VA)
    (hU : IsCompl U (LinearMap.ker (I.ρ : VA →ₗ[ℝ] W))) :
    (I.restrict U hU).Condition1 ↔ I.Condition1 := by
  unfold Instance.Condition1
  have h0 : ∀ ν α : Fin 4, (I.restrict U hU).B α ((I.restrict U hU).ρ ((I.restrict U hU).A ν)) =
      I.B α (I.ρ (I.A ν)) := by
    intro ν α
    rw [restrict_A, restrict_B]
    exact restrict_corr I U hU [] (I.A ν) (I.B α)
  have h1 : ∀ (l : List (Fin 3 × Z22)) (ν α : Fin 4),
      (I.restrict U hU).B α ((I.restrict U hU).chain l ((I.restrict U hU).ρ
        ((I.restrict U hU).A ν))) = I.B α (I.chain l (I.ρ (I.A ν))) := by
    intro l ν α
    rw [restrict_A, restrict_B]
    exact restrict_corr I U hU l (I.A ν) (I.B α)
  have hθ : (I.restrict U hU).θ = I.θ := rfl
  simp only [h0, h1, restrict_prob, hθ]

end P2M_5b5d900b

theorem solution {VA W : Type*} [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (I : Instance VA W) (U : Submodule ℝ VA)
    (hU : IsCompl U (LinearMap.ker (I.ρ : VA →ₗ[ℝ] W))) :
    Function.Bijective (I.rhoTilde U) ∧
    (∀ v : VA, ((I.rhoTilde U (I.projU U hU v) : I.rangeρ) : W) = I.ρ v) ∧
    (∀ Es : List (W →L[ℝ] VA), Es ≠ [] →
      LinearMap.trace ℝ I.rangeρ
          (((Es.map fun E => (I.rhoTilde U).comp ((I.projU U hU).comp
              (E.comp I.rangeρ.subtypeL))).prod : I.rangeρ →L[ℝ] I.rangeρ) :
            I.rangeρ →ₗ[ℝ] I.rangeρ) =
        LinearMap.trace ℝ W (((Es.map fun E => I.ρ.comp E).prod : W →L[ℝ] W) : W →ₗ[ℝ] W)) ∧
    ((I.restrict U hU).Condition1 ↔ I.Condition1) :=
  ⟨P2M_5b5d900b.bij I U hU, P2M_5b5d900b.part2 I U hU, P2M_5b5d900b.part3 I U hU,
    P2M_5b5d900b.cond_iff I U hU⟩
