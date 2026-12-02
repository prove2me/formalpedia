-- Prove2me | solution 1 for VWAPContract.Optimal.lemma_3_expected_cost
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:02:19.248709+00:00
-- url     : https://prove2.me/submissions/20fb8907-21bf-476b-bdef-28db2c74b589

import Mathlib
import Definitions.hex_00.hex_24.Def_VWAPContract_Optimal_Model

set_option autoImplicit false
open MeasureTheory

-- Conditional-mean helper proof reused from the public ACCEPTED submission
-- ac3ecc11-3137-4fb4-9f75-c4feaf9c93d2 for VWAPContract.Optimal.proposition_5.
open VWAPContract.Optimal in
/-- Conditional mean zero (mean `mu`) of the shocks against any bounded `eta`-measurable weight. -/
lemma vwap_noise {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model T Ω) (hM : M.Standing)
    (G : (Fin T → ℝ) → ℝ) (hG : Measurable G) (C : ℝ) (hC : ∀ ω, |G (M.eta ω)| ≤ C)
    (t : Fin T) :
    Integrable (fun ω => G (M.eta ω)) M.P ∧
    Integrable (fun ω => G (M.eta ω) * M.eps ω t) M.P ∧
    ∫ ω, G (M.eta ω) * M.eps ω t ∂M.P = M.mu * ∫ ω, G (M.eta ω) ∂M.P := by
  obtain ⟨hP, -, hη, -, -, hεi, hce, -⟩ := hM
  have hle : etaAlg M ≤ ‹MeasurableSpace Ω› := hη.comap_le
  have hGm : StronglyMeasurable[etaAlg M] (fun ω => G (M.eta ω)) :=
    (hG.comp (comap_measurable M.eta)).stronglyMeasurable
  have hGa : AEStronglyMeasurable (fun ω => G (M.eta ω)) M.P :=
    (hG.comp hη).aestronglyMeasurable
  have hGi : Integrable (fun ω => G (M.eta ω)) M.P :=
    Integrable.of_bound hGa C (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hC ω)
  have hprod : Integrable (fun ω => G (M.eta ω) * M.eps ω t) M.P :=
    (hεi t).bdd_mul hGa (c := C) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hC ω)
  refine ⟨hGi, hprod, ?_⟩
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := M.P) hGm hprod (hεi t)
  calc ∫ ω, G (M.eta ω) * M.eps ω t ∂M.P
      = ∫ ω, (M.P[(fun ω => G (M.eta ω)) * (fun ω => M.eps ω t) | etaAlg M]) ω ∂M.P := by
        rw [integral_condExp hle]; rfl
    _ = ∫ ω, G (M.eta ω) * M.mu ∂M.P := by
        refine integral_congr_ae ?_
        filter_upwards [hpull, hce t] with ω h1 h2
        rw [h1, Pi.mul_apply, h2]
    _ = M.mu * ∫ ω, G (M.eta ω) ∂M.P := by
        rw [integral_mul_const, mul_comm]

open VWAPContract.Optimal in
lemma vwap_cost_split {T : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model T Ω)
    (X : (Fin T → ℝ) → (Fin T → ℝ)) (ω : Ω) :
    cost M X ω = ∑ t, M.h (X (M.eta ω) t / M.eta ω t) * X (M.eta ω) t
      + ∑ t, X (M.eta ω) t * M.eps ω t := by
  unfold cost price
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by ring


open VWAPContract.Optimal

theorem solution {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model T Ω) (hM : M.Standing) :
    Integrable (cost M xFB) M.P ∧
    (∫ ω, cost M xFB ω ∂M.P) = M.mu + ∫ ω, M.h (1 / ∑ t, M.eta ω t) ∂M.P := by
  have hM' := hM
  obtain ⟨hP, hT, hη, hε, hηpos, hεi, hce, hhm, hhmono, hconv, hvolm, hvolpos, hvolV, hVanti,
    humono, hucon, hhint⟩ := hM'
  haveI : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have hSpos : ∀ e : Fin T → ℝ, (∀ t, 0 < e t) → 0 < ∑ t, e t := fun e he =>
    Finset.sum_pos (fun t _ => he t) Finset.univ_nonempty
  -- the first-best policy
  have hpolFB : IsPolicy (xFB (T := T)) := by
    refine ⟨?_, fun e he => ⟨fun t => div_nonneg (he t).le (hSpos e he).le, ?_⟩⟩
    · unfold xFB; fun_prop
    · unfold xFB; rw [← Finset.sum_div, div_self (hSpos e he).ne']
  have hcontract : IsContract (tauVWAP (T := T)) := by
    unfold IsContract
    show Measurable (fun q : (Fin T → ℝ) × (Fin T → ℝ) => (∑ t, q.1 t * q.2 t) / ∑ s, q.2 s)
    fun_prop
  -- schedule facts for any policy along the path
  have hsched : ∀ X : (Fin T → ℝ) → (Fin T → ℝ), IsPolicy X → ∀ ω,
      (∀ t, 0 ≤ X (M.eta ω) t) ∧ ∑ t, X (M.eta ω) t = 1 := fun X hX ω =>
    hX.2 _ (hηpos ω)
  -- noise term of the cost of any policy has mean mu
  have hnoiseX : ∀ X : (Fin T → ℝ) → (Fin T → ℝ), IsPolicy X →
      Integrable (fun ω => ∑ t, X (M.eta ω) t * M.eps ω t) M.P ∧
      ∫ ω, ∑ t, X (M.eta ω) t * M.eps ω t ∂M.P = M.mu := by
    intro X hX
    have hXt : ∀ t, Measurable (fun e => X e t) := fun t =>
      (measurable_pi_apply t).comp hX.1
    have hb : ∀ t ω, |X (M.eta ω) t| ≤ 1 := by
      intro t ω
      obtain ⟨h0, h1⟩ := hsched X hX ω
      rw [abs_of_nonneg (h0 t), ← h1]
      exact Finset.single_le_sum (fun s _ => h0 s) (Finset.mem_univ t)
    have hN := fun t => vwap_noise M hM (fun e => X e t) (hXt t) 1 (hb t) t
    refine ⟨integrable_finsetSum _ fun t _ => (hN t).2.1, ?_⟩
    rw [integral_finsetSum _ fun t _ => (hN t).2.1]
    simp_rw [fun t => (hN t).2.2]
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun t _ => (hN t).1]
    simp_rw [fun ω => (hsched X hX ω).2]
    simp
  -- first-best cost
  have hFBimp : ∀ ω, ∑ t, M.h (xFB (M.eta ω) t / M.eta ω t) * xFB (M.eta ω) t
      = M.h (1 / ∑ t, M.eta ω t) := by
    intro ω
    have hS := hSpos _ (hηpos ω)
    have : ∀ t, xFB (M.eta ω) t / M.eta ω t = 1 / ∑ t, M.eta ω t := by
      intro t; unfold xFB; field_simp [(hηpos ω t).ne']
    simp_rw [this]
    rw [← Finset.mul_sum, (hsched _ hpolFB ω).2, mul_one]
  have hcostFB : ∀ ω, cost M xFB ω
      = M.h (1 / ∑ t, M.eta ω t) + ∑ t, xFB (M.eta ω) t * M.eps ω t := by
    intro ω; rw [vwap_cost_split, hFBimp]
  have hcostFBi : Integrable (cost M xFB) M.P := by
    have := hhint.add (hnoiseX _ hpolFB).1
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply]; rw [hcostFB]
  refine ⟨hcostFBi, ?_⟩
  have hN := hnoiseX _ hpolFB
  calc
    (∫ ω, cost M xFB ω ∂M.P) =
        ∫ ω, M.h (1 / ∑ t, M.eta ω t) +
          (∑ t, xFB (M.eta ω) t * M.eps ω t) ∂M.P :=
      integral_congr_ae (Filter.Eventually.of_forall hcostFB)
    _ = (∫ ω, M.h (1 / ∑ t, M.eta ω t) ∂M.P) +
          (∫ ω, ∑ t, xFB (M.eta ω) t * M.eps ω t ∂M.P) :=
      integral_add hhint hN.1
    _ = M.mu + ∫ ω, M.h (1 / ∑ t, M.eta ω t) ∂M.P := by
      rw [hN.2]
      ring
