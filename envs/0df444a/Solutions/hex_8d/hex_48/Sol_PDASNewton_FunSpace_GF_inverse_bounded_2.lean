-- Prove2me | solution 2 for PDASNewton.FunSpace.GF_inverse_bounded
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:54:20.476422+00:00
-- url     : https://prove2.me/submissions/4cd95721-ffe8-468f-9a8a-a9f98e1a6a04

import Mathlib
import Definitions.hex_56.hex_a2.Def_PDASNewton_FunSpace_Setting

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace
open RealInnerProductSpace
open PDASNewton.FunSpace

section Pm
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

noncomputable def Pm (S : Set α) (hS : MeasurableSet S) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun v => ((Lp.memLp v).indicator hS).toLp _
      map_add' := by
        intro u v
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_add u v] with x hx
        by_cases h : x ∈ S
        · simp only [Set.indicator_of_mem h, Pi.add_apply]; exact hx
        · simp [Set.indicator_of_notMem h]
      map_smul' := by
        intro c v
        rw [← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        filter_upwards [Lp.coeFn_smul c v] with x hx
        by_cases h : x ∈ S
        · simp only [Set.indicator_of_mem h, Pi.smul_apply, smul_eq_mul]; exact hx
        · simp [Set.indicator_of_notMem h] }
    1 (by
      intro v
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) (eLpNorm_indicator_le _))

lemma Pm_coeFn (S : Set α) (hS : MeasurableSet S) (v : Lp ℝ 2 μ) :
    ⇑(Pm (μ := μ) S hS v) =ᵐ[μ] S.indicator v := by
  show ⇑(((Lp.memLp v).indicator hS).toLp _) =ᵐ[μ] _
  exact MemLp.coeFn_toLp _

lemma Pm_idem (S : Set α) (hS : MeasurableSet S) (v : Lp ℝ 2 μ) :
    Pm S hS (Pm S hS v) = Pm S hS v := by
  classical
  apply Lp.ext
  have h1 := Pm_coeFn S hS (Pm S hS v)
  have h2 := Pm_coeFn S hS v
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1]
  by_cases h : x ∈ S
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h, hx2, Set.indicator_of_notMem h]

lemma Pm_self_adj (S : Set α) (hS : MeasurableSet S) (u v : Lp ℝ 2 μ) :
    ⟪Pm S hS u, v⟫ = ⟪u, Pm S hS v⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Pm_coeFn S hS u, Pm_coeFn S hS v] with x h1 h2
  rw [h1, h2]
  by_cases h : x ∈ S <;> simp [h]
end Pm

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma hilbert_key (A : E →L[ℝ] E) (γ β : ℝ) (hγ : 0 < γ) (hβ : 0 < β)
    (hco : ∀ v, γ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫) :
    ∃ M : ℝ, ∀ P : E →L[ℝ] E, (∀ v, P (P v) = P v) → (∀ u v, ⟪P u, v⟫ = ⟪u, P v⟫) →
      ∀ g : E, (∃! h : E, β • (h - P h) + P (A h) = g) ∧
        ∀ h : E, β • (h - P h) + P (A h) = g → ‖h‖ ≤ M * ‖g‖ := by
  refine ⟨(1 + ‖A‖ / β) / γ + 1 / β, fun P hP2 hPs g => ?_⟩
  have F1 : ∀ v, P (v - P v) = 0 := by intro v; rw [map_sub, hP2, sub_self]
  have F3 : ∀ u v, ⟪P u, v - P v⟫ = 0 := by
    intro u v; rw [hPs, F1, inner_zero_right]
  have hnorm : ∀ v, ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 := by
    intro v
    have := norm_add_sq_real (P v) (v - P v)
    rw [F3, add_sub_cancel] at this
    linarith
  have hQle : ∀ v, ‖v - P v‖ ≤ ‖v‖ := by
    intro v
    apply le_of_sq_le_sq _ (norm_nonneg _)
    nlinarith [hnorm v, sq_nonneg ‖P v‖]
  -- consequences of the equation
  have eqQ : ∀ g h : E, β • (h - P h) + P (A h) = g → β • (h - P h) = g - P g := by
    intro g h hh
    rw [← hh]
    simp only [map_add, map_smul, F1, hP2, smul_zero, zero_add]
    abel
  have eqP : ∀ g h : E, β • (h - P h) + P (A h) = g → P (A h) = P g := by
    intro g h hh
    rw [← hh]
    simp only [map_add, map_smul, F1, hP2, smul_zero, zero_add]
  have bound : ∀ g h : E, β • (h - P h) + P (A h) = g →
      ‖h‖ ≤ ((1 + ‖A‖ / β) / γ + 1 / β) * ‖g‖ := by
    intro g h hh
    have hq := eqQ g h hh
    have hp := eqP g h hh
    have hQn : ‖h - P h‖ ≤ ‖g‖ / β := by
      rw [le_div_iff₀ hβ]
      have : ‖β • (h - P h)‖ = β * ‖h - P h‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
      rw [mul_comm, ← this, hq]; exact hQle g
    set u := P h with hu
    have hcoer := hco u
    have hAu : ⟪A u, u⟫ = ⟪g, u⟫ - ⟪A (h - P h), u⟫ := by
      have : u = h - (h - P h) := by rw [hu]; abel
      have h1 : ⟪A u, u⟫ = ⟪A h, u⟫ - ⟪A (h - P h), u⟫ := by
        conv_lhs => rw [this, map_sub, inner_sub_left]
        rw [← this]
      rw [h1]
      congr 1
      rw [hu, ← hPs, hp, hPs]
    have hg : ⟪g, u⟫ ≤ ‖g‖ * ‖u‖ := real_inner_le_norm _ _
    have hAq : ⟪A (h - P h), u⟫ ≥ - (‖A‖ * (‖g‖ / β) * ‖u‖) := by
      have h1 : |⟪A (h - P h), u⟫| ≤ ‖A (h - P h)‖ * ‖u‖ := abs_real_inner_le_norm _ _
      have h2 : ‖A (h - P h)‖ ≤ ‖A‖ * (‖g‖ / β) :=
        (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hQn (norm_nonneg _))
      have h3 := neg_abs_le ⟪A (h - P h), u⟫
      nlinarith [norm_nonneg u, abs_nonneg ⟪A (h - P h), u⟫]
    have hu_le : ‖u‖ ≤ (1 + ‖A‖ / β) / γ * ‖g‖ := by
      by_cases h0 : ‖u‖ = 0
      · rw [h0]; positivity
      · have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have : γ * ‖u‖ ^ 2 ≤ (‖g‖ + ‖A‖ * (‖g‖ / β)) * ‖u‖ := by nlinarith
        have h4 : γ * ‖u‖ ≤ ‖g‖ + ‖A‖ * (‖g‖ / β) := by
          by_contra hc; push_neg at hc; nlinarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
        have : (1 + ‖A‖ / β) * ‖g‖ = ‖g‖ + ‖A‖ * (‖g‖ / β) := by ring
        nlinarith
    have hh' : h = u + (h - P h) := by rw [hu]; abel
    calc ‖h‖ = ‖u + (h - P h)‖ := by rw [← hh']
      _ ≤ ‖u‖ + ‖h - P h‖ := norm_add_le _ _
      _ ≤ (1 + ‖A‖ / β) / γ * ‖g‖ + ‖g‖ / β := add_le_add hu_le hQn
      _ = _ := by ring
  refine ⟨?_, fun h hh => bound g h hh⟩
  -- existence via Lax-Milgram
  have hT : IsCoercive ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp
      (P.comp (A.comp P) + β • (ContinuousLinearMap.id ℝ E - P))) := by
    refine ⟨min γ β, lt_min hγ hβ, fun v => ?_⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply]
    rw [inner_add_left, hPs, inner_smul_left]
    have h2 : ⟪v - P v, v⟫ = ‖v - P v‖ ^ 2 := by
      have : ⟪v - P v, v⟫ = ⟪v - P v, P v⟫ + ⟪v - P v, v - P v⟫ := by
        rw [← inner_add_right]; congr 1; abel
      rw [this, real_inner_comm, F3, real_inner_self_eq_norm_sq]; ring
    simp only [conj_trivial]
    rw [h2]
    have := hco (P v)
    have hn := hnorm v
    have a1 : min γ β ≤ γ := min_le_left _ _
    have a2 : min γ β ≤ β := min_le_right _ _
    nlinarith [sq_nonneg ‖P v‖, sq_nonneg ‖v - P v‖, mul_le_mul_of_nonneg_right a1 (sq_nonneg ‖P v‖),
      mul_le_mul_of_nonneg_right a2 (sq_nonneg ‖v - P v‖)]
  set L := hT.continuousLinearEquivOfBilin with hL
  have hLT : ∀ u, L u = P (A (P u)) + β • (u - P u) := by
    intro u
    apply ext_inner_right ℝ
    intro w
    rw [hL, hT.continuousLinearEquivOfBilin_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply]
  set r : E := P g - P (A (β⁻¹ • (g - P g))) with hr
  obtain ⟨u, hu⟩ : ∃ u, L u = r := ⟨L.symm r, L.apply_symm_apply r⟩
  rw [hLT] at hu
  have hPr : P r = r := by rw [hr, map_sub, hP2, hP2]
  have hQu : u - P u = 0 := by
    have h1 : β • (u - P u) = r - P r := by
      rw [← hu]
      simp only [map_add, map_smul, F1, hP2, smul_zero, zero_add]
      abel
    rw [hPr, sub_self] at h1
    rcases smul_eq_zero.1 h1 with h | h
    · exact absurd h hβ.ne'
    · exact h
  have hPu : P u = u := (sub_eq_zero.1 hQu).symm
  rw [hQu, smul_zero, add_zero, hPu] at hu
  have h0eq : β • ((u + β⁻¹ • (g - P g)) - P (u + β⁻¹ • (g - P g))) + P (A (u + β⁻¹ • (g - P g))) = g := by
    show β • _ + P (A _) = g
    have e1 : u + β⁻¹ • (g - P g) - P (u + β⁻¹ • (g - P g)) = β⁻¹ • (g - P g) := by
      simp only [map_add, map_smul, F1, hP2, hPu]
      simp
    have e2 : P (A (u + β⁻¹ • (g - P g))) = P g := by
      rw [map_add, map_add, hu, hr]
      abel
    rw [e1, e2, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
    abel
  refine ⟨u + β⁻¹ • (g - P g), h0eq, fun y hy => ?_⟩
  have := bound 0 (y - (u + β⁻¹ • (g - P g))) (by
    have : β • ((y - (u + β⁻¹ • (g - P g))) - P (y - (u + β⁻¹ • (g - P g)))) +
        P (A (y - (u + β⁻¹ • (g - P g)))) =
        (β • (y - P y) + P (A y)) - (β • ((u + β⁻¹ • (g - P g)) - P (u + β⁻¹ • (g - P g))) +
        P (A (u + β⁻¹ • (g - P g)))) := by
      simp only [map_sub, smul_sub]; abel
    rw [this, hy, h0eq, sub_self])
  rw [norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
end

theorem solution {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 2 < q)
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hA_sa : ∀ u v : Lp ℝ 2 μ, inner ℝ (A u) v = inner ℝ u (A v))
    (γ : ℝ) (hγ : 0 < γ) (hH1 : ∀ y : Lp ℝ 2 μ, γ * ‖y‖ ^ 2 ≤ inner ℝ (A y) y)
    (β : ℝ) (hβ : 0 < β) (C : Lp ℝ 2 μ →L[ℝ] Lp ℝ q μ)
    (hAC : ∀ y : Lp ℝ 2 μ, (A y : α → ℝ) =ᵐ[μ] fun x => C y x + β * y x)
    (f ψ : Lp ℝ 2 μ) (hf : MemLp (f : α → ℝ) q μ) (hψ : MemLp (ψ : α → ℝ) q μ) :
    ∃ M : ℝ, ∀ z g : Lp ℝ 2 μ,
      (∃! h : Lp ℝ 2 μ,
        ∀ᵐ x ∂μ, β * h x + gm 1 (C z x - f x + β * ψ x) * C h x = g x) ∧
      ∀ h : Lp ℝ 2 μ,
        (∀ᵐ x ∂μ, β * h x + gm 1 (C z x - f x + β * ψ x) * C h x = g x) →
        ‖h‖ ≤ M * ‖g‖ := by
  obtain ⟨M, hM⟩ := hilbert_key A γ β hγ hβ (fun v => hH1 v)
  refine ⟨M, fun z g => ?_⟩
  have hwm : Measurable (fun x => (C z : α → ℝ) x - (f : α → ℝ) x + β * (ψ : α → ℝ) x) :=
    (((Lp.stronglyMeasurable _).measurable.sub (Lp.stronglyMeasurable _).measurable).add
      ((Lp.stronglyMeasurable _).measurable.const_mul β))
  set S : Set α := {x | 0 ≤ (C z : α → ℝ) x - (f : α → ℝ) x + β * (ψ : α → ℝ) x} with hSdef
  have hS : MeasurableSet S := measurableSet_le measurable_const hwm
  have key : ∀ h : Lp ℝ 2 μ,
      (∀ᵐ x ∂μ, β * h x + gm 1 (C z x - f x + β * ψ x) * C h x = g x) ↔
      (β • (h - Pm S hS h) + Pm S hS (A h) = g) := by
    intro h
    have hcoe : ⇑(β • (h - Pm S hS h) + Pm S hS (A h)) =ᵐ[μ]
        fun x => β * h x + gm 1 (C z x - f x + β * ψ x) * C h x := by
      filter_upwards [Lp.coeFn_add (β • (h - Pm S hS h)) (Pm S hS (A h)),
        Lp.coeFn_smul β (h - Pm S hS h), Lp.coeFn_sub h (Pm S hS h), Pm_coeFn S hS h,
        Pm_coeFn S hS (A h), hAC h] with x h1 h2 h3 h4 h5 h6
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, smul_eq_mul]
      by_cases hx : x ∈ S
      · have : 0 ≤ (C z : α → ℝ) x - (f : α → ℝ) x + β * (ψ : α → ℝ) x := hx
        have hg : gm 1 (C z x - f x + β * ψ x) = 1 := by
          unfold gm
          rcases this.lt_or_eq with h | h
          · simp [h]
          · rw [← h]; simp
        rw [hg, Set.indicator_of_mem hx, Set.indicator_of_mem hx, h6]; ring
      · have : (C z : α → ℝ) x - (f : α → ℝ) x + β * (ψ : α → ℝ) x < 0 := by
          simpa [hSdef] using hx
        have hg : gm 1 (C z x - f x + β * ψ x) = 0 := by
          unfold gm
          simp [this, not_lt.2 this.le]
        rw [hg, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; ring
    constructor
    · intro hh
      apply Lp.ext
      filter_upwards [hcoe, hh] with x h1 h2
      rw [h1, h2]
    · intro hh
      filter_upwards [hcoe, (Lp.ext_iff.1 hh)] with x h1 h2
      rw [← h1, h2]
  have H := hM (Pm S hS) (Pm_idem S hS) (Pm_self_adj S hS) g
  refine ⟨?_, fun h hh => H.2 h ((key h).1 hh)⟩
  obtain ⟨h, hh, hu⟩ := H.1
  exact ⟨h, (key h).2 hh, fun y hy => hu y ((key y).1 hy)⟩
